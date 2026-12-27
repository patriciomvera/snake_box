import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2434502 : Store4 := (node (node (node (node (node (lf 286739) (lf 4094009381) (lf 8560262138234951729288) (lf 130857723322570)) (node (lf 1237015) (lf 270245118056103956) (lf 53331750395977) (lf 2072701)) (node (lf 12684861589) (lf 68723570860061) (lf 122060489179290) (lf 3309867)) (node (lf 55528894308389) (lf 9445602264933327044768) (lf 141302345490653) (lf 138549740404776))) (node (node (lf 1679517) (lf 7449485359) (lf 129207314768067) (lf 15906726117)) (node (lf 252219172996677640) (lf 104465954029718) (lf 680003) (lf 770110)) (node (lf 14966595743) (lf 139100906021045) (lf 68725718556749) (lf 3342661)) (node (lf 1368103) (lf 46734412128323) (lf 6778806339) (lf 125356808634426))) (node (node (lf 3422740499) (lf 8781505959783715651750) (lf 14832738507) (lf 9298226494919463764140)) (node (lf 10404224882845128286226) (lf 12953526441) (lf 120960776315076) (lf 3178765)) (node (lf 10625756967207516225564) (lf 1564735) (lf 139103322218701) (lf 3244397)) (node (lf 128104984289447) (lf 125908377182403) (lf 486445941139210276) (lf 138551887888456))) (node (node (lf 46732801187861) (lf 3959857203) (lf 6375989319) (lf 15906709713)) (node (lf 2214830107) (lf 279255615845777434) (lf 123159866572952) (lf 3162391)) (node (lf 2617548835) (lf 35738356260913) (lf 6376087583) (lf 119856968712216)) (node (lf 129204227498147) (lf 13826056386) (lf 15638241449) (lf 1867876)))) (node (node (node (lf 1335443) (lf 11611234469) (lf 58829979623499) (lf 130857655943338)) (node (lf 87421443301523) (lf 103366442524836) (lf 14027448521) (lf 8389361724)) (node (lf 1302559) (lf 68723839311917) (lf 68725987057755) (lf 3309873)) (node (lf 95119098552483) (lf 5570601027) (lf 141302345490593) (lf 116560312827956))) (node (node (lf 647199) (lf 7449468967) (lf 5436448843) (lf 139104127639781)) (node (lf 119307280490633) (lf 4362543157) (lf 1744981) (lf 17248821441)) (node (lf 12819095703) (lf 106115557138589) (lf 123709890978005) (lf 3195211)) (node (lf 11745435815) (lf 55530505183301) (lf 13060772240729089523746) (lf 109964048269376))) (node (node (lf 3025491222364862709779) (lf 1369121227842879528) (lf 15906513101) (lf 1648378493627121710)) (node (lf 102815008792731) (lf 106115288703129) (lf 120960574849172) (lf 3293453)) (node (lf 123705863954585) (lf 4228341807) (lf 8265136760400524181660) (lf 3285391)) (node (lf 6789194545579406164104) (lf 125908377247941) (lf 130307497435301) (lf 1736788))) (node (node (lf 99516071190675) (lf 3959840787) (lf 14027448519) (lf 17248886961)) (node (lf 4093911069) (lf 104466222637226) (lf 423388948615282762) (lf 3195163)) (node (lf 2886000675) (lf 292768064666533936) (lf 123710025195679) (lf 128653061865496)) (node (lf 129205167055019) (lf 468418346611163204) (lf 1925227) (lf 2064508)))) (node (node (node (lf 40134926082057) (lf 12685025453) (lf 113813212455107) (lf 59930565189677)) (node (lf 86871620378770) (lf 846777897163456660) (lf 15101206733) (lf 140754468831420)) (node (lf 2080595991) (lf 95507501207548606221221916) (lf 51133398294557) (lf 3309881)) (node (lf 125905692565667) (lf 6644392003) (lf 141302345441441) (lf 1474612))) (node (node (lf 1695919) (lf 12819243183) (lf 6241787981) (lf 139104127639725)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 51132995510293) (lf 3195139)) (node (lf 1318945) (lf 139100905971885) (lf 121510733455565) (lf 3342673)) (node (lf 26940786647049) (lf 11953940561512800755778) (lf 55531981545509) (lf 125357211287616))) (node (node (lf 84672462880915) (lf 106114751783081) (lf 8707854109071898132676) (lf 16040960233)) (node (lf 120409073885339) (lf 1531963) (lf 5503500310) (lf 3244303)) (node (lf 123708011454621) (lf 106115691405487) (lf 6510338139) (lf 3187075)) (node (lf 8560118009301034123400) (lf 1026937276964839618) (lf 129757741613220) (lf 125358956118106))) (node (node (lf 117110136283283) (lf 33538661834789) (lf 14966972619) (lf 1071986469257216176)) (node (lf 6241624093) (lf 104466155389082) (lf 122610379350219) (lf 3211553)) (node (lf 11476983971) (lf 141300197744829) (lf 122610177917086) (lf 105564391079976)) (node (lf 1053944579064430763) (lf 128106595147973) (lf 59930565173323) (lf 1053944579064430763)))) (node (node (node (lf 13423018121) (lf 8707709976289488486564) (lf 129206375243971) (lf 68726792429613)) (node (lf 18143619751945) (lf 1515671) (lf 6107603027) (lf 1153060608667254972)) (node (lf 6375858207) (lf 106115557187741) (lf 68725987057749) (lf 3350935)) (node (lf 125906229469349) (lf 111063963566275) (lf 9445746397716005126304) (lf 109963645616186))) (node (node (lf 1812111379) (lf 16040452267) (lf 7315628109) (lf 16980484301)) (node (lf 1269787) (lf 11511056563710483300376) (lf 50583239688212) (lf 3293443)) (node (lf 53330676293661) (lf 9298023808194401697948) (lf 139103053766813) (lf 3342685)) (node (lf 3837174995301750325256) (lf 117111478853827) (lf 486445941139456068) (lf 116561655005256))) (node (node (lf 46732801122323) (lf 11879686313) (lf 6376005711) (lf 16040927441)) (node (lf 120409073868947) (lf 279256166205636650) (lf 119311307448473) (lf 3178773)) (node (lf 1008911880453079196) (lf 12819325103) (lf 6510338127) (lf 102264782405656)) (node (lf 10994736874783114616866) (lf 1468216364308684866) (lf 7047258153) (lf 125359358771296))) (node (node (lf 117110136348821) (lf 33538661720085) (lf 16040845519) (lf 811091)) (node (lf 14832345243) (lf 33539064504365) (lf 122060556427466) (lf 3211559)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 53332622934048) (lf 123156577386536)) (node (lf 3288703019) (lf 128106595131529) (lf 486447590205374506) (lf 3288703019))))) (node (node (node (node (lf 548883) (lf 7315234853) (lf 8560262142083443769480) (lf 130857723322538)) (node (lf 1677910035) (lf 270246767524872212) (lf 1513254010252525640) (lf 68726792364093)) (node (lf 14832345237) (lf 35738221977645) (lf 1810525) (lf 3178801)) (node (lf 55528894341157) (lf 9445602263833815416992) (lf 123710025179345) (lf 102266661453876))) (node (node (lf 1679533) (lf 4228243499) (lf 981897982156300482) (lf 16980484331)) (node (lf 88520954929301) (lf 1515577) (lf 679955) (lf 17249050849)) (node (lf 10671579287) (lf 139100906021037) (lf 68725718556701) (lf 3211591)) (node (lf 161631296610338) (lf 55530505150531) (lf 6778806307) (lf 1523770))) (node (node (lf 5570224147) (lf 1450033) (lf 15906480331) (lf 1957999)) (node (lf 10404368998033204142098) (lf 12953526425) (lf 990910679573102740) (lf 3195149)) (node (lf 106113677910173) (lf 4362592315) (lf 139103322218653) (lf 3309933)) (node (lf 97318121808009) (lf 117111747322053) (lf 130307766132933) (lf 119860995244116))) (node (node (lf 10182836931263069331474) (lf 3557187619) (lf 7449731143) (lf 15906709681)) (node (lf 1946378261) (lf 105016045559963) (lf 1794139) (lf 3211543)) (node (lf 2885984291) (lf 35738356260897) (lf 778319) (lf 123155503644696)) (node (lf 129205167038635) (lf 1646665) (lf 128108474212521) (lf 128658162139236)))) (node (node (node (lf 1597587) (lf 12684992683) (lf 58829979607107) (lf 1941613)) (node (lf 10268893331) (lf 103366442524820) (lf 15101206735) (lf 141304224653501)) (node (lf 2214846487) (lf 68723839311901) (lf 53332555816989) (lf 3277107)) (node (lf 99517145063587) (lf 6644342851) (lf 123709890961569) (lf 119858847760436))) (node (node (lf 148439304618014) (lf 7449600047) (lf 5167996997) (lf 130307900350669)) (node (lf 119309428007061) (lf 31339638497305) (lf 51132995625029) (lf 141304157438144)) (node (lf 14966579351) (lf 139101174472885) (lf 123709890977997) (lf 3342667)) (node (lf 11745419427) (lf 55531042054213) (lf 1876069) (lf 116561118134336))) (node (node (lf 10134659219) (lf 1369129474381430828) (lf 14832738501) (lf 16040943823)) (node (lf 120407194837147) (lf 101716973658265) (lf 990910679573102740) (lf 3326221)) (node (lf 123708011454623) (lf 4228341791) (lf 9298167940976408625308) (lf 3309935)) (node (lf 8560118009301034123428) (lf 954875284611965122) (lf 129757943210180) (lf 128657088397396))) (node (node (lf 117108257235091) (lf 11289668610479358230546) (lf 14966989007) (lf 15638077617)) (node (lf 6241394717) (lf 104466222637210) (lf 423388948615282714) (lf 3244315)) (node (lf 6644129827) (lf 292768064666533920) (lf 123160269373646) (lf 138548666662936)) (node (lf 129205167022243) (lf 468414498119122952) (lf 61030211084387) (lf 138554169589866)))) (node (node (node (lf 145140366901257) (lf 15906250925) (lf 120410416455883) (lf 68726792478797)) (node (lf 1253401) (lf 12819308695) (lf 15101206729) (lf 140754468700348)) (node (lf 4228112411) (lf 95509714830349899919622172) (lf 68725718605901) (lf 3277117)) (node (lf 125906229436579) (lf 3615931174303144902723) (lf 9445746397716005191888) (lf 128654940913716))) (node (node (lf 13825851550) (lf 16040468655) (lf 7315529805) (lf 16980484325)) (node (lf 7969822186296669536392) (lf 4362543145) (lf 50583239802948) (lf 3219847)) (node (lf 53328528793625) (lf 139100905971869) (lf 139103053766869) (lf 3178845)) (node (lf 2066251531580122365960) (lf 11953940565910847266882) (lf 59930430971973) (lf 1572928))) (node (node (lf 1220629) (lf 11879702697) (lf 1695823) (lf 17248936173)) (node (lf 102815008776339) (lf 34638710399003) (lf 6308806678) (lf 3260687)) (node (lf 123708011454617) (lf 106115691405471) (lf 6510338127) (lf 3219847)) (node (lf 8560118009301034107016) (lf 1026937276964864197) (lf 1062977070777794724) (lf 1785946))) (node (node (lf 99516339658901) (lf 33538661834773) (lf 16040714443) (lf 1153052362329948336)) (node (lf 10805813403) (lf 1548349) (lf 122610379350171) (lf 3277089)) (node (lf 93469629776035) (lf 141300197744817) (lf 1843297) (lf 109962437656616)) (node (lf 1053944578930204834) (lf 128107668906183) (lf 59930565173291) (lf 1053944578930204834)))) (node (node (node (lf 13423149193) (lf 1433647) (lf 129207314784459) (lf 13429788191944845590572)) (node (lf 252219172996694036) (lf 12819161239) (lf 5704933443) (lf 7449862207)) (node (lf 10805829787) (lf 139101174472891) (lf 53332555767837) (lf 3178821)) (node (lf 125906229502117) (lf 1613893) (lf 9445746397715736690848) (lf 116560715481146))) (node (node (lf 3422724115) (lf 12819226791) (lf 3984911095072614334532) (lf 16980484269)) (node (lf 50031738724379) (lf 12953526453) (lf 121510599237781) (lf 3350935)) (node (lf 53330676293657) (lf 9298023808194401632412) (lf 123709890928845) (lf 3318163)) (node (lf 3837174995301750308872) (lf 125907571876035) (lf 486445941139456036) (lf 125357748158536))) (node (node (lf 29139004497941) (lf 12953460909) (lf 7449747535) (lf 16040927409)) (node (lf 837756402579759250) (lf 279256166205636634) (lf 123709622395033) (lf 3195157)) (node (lf 1008911880453079192) (lf 12819325087) (lf 6510338079) (lf 105563317338136)) (node (lf 102816082665643) (lf 113812943986883) (lf 57731139051561) (lf 1835104))) (node (node (lf 810733705035423890) (lf 270246767524986916) (lf 8781650092566125297862) (lf 811059)) (node (lf 10805813397) (lf 33539064504349) (lf 122060556427418) (lf 3227943)) (node (lf 55528894275619) (lf 9445602264933595545776) (lf 53332622835744) (lf 125355600674856)) (node (lf 3020251173) (lf 128107668971721) (lf 495454789460115498) (lf 3020251173))))) (node (node (node (node (lf 548899) (lf 7315365933) (lf 8560262142083443753096) (lf 1071986469458493610)) (node (lf 2080579607) (lf 103916265447573) (lf 1513262256791076940) (lf 8389492828)) (node (lf 14832607389) (lf 35738221977629) (lf 53332555817045) (lf 3211569)) (node (lf 10773132750418941878306) (lf 4765294659) (lf 141302345490649) (lf 105565196386356))) (node (node (lf 13691617436) (lf 7449468971) (lf 1053955576194228418) (lf 15906726093)) (node (lf 119307280507029) (lf 35737953542185) (lf 6107586627) (lf 17249050817)) (node (lf 12819095707) (lf 139100906021021) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 96218610196643) (lf 55531042021443) (lf 7181459523) (lf 128655343566906))) (node (node (lf 3422773267) (lf 35737416622121) (lf 14027432133) (lf 7449960527)) (node (lf 10404369013426501156891) (lf 12416524441) (lf 120960776315028) (lf 3244301)) (node (lf 123705863954589) (lf 4362592303) (lf 139103053717709) (lf 3342701)) (node (lf 128104984289445) (lf 125907840344261) (lf 130307766132901) (lf 123159530176596))) (node (node (lf 10182981046451145187346) (lf 3557187603) (lf 7449862223) (lf 17248919729)) (node (lf 6241361947) (lf 103916399583387) (lf 52233044189211) (lf 3277079)) (node (lf 3422855203) (lf 35738356162593) (lf 778271) (lf 125354526933016)) (node (lf 102816082649251) (lf 40136939708425) (lf 15638012073) (lf 138553766936676)))) (node (node (node (lf 1597603) (lf 15906218155) (lf 12175256455500821782594) (lf 68726792478821)) (node (lf 10671562903) (lf 101167217803412) (lf 123709085556937) (lf 141304224522429)) (node (lf 4228128799) (lf 68723570810925) (lf 51133398294605) (lf 3309875)) (node (lf 125905424130211) (lf 5033746499) (lf 123709890896033) (lf 123157382692916))) (node (node (lf 1433759) (lf 11879702699) (lf 6241755211) (lf 130307900350637)) (node (lf 6789122479188201341064) (lf 3825639465) (lf 51132995624981) (lf 3162371)) (node (lf 14966841503) (lf 139101174472877) (lf 139103322218715) (lf 3178833)) (node (lf 95668787273890) (lf 55531042086981) (lf 59930162520133) (lf 119859653066816))) (node (node (lf 10403094675) (lf 106114751783085) (lf 15906480325) (lf 16040943791)) (node (lf 102814874558611) (lf 106115288604825) (lf 6308905030) (lf 3162383)) (node (lf 106113677893785) (lf 11732417495893935505438) (lf 1826911) (lf 3342703)) (node (lf 8560081976655523119240) (lf 1026932878649893058) (lf 129757943210148) (lf 138552693194836))) (node (node (lf 99516339626131) (lf 1482805) (lf 16040730831) (lf 1153052362330144976)) (node (lf 4093878293) (lf 855787295844155546) (lf 414381199000682522) (lf 3277083)) (node (lf 11208532131) (lf 292768064398032928) (lf 123160269373598) (lf 98967321215016)) (node (lf 837765199746654370) (lf 468418346611163144) (lf 61030211084363) (lf 837765199746654370)))) (node (node (node (lf 110512261243017) (lf 12684992677) (lf 129206509478091) (lf 68726792478765)) (node (lf 18143619768341) (lf 1564857) (lf 1008921229322191048) (lf 1153060608667254972)) (node (lf 6375596059) (lf 106115557187765) (lf 68725718605853) (lf 3162431)) (node (lf 99517413531813) (lf 13356277955) (lf 8302034753247350751392) (lf 138550545711156))) (node (node (lf 1204243) (lf 11745452199) (lf 6241755205) (lf 15906676941)) (node (lf 7969822190145161576584) (lf 4362543129) (lf 50583239802900) (lf 3227907)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 121510733455517) (lf 3195229)) (node (lf 3837174995301750325284) (lf 11953940565911115702338) (lf 57731139018789) (lf 128655746220096))) (node (node (lf 29138736029715) (lf 12953460911) (lf 5436465227) (lf 16040960209)) (node (lf 120407194820755) (lf 33539064487963) (lf 123709622493385) (lf 3293455)) (node (lf 864779649745649816) (lf 12953575599) (lf 794719) (lf 92369177608216)) (node (lf 1400875) (lf 4899528771) (lf 1908841) (lf 128657491050586))) (node (node (lf 117108525703317) (lf 29140480991253) (lf 14966972615) (lf 1153052362061512880)) (node (lf 10537361557) (lf 35738222026805) (lf 121510733373595) (lf 3293473)) (node (lf 1351717) (lf 106115557105825) (lf 53332690051105) (lf 116559507521576)) (node (lf 1053944579064422562) (lf 128107132035269) (lf 61030076801099) (lf 1053944579064422562)))) (node (node (node (lf 147339658756124) (lf 3288719399) (lf 129206509461699) (lf 13429720636300764741676)) (node (lf 252215324504653832) (lf 1564839) (lf 5704933395) (lf 901214)) (node (lf 10805829783) (lf 103916399665325) (lf 68725987057741) (lf 3195205)) (node (lf 810742502202319010) (lf 46734143692867) (lf 9445746396616225063072) (lf 119859250413626))) (node (node (lf 5570207763) (lf 16040452263) (lf 14027432139) (lf 139104127590605)) (node (lf 50031738740763) (lf 12416622761) (lf 119311307415701) (lf 3178761)) (node (lf 10625612834976808796184) (lf 9298010295745849426076) (lf 139103322218709) (lf 3228003)) (node (lf 97318121824421) (lf 117111747289283) (lf 468429893160960036) (lf 1638472))) (node (node (lf 46731190542357) (lf 12953460905) (lf 6375989323) (lf 16040730801)) (node (lf 981871590655615122) (lf 279256166205571098) (lf 123159866671304) (lf 3227925)) (node (lf 1008911880453062808) (lf 864796144299262110) (lf 778331) (lf 109961363914776)) (node (lf 129204361732267) (lf 13423403202) (lf 7047028777) (lf 128657893703776))) (node (node (lf 954848893111279762) (lf 270246767524986900) (lf 1712209) (lf 679987)) (node (lf 12684894365) (lf 68723570860085) (lf 999920078253801626) (lf 3309863)) (node (lf 29140078370853) (lf 9445602264933595545760) (lf 53332488618016) (lf 1376296)) (node (lf 7315234859) (lf 7969930299079227113608) (lf 130307900137643) (lf 7315234859))))) (node (node (node (node (lf 141841429446674) (lf 11879686315) (lf 1663051) (lf 129758144315562)) (node (lf 1252017190694215698) (lf 103915996881045) (lf 114912858317001) (lf 8389492796)) (node (lf 8117414157133615939732) (lf 68723839311925) (lf 53332555817037) (lf 3244337)) (node (lf 10773348923201055662114) (lf 5033730115) (lf 123710025113761) (lf 109963242962996))) (node (node (lf 385055) (lf 4228243495) (lf 1679437) (lf 15906726061)) (node (lf 119307817394325) (lf 35737953542169) (lf 6107586579) (lf 141304224555201)) (node (lf 14966579355) (lf 106115557138605) (lf 105181121531399715726983196) (lf 3162443)) (node (lf 11342766243) (lf 46734412161093) (lf 7181459491) (lf 138550948364346))) (node (node (lf 5570256915) (lf 35737416605737) (lf 14832771277) (lf 7449960495)) (node (lf 87421711769747) (lf 106115288703145) (lf 118761551593620) (lf 3260685)) (node (lf 106113677910169) (lf 4362592287) (lf 139103053717661) (lf 3162479)) (node (lf 128105521225897) (lf 125908377215173) (lf 128108474179749) (lf 125358553464916))) (node (node (lf 10182981059645553156114) (lf 3959840803) (lf 14027448523) (lf 17248886993)) (node (lf 2214830101) (lf 105015911211163) (lf 51133398278171) (lf 3162395)) (node (lf 6644080675) (lf 35738221944865) (lf 123710025195727) (lf 1245208)) (node (lf 129204361715875) (lf 44535120453641) (lf 128108407095464) (lf 1917034)))) (node (node (node (lf 13020446866) (lf 11879686309) (lf 12175328513094859710530) (lf 59930565189709)) (node (lf 10671546515) (lf 103366241058964) (lf 14027432137) (lf 140754468831452)) (node (lf 6375612447) (lf 68723570810909) (lf 68725718605909) (lf 3211577)) (node (lf 99517413499043) (lf 6644359235) (lf 123709622460577) (lf 125356405981236))) (node (node (lf 1695903) (lf 11879702695) (lf 5436448837) (lf 139104127639757)) (node (lf 7969714099905612644488) (lf 3825639449) (lf 46734814781461) (lf 3187075)) (node (lf 8191210140627843104918) (lf 139101174472861) (lf 123709890977949) (lf 3211601)) (node (lf 1384489) (lf 11953868503918762827842) (lf 59930162520101) (lf 123158187999296))) (node (node (lf 10403111059) (lf 11879702701) (lf 15906611405) (lf 131407344681134)) (node (lf 120407060603027) (lf 864792845361676440) (lf 6308904982) (lf 3211535)) (node (lf 123705863938201) (lf 12953575611) (lf 6510338139) (lf 3252619)) (node (lf 8560118005452542083208) (lf 1026937276696404162) (lf 127558718357668) (lf 123159932829786))) (node (node (lf 117108525670547) (lf 31339638579221) (lf 13893198023) (lf 1153052362330144944)) (node (lf 6241361941) (lf 103366643761306) (lf 423388398255423514) (lf 3178785)) (node (lf 11476967587) (lf 292766964886405152) (lf 123160269275294) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 468418346611146760) (lf 61030211084331) (lf 1053937981860438178)))) (node (node (node (lf 11275534473) (lf 15906349229) (lf 120410282221763) (lf 68726792429645)) (node (lf 18143619768329) (lf 1515687) (lf 696403) (lf 139104060407996)) (node (lf 4228112407) (lf 106115557187757) (lf 53332555767885) (lf 3277119)) (node (lf 125905692598437) (lf 13624713411) (lf 9445746397716005191840) (lf 105565599039546))) (node (node (lf 1543675923) (lf 12819226795) (lf 7315497029) (lf 15906676909)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 46734747664404) (lf 3260675)) (node (lf 35736342732825) (lf 9298023808194401697964) (lf 139103053766861) (lf 3277149)) (node (lf 3837174991453258285064) (lf 112713432342723) (lf 59930162274341) (lf 138551351017536))) (node (node (lf 46730922074131) (lf 106114751766697) (lf 5436465223) (lf 17248936169)) (node (lf 120409073901723) (lf 34638576115739) (lf 123709622493337) (lf 3326223)) (node (lf 1008894837821505688) (lf 12953575583) (lf 6510338079) (lf 98966247473176)) (node (lf 10994520702001000833058) (lf 5302198343) (lf 7047258185) (lf 138553095848026))) (node (node (lf 117110136316053) (lf 33538930286629) (lf 16040714439) (lf 1153051262549885104)) (node (lf 12684861595) (lf 68723839311931) (lf 122610245001371) (lf 3227941)) (node (lf 29139809902627) (lf 141300197728417) (lf 53332622934096) (lf 119858042454056)) (node (lf 1417261) (lf 128107668906181) (lf 495455339820105802) (lf 1417261)))) (node (node (node (lf 1417373) (lf 4228259887) (lf 129207314800843) (lf 13429788191944845393964)) (node (lf 252219172996694024) (lf 1368215) (lf 745555) (lf 901182)) (node (lf 12819112095) (lf 103916399665309) (lf 68725987057693) (lf 3227973)) (node (lf 1026915284316102818) (lf 55530236715075) (lf 7181475939) (lf 123157785346106))) (node (node (lf 1812127763) (lf 16040583343) (lf 13758980293) (lf 139104127590573)) (node (lf 50031738707987) (lf 12416622745) (lf 121510330671253) (lf 3227913)) (node (lf 10625756950164884652056) (lf 9298023808193998979228) (lf 123709890928797) (lf 3309923)) (node (lf 128104447402149) (lf 125907840311491) (lf 486444291670442020) (lf 128656283091016))) (node (node (lf 46732801155093) (lf 864788446912544936) (lf 7449731147) (lf 17248919785)) (node (lf 1286173) (lf 270248416591036442) (lf 119311240331416) (lf 3277077)) (node (lf 1335331) (lf 1581121) (lf 6376087631) (lf 116558433779736)) (node (lf 102815948431523) (lf 13826064583) (lf 15638241481) (lf 138553498501216))) (node (node (lf 954862087519248530) (lf 252230719546621972) (lf 53331750412361) (lf 6577340466)) (node (lf 14832378013) (lf 68723570860077) (lf 120960977551514) (lf 3162411)) (node (lf 55528357437477) (lf 9445602264933595480224) (lf 123710025212113) (lf 128654135607336)) (node (lf 7315267629) (lf 8560226109437932765320) (lf 131407411765419) (lf 7315267629))))))
set_option maxRecDepth 524288 in
private def p2434502 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13aa39dc2f50e7525862aa855d0f9d24060f5890092bf01e4194828a92bb0adc00881ba92b704840ab495990c600941e485d092af08e411e817292ab07ac498860292a724c43004951806211c4304873503d9253e23a83e0929b049c06d494b91d618342dc49498b3e16e22b6c02d0add15ae2b6802f0ad5222632b865f0c011d461e183fc8e331c643a886848ea7131c08184c08ea31a1c17e878d0a121e2a3a7c2070c051d262e8872982de1ca239fc18110391cf6146828b042a067a38cc7190d091cee13082a5030209ea39ac601041a1822158c13b05620dba394c20903391c663cf85090f391c563538888803b1c6400e402b8e7600aa003c73b000d1bd639d86f48d8f1d2436346b98e921ae235bc7490d6d16a63a785a88d6b1d3c35a46f78e9e1bda36ec74f0db91afe3a786be8e1b1d4c39a470b8ea61ca236dc7530db51bfe3a887148dc31d4437f46d58ea21b822d4c73d0b511b4e39f85a884d71c2c13546cb8e1a09aa015c6d500551b1e369802a803b1b2c00e46c58d8a007235cc6c70039001e35c80068d6f1adc00346b58d6a001a442c6a51109222e353888a91d310fc47442a782760a9c1b54947802a02d24a2c41f09f1250e20f8606928316642c9815309bd24fe3118690927b11e42358674927719bc2368676927300542014937883e11ea492c015016d1b3e0cb81d28bfb17f427f46c39252191401586cf0ea61b0c49286150c26007249ac3c50ba524ce09382ea926318943138024925f078c174492d81de1a22366c6cd005524ae1f683ef070a0ed2494c51f124f0c3c34449258d0e1a14187830d0a3a0072491c55b0d41248602d830f04f9247e077827c8d93007439d86c8923b157424f84cc923714243e144498cde112433a46b18d62001a38fc74f0e3d246617982e88e3b1d4c38e491786361a4248ac0150159244e0b882e892231424342490f84120ba2486c1eb05d1242e1dd85ca9213046c0798156920f0bcc34349058d52124c33a482585820c544124903878a172a480c2f105d203dc40348638c6e218a47fc4fb09f2085c47ec0f710220092470c51f11c21a2247dc5650d4123e611c81ee91ef151c2a2802491eb15042a1802491e70084011833491e31e9417b87b491df06342e648ed84220cd2475c59f0fcd1b363a886cc91d30e5c21248e7820221323a3c7510e8d2396130827a91c7183434248e181d215e246fc2c1070523762ef885a91b7154434e48d986861a7a46bc5df0ced23562cf85ba8da31b4401548d380561b4c3a486e5010d234624f84ce919f0bcc34448cd85fa1a22465c3410d4123261b18578918f06042de481f903e00aa462c05f04fd230e02988b4918304ec2bc4293892e133a057c0af052602da45fc6430ce122f6179827a9177125c25948b98c861a7245bc5d7103522d624b84b4826704cc2bd48b38aaa1a72458c3a90b7122be25086ac915b1a8c34741b183620dba455c2bf051922a63518698914f183434348a58a36228e24d849d0ff9202e2cf860f075a16e2358c7530d611ace35983a510152016402802a9143016c13e483980be20e244fc2a904c20bd413d46c18d82007244ec54d0b3116d62da84b69137125c449c05f09691abe2eb88928d5b1abc356489986820bcc1bf4897860e1a2244ac05f04f9224e1d585b8912300ac32486d50e761d2a19cc397087e0f4219bc339003e0cda418c6a5111e20a431c8830911f1a4c34885471099215e248885690530cbc4144889911222362a0863d0d1d22264198888911705442a1859691131a3c34885431051190622780250a861902443c44b0795220e22583d090ff21fc31e863f1105221643f863b0c72220e404802511030cbc349487f8d1e1a44196880890fb0aac00880a0901314e4404487b89b6166a43cc32b051521de12e837a90eb153c2bc4873878e132a438c02b069a1b4c3a4871690df06642f085cc909f18ec19886908d2b188c296869488b31164427482d858e20b2436c31505111b5e163825d06f11aee01586bb0dad21ae17e82da90d319f425b48678a9a1a82432c3210d2d218e31a802490c30cac349485f8ba22176305868690b70f1c2e548598c7219da42bc6350ced21561a782ea909b18e44264853847600ca428c5590af6213e22d869c909b18ec012484b87861302373c7510dcd212635084650d3d211e1798692908b00ac06186cf0dd31d4c37448438aaa1a82420c4cd08c61a7241fc25d070120f619082ea90770f240124839892e12da41bc2f70d1120d61de84c0906718fc01248318a8a1a3a417c5510d4120b612e8382905714a427d4829865a0092413c6a30c661a42412c1990511208e28486888df71d3c37d48218bbe0f1c202481f8da21c963a78724903b098417e827a90370eac2de4819864e009240bc4990cfd204622088108e4f0e1c215840d07621c9c3a8871a902b173c2e6844d0c6e00922fbc59f0c1a17da409c23f00652046221868e8feb1fd4003480f81b213ea406c3ab0965202e35880068ff7001c0c187fa901314dc01248078c06182410b8443004920163678803803a1acc36146ad8d5a001a400c4210c0d1ffe03087fd800e1fee00e86ad0ea21b02317c6310c5e00923fcc31505d51fde18386868feb00ac35887530d9d1fce367802a8fe30e5c30047ef858a02d23f6c077098d) (ReplayFast.packedGroup 6 0x1afe1a5879c8d7b05f444f42e185ae26b40bb817d137a0d2c1a4869b02d106ce4d080bf036622144b241b3910a211a0b4c9bb027a259a009c26104fe017c02c82d7135a1a7c350855b0ab21afc4db86cd0fe61af437787030d821ba44ca813d018615f4170848102d2004c12581b28d7f0884112822903660b840da80c30bba1bac35f80129383088411481b48da70894402438b8cfe12dc1c586d282fb1a842ac855b0d3e26b40bb8261138205f40bb818104c2145c4ca88a30d921fcc33f8647044a1b4c1c582d904f212da4d9c4e3136527064d889c1093612cc4e1c38b0cfd270635b86b50dda1b4406189bf844a0b824dec9ad0d3a1a7c2ad8559069226de36686d10fe61b044ca83a113621ad2423c9b70aaa211a4d9c9ad04c21a4434782f30a060b6c16c88451363127402c84b48743126c1d084b2908f0984350834b06920d0c4d682d712ce26ec09e805f136609f44d8884693771bbc37886cd132a26e622c8576936f0984271877106860bd434f86a10ab615644d6827d05b60b6402c8844936b0eac2e049b38d220bcc44a49b18a7221324d7c1e10c0526b613082fb00c209f24d0c0bf13421fa24d5c12106fd26a600883ee934326944d0478b8b3e191c3c549a18eea15544d049a384c20d0c17a89a2934b0b4444289a4934f060447249a58a661a4c3478217066a23fc07b810109fe1324238862311d1266e0c085c090230cbc4148811089a13fc4cd84c8908b089442249a384fa0b6c1b482a706d600e4070824500ca1b7436848ff8d2623fc34749a193421f1c43f89810f55268639d88850f55267e3178690933b11c4474499b809a25324c7c72d090510ae2b0855f11a2169c358899b0fe502f624c84b309d613a4350869d017a10ac22f898e93370d244ccc6470d3d265e156849904c2060433f899304fe16842d1806100b21ab4360850d0341265628d85171005264e15682d784c20b5a4c6c27f095f19e425785bc914705dc0be88a29313126c24e86ac930f145c3ea45db8bb6206a4c1c4a70d6926061a186a092ef187c00e874492e717743dd48d18b4a129433f45078a0e1f56240857685af0be40be827a82c306ec0dc8161034502fe05f89610f221f4c3ed86a106960d241a1849f0f92141444988d082231ecc4b987e6817f12a408885ab12c202fc3eb87df0f2a1e0424f82610b5219fa05fc0bf0f1a20c44c040bf8efa258416b85ab0fa61a841a1834906961a7433c84a90b521ebc4b987dd0b4a169c2fa864509de1b4405f86b48b531a841a1834906961a7433c84cd099e0e3c23189790da205dc3ea85a885af098433f849f0fa504464b082d102220b5c3f2878f0fa2127c13087d90ef612a433f84cd099e1a8434e8463071e045c1a483430da21ec44bc897302ee1f8c3eac6b50bea25da16bc2d1022212a44b082d70fae1f7c3ca8781093e26223c5c5bb0fe6183c40142d792c21f543c6878b093e260c46d867f04ce09a426684cf0d42118c08b834905ae1b44277838d0d691f564b08261130e26343bb81810e760ab42ec87ad12e61f542dd827b0d421a74322860f0c220bec4c8c34b131f0d24402498d84c2262e24f867e930f261c4b0859f13161ddc3ea89730e761eb24c5c59f13161dfc4b9897f0ee126260c0873b1311262e39d81810cf212a44c4c6a1099a25e4267498784c21de43e7873b093e1ebc4b987dd130b167c33f49838b3e1e4c4b989818f0a25fe1a1884292fb02fc3fe497b8dba1b124bcc11706921a7423186c70d9a1b7c379897b09d615e405d897892f7098428585070d820be414088e5006e0aac032497985a604f415588e492ef00fc277497586921a74231881f07b125ce4b185470a8a18bc4b8c8290d210446088834112c21a824b7c2610cfd10a621480c092d70e941ec49638d1e1a4c197862e8f3b0d24469470b827a1ae437943918a061a3a121c51703430eb4259411192c206843cf879b0f061e74282849911b622d427584e9099e1a842bb806100b204420d0c96112c60d7c0d082a305861a8434e834b0692090c13083910ef21dec3ba8777093e1c2a1c8c69d12d61f1c3e1875f0302127c266827f0cfe118c02a85a1072125ae4b5805f04fe06043ec87d112db141445a496b8ec623443b049698dde04f2468c4990a0a15dc2bc84590d8e1bcc09e80e109d5115617988e4834306843cf879b0f3a141424c88db096a13ac27484cf0d4215dc2bc80e70072044608880c108aa08ac214c6e90fe506860d084290ef21dec3ba876d0eee098424f86a106960d24385c5050cfe12d427584e90b42168c2bb803908aa1fd2214c2ad0f121e343c585050932236c27586a1017a0d2412141a192c61a8434e834b0692090c13081a10ef21dec3ba8777093e133428284e9099e19fc23184b3096a0e1c01b83918b461fd2121c7890f1a1e2c2828499099a12d42bc84eb099e118c0738039012a1fcc36d806283431a841a4834b0d3a09840d087c70fb21f4424f84cd0a0a19fc27484630aee0e442fa84290fe61c2c20741a184c21a841a4834b0bb2060413d82f305f60be41be837b0262090c0da81a1054202044b488d10f8525a64b387cf0932133a4b3c57910a2145c402496392c625964b282b305521db24b2c771055a1e124b1c6a106861eac3b887850f5e1ec43d6849704c2060413d850505a6)) (q (ReplayFast.packedGroup 6 0x14cc27d80b904c2264c0b4869f05b60bcc17a82fb00ad05a60b487de908b0f1c27042e185c202fa314c4eb085a13ba1c5c7e90aaa1a841a180bf071627e2240c12709fd0e2e05f80130aaa0e2c24086288eef15e40d986ef827a1b1c37946298d420d0c1568349069621144e386290d8e1bcc09e857b086215e2314c69d08c6214409e86ef0daa010a240c4810ad516a62ee801113d5120629982ad0d420d0c34e82610902118c322885109a6025413e82f30d2e1a9431187b489030d0c29982ad1142264c04989ef100616a431484e10bba1204260839b135116a629982ad1142264c1a1834b04c2247c1e384c900a609f4179805780ae1a5a28bc0830d62128433f838f09990e2e2aa86a10686004c2548261017e145c1c5849f0cfe16a426684cf030225e228bc2ad04c20b4429984f909f61ddc28b86a10686024c45184c9087e0e5c15688a113260d2c34e826109c20f1c48f845308c6214421284d3012a09f417989698c461a5a48fc2ad0d4a015c3d8869705e6269a451c0f5009a01ea3bbc2ad0d420d0c1a4834b0d3a098416889f31326145c26c86290bba21144e389bb0eee120437785770d9a10d423183e8908b1a841a183490696098417d84e512d209f23bbc803027a12042bd46298d4a1ea228bc5330982131427d84f900a603d402680db072e10fc13e802f05e6109431786968a1b05dc032827e89cb098448f40578d4a18cc31187b10f6a06042ec878a802702fc00987df00ae0b860b486a080af1f143bc8261017e015c3e7855f0ac2265c3ec89ad13260b8428684e5100627bc3f989bf0d3d0b8624c8779055a09844d8867f096610ac1cd87dd0c5217440ba872911ca181c30184070c8613b4169869e80af1de415687c509c626b40b4869f109205f417a805682fb098413e82db05b2016408a884482d30d0c02bc6a50f5d004e05f816900261a841a18a010d420d0c4fa82e100ae27ea009c5510eee1f5c3e1817d00260d0c1c5c6a50f5905a605f89a30aaa1a841a18a010d420d0c0b482e100af146c28b805f05561a841a4834b0d3a09844c9827f030205dc02b86c90c8a228c1c541698d420d0c0b482e0923f0bec48f41698a361a841a183490696264c0b446bd8872200a009c2ad0d7a004a4d1c0bf13ee268c350834313fe28064fc878093ff1a841a182e113f71a841a4834b13f527f60bb827e93f706cc02b49a384c2268c3c08775055e017c13e82f513f1268e2ac855b055627ec4d187cc9143098417d88a093f7138c0bec9fb00be0aac130817d04fd27ee1a485590ab6015e02f82ab04c2264c13f817700ad27de05f89f70f021554350834313f31a943b846bf8d7e133a4fbc0bf0aaa27d6350834313ea0b8617087cc93eb1a841a183490696264c4d681689347268c170c6a50f55004e15682e1002526b615689ac93e71dac352875a93e30bfc34381fd05b127be1a583490fe527b623f83d707d927ae22c846307d902fe05f879093cf1a841a4834b0d121a142bb81b305fe10cc40249c985b20b7413480c2887b10f424a47d582760daa05fc7d5017e279c15689c89237146448d49c98faa02fc4e489e78ef227364f3877693931f5405f89cd0e331c643e782fd04c223344d2c2db09ca1a8238cc2fd11ca05dc130827d05ae269c3e782d10e32233421c85150d921c043a189a51392234430e49cd817e26f64e689e7137925a60d985790d9a039c4b449cd93ce27324f4c0ff016d279e28488cc93cb045c086809e93c704642a9c5530fe5269601c803d05be19fc11189d28fab269427180bf0faa1de415689ce93c3098417e88cd0d0e10e416b892113bf149435c8736939f0bf413088cd0d0e247c39cc4390a4a1ce416b801c8fab1f5442146d384c2239416c869f04061b4a4bdc97b00c926f613082fd119a24a416d86a10a3a156c4de47d5939e1df2043c51d0fa9010e26984cd0086021a4eec34306920d2c13082fd13ba2334494868711ca09f428e820300aa155435c86c10d921a7437686e10e861b0c061861d05be05ec0ec49dd85fa2334494868711ca147410189d493b700dc25184ce93ab200c4ea87f2939f02fc15689ce93b3014c26249d788fe15ea4eac5590366116428e870b0af5274e2f981d893a30f1c2e949cf89c62736466851d12520d241a5826105fa239416b89bd02ee200c36482df0fe61c042ac81d90d861a724e5c3c70981272647282d702ee1ff24e3c55506860d241a589bb05ae200a01fc4a3007e133a4e2c3c1098126f613082d704fa1ae401c86ed018526ee37887f308b204f42bd49b9821a15e24d2c0bf134a0e840eac26105fa1a1c16c869f0c1617bc0ea86430c061f724d2c9a5017d21062b188409367118c26649a5934a0e843bc49a586920d2c27189a1855a098417e88cd0d0e264c47289ad04fa10e40bb8059095a1b0436286b50cfe1b9c37085a50186076416f43a18a3223320d9c559137102fe05f81b307412046299868f0d26204447f499580ba02821d0c78d10861e541a188850f09015e36687f3132a015c42384b480af017402b86c107421ac2359c9a10cfe16f413386b29343168c2d086b092cf155414941b3817e06cc3ef8967134a1f124b3c779110a1ebc1a182a505ea269c3ec869f0d4218cc23282f51366043c1b541b383661fa2423c49b093a1ac23cec17103d9) (q (ReplayFast.packedGroup 6 0xd241a58993119a1a1c45084390f7a00442ee855f0d3a118417e88cd0d0e10e44c989908abf16a440242d386861ecc4e686a900ae0bf41a183410abe02f416983ed855a269a05ec057017a0bf415583ed0ae3269c3e343ed84c20fb22afc9cd0d52015c1a0809b13ee10ae15688cd0a06098417e83ed93b209f217dc6a90926177c201859d0cee19b423b82f98296044612a803281372734155805705fa09842b9881d05ae09f40ba80530136044415587b914061a7446689e10b5227fa088c4c5017b140c466409b8bbe21742e64057868609844e6809b017a0bcc08887b7055a09ec13e817700a60be43e6889500b21dac26d81530586006c3e080ad092e020414984d10ac60f5402b42f993260ab426b876b11420fb2088c6a305e60d0c1a58261055a264c4d3827b04fa05dc08889ad00be016417d87b10eca0cb441484db02a623d421384910f761664360854d12f1044617982ad04c209ec0bb89a70d460d0c16882f90f621f1c26b88110eca1f4408883e50d390be61a1842b05f11506319868e885f157c34e442b8a7a150441487aa817b02f43f443ed86860d241a584d50f82177400883ed07ae1b4401586fb0e12092c0b043ed87da0fac22c842e817b17ac1a18993135a098435183410d2a140c2c5852d0a8626c42b887ad093202f44cf867f08561ed22b8c6a30ae117ae35183430bd6223c3d545eb8d460d0434a858b0ae30dfc12d88f4822315743e8409b939a044404d4517830209fa088c3430682098416882ad02220bcc44a85170f6e1dac354852782a60b0c1c08211067a0414080859d016e124c00d451784c20ab41798895134e0d0c17d86a30f621d94196882902a623d421dc4910b390bee1a182f90a8220a43d942f98c6622b2088c2ad06860d041308111134e225428b86a3104e0b4e3d889f50ec904463f4834906860be408882ad04c206042ec827f00b212bc359867f0df21c142d183b282231a8c16982f905f60d0c088854d104e1ec44fc8885111621343e886990932157c2818991081213b2088c6a305a60d0c1a086930a0614b419787d10c660442197c49909d504462b887ac8163012c03d409b939a026c3e482ad068602c44d38527055a0984197827c81630ab41a1834906960d0417982fb05f202c40c0811104c209fc197c05313f615743eb40b185e60ab42b981110fca145c049801708761f042ee801108c21b1c01586f30e12050412580a104f2257204dc2ad06860d044e6809b134e02c43e687ab0f8e18cc19785718d461a6447a825b06fe1634286c8b90ce502c615689a706860d044e682d10a1a149c3db86a90bd61dac0a982c30702084419e853f00ea16742cb89fb0162122c04685708bd70ab4130827d04f61a74029817713f60f943eb45278d4614f434788310c661ec2286c3430682143408885178f6e1dac35489f48a1b0ab4130827d04f61a74029817707ca186a253c25b0ce510ee249882087cb127c26784cd0a2e118c4f741118d4627aa04dc34106860bcc04d843b0d3a0b4c17c82fb055a09841f2811113de264436d8629094e129403289fd0d610446322811087cb0d041a182f3013610ec17d85730a1a27bc386852707c910ee3e6875f0f561a8c4fa43e585f20d241a1834b00561c2412582fb13220bcc15682610bd6186c029827f02ee1a741a4834b0da21bec36386e5008617d44ba86b50bba128c0b0867f07ce0f9421d45f58006128435f45eb8d761d34324869c8a1b1a741a5846305f60ab41308043099a1b8c37284a309421b6c28686b682231fa4351811081371a7416982f905f6026c24f84cd09de13ac231842d132110ee2f585f508750ece0d1824b0369026e17c82fb05e60ab41a18349069609842b983b313de1b1c37981410136014c30d87cd0f5622143e1461b8c3627ec3eb86958d461a4a04dc27f013605dc28b43b38d3a191422d845f08c616a426984cd010612841d987cd0f861f2c351869487670ab42b98a09076609fc02984c50c3714f429487d6876705dc0c086b50d5a1d04362871b0c360ecc21d4a098a06149c39986ad02ee276413f41fb82c607ec0ec416782ce061a503c9df0abe2642502c2d90bde1a7a501c8cd05fa1a1c21c82ad09ca0d2c1a489910abe268439c4a0186920d2c4c989ad1342143c05e49ff8a2614544c849c7893e2334266869d01de144c1eb89c687e30fc41ca83cc93f714a426249f992c61f8a4f9c5430d25258e4b1854313e525d61a589749067017c43e463d8c7a20ca4fbc75f13eb054c161837c93e7258c4cf832d11e927ae29e8692885f10bc4c841bb837606dc10e824a865f0cbc38a446188b211841f649dd8a3e274e1808688939f238404386c0939b004c3c849c786920d2c35d89910e9a0bfc32489bf8c2a1a1a4dec397087e0f324ddc8a30991268e24c84b289030f542404997827203bc2bc49798daa1ab41ea8042923f14cc26247198e3e0eba0b5c16b13a51b4e155889489031284266438f892e13321c5c38f07b10b8624084f883ab0f1c2ef81698c42172a02bc6b113dd004e00980570ef20ab438c84e302d21f140ea834b069226820b4c4a9055a138c4e7405780ae02fe156877c80af004c02b89cd09c6277435088490ab624a417e88cd0d0e14743694057937a004e05f801307161f7c17089610ef2158c2b2854d0fbe) (ReplayFast.packedGroup 6 0x11d623a885288bf1a8434e84e90456117c4484aaf88821092556c7a103021dba555c01f0a95246e02780da8fff246c3e2850f0f9d126e24d817b0ffd2aa600a81d2954f00540e846ff860e1bfa02bc26d00ad22561578894802709b4009494b8bd2252a314c6110c512a9607a80248dff0c3c37f4057835e015a526c4111499254623c895092bb17744ae471b85821c6a0b5c1fd02d51e7611a879c942705bc5094469880211a42024a09809e2822551c31b0d25209e195882695431a242bc8205153f043423f4a9d8aa214242bb4a9b91d213e254cc72905d101ee004807a908b132442284c4952f01dc54ac2cb05192a4e15e828895230b1c1444a8f82de067a546c1eb0c050dbe09d830704930dac1b7821f04912a2e02984c887db0bfc1f64a89873616e2543c00b00f52a1621c84330af9275e2ac89d6950700dc13e4a818c1a167c4538a7f8b760bcc0ba828894fb188c3474a7b81d60daa53cc54d0d3929de3508a75822e133a539c64314e30d0434f4a6f861629b6291868894d70c2434381ff06dd0e9e29083a7096526ce2d683b088cb11944d94a6983260a3a533c2f70d0d299603e828e94c70c241b44a61884213e2434c2af112a017c43448618d4a218252fc1ff06d1297631188ac94b703641774a598c1a16ea496c30f125a0a0a52bc5190d09295627485ed0d391cbe397848294a70bcc14149fd81b213fa35bc26313f909ae35b826a94a315544604a4f80ee13121f0c40307c21012526c62b077e180423b839894970d3c52480f50ff1292615d828a948f09743374a4586420ba2521c103110e002c03e4a4183d6181a51cc28d0512040451c4a3f851228f618e831f004928ee14682890b9a173c080844d1473085c0124a378aaa1a74266846307b128d60f482e9047e180a519c2eb05e2041410580249307113c0828024894b12944c1426784ce19fa2a1ca2f0a8623d442684ef86461a42214c4ef09d2044c072842894631bb40604a2f8d261a3c192884c945b124c26a85929163185c45846ff85fa0c341a686ff0d8111fe04385770af211fc074880494571a9412e86768aeb15d41b54a298d3e212408682210fe5289e24986a90b39289600e87450c39288e2d785268d671acc27d4a218272146c2bc4a1f820201ea50ec10501f20bb250dc55d0d39286621f84228fab0ad43ea4a1781ee036a50ac53d1159284e10481ec94230cac3528a110c761a42508c6a506561a4c50882c70d4a0cac348884d0c66040c0cf828e82af03fc0ab4a118d4a0cac348884d0516040c3494461875a0e9423049638d4e258a507c17f02f21ff2506c17b04c609fa505c2c10541282609180908cab19542cc4a07893e153c2664a0384d20b62500c5610d41016e187805b050525e60d6823d12f127fe1be866906f116861cf85a10b79121622c848493f30d1c40249f78aba1a824fac49f0a9e133a4f5c5191175278624b867e89a3125c268410f89f211e4300410d821a043c35049d9857a0a324e3c457090904761d5811d0d5d26e6190828e935b143c34449a78932143c25a404980b201224d0c30502720daa4cfc519112d264e0f482f092f308d43014975860e0da246ac1ef05dd0f5e2b183d70999222e17988778a061a2242ec6450d99209e35286909043185c4cd84350d09207601c80c0902313ac1a080b905d50c4e18986b90e251fee352887682fb05f44ef440d870e10322abc55713711f4635c871306211f0618a82e88ebb0d2c49140e78e9a0dac07580e711691d3607880ed11691d060bd88468e730bf4343471b83520d54150470d83d2180a2d6c5ad0d091bce258827e8b5b19fc2d684b28dcb09fc2db84b88dc717640c085ba8db704b409382ec82b316842d186ac823b19e425b40b7816e02cc08e81588da7188c30046bf875a0e943fe46b388e213fa314c18311a9186e316862b004917d603b828a8bd70cc419980248b530c8c19288f7004a1134347458b81a213fa1f0c39507c115c6175820b05e1157e0cc85cc8a4f19ec13d412182420552230c17b0ff510ae18683ed8c321a1a1f2c5a304c619fa17dc2c910d90b4e25083d509a10aae02a80bd84ca09f204dc95f1031015e02b89cd05a6026c05e85731326280c50082ab05f502f61688681066e1aa41a4834b017a15c417dc2ad119a139413082fd04fa1a1c4c9857305f60f9426b87b90e72280c4e343e585f6233417e868708720ab4272826104fa264c2b9875d140e157a17dc4db09aa1d7a05ec2fd0d0e182c4c9857308c2124c2ef866d0c86280c34e409b8136273416880570d020b4c19b86a905fa0d0405e852707d902f604d805707ca02f204dc0570b16026c4e682d100ae1a0416983370d520d0417d801b08560cdc3af82c302a60e0405b821102020cf217dc2d10d020bec19b409b80ae0bf413086d301350b4e16980570b170d241a585719342143c46642fb939a1aa424982fd119a1a1c281860b0b3a054c00b82fa87cb0bf413086d285a7015c4e683e505a50fb61f6876485570bf41308573055615c426a873f05ae09f43dd8a03138e27821f2c34307ca1eac26b84d508c21d6a1f2c2fd068209842b986a907ca27dc15684d709aa264c3ae8a03119a1a1c13e84e50abf271c39c43e585fa09842b982ab1326280c46686871142207434e873902ee0f92230c2ab05fa)))) (q (q (ReplayFast.packedGroup 6 0x7c405784f106e204b41f88a390a5204b449b89510add0fc6441800d16d902be59681f108960fc45ba83f707f20fd45bb84bf077202ba49bc1e1128600ca057ca390a6614a428185e5126e193432580af0eb30d5c01940af96f2047c5c380af03c22c740c789cd0f3e1e5c5288758926f24dc4d78b8716f20d540194b87825204945c2c051001d2e0e17e82f70f092e063d088370f612dfe40c828a965b2bbc5964b7986ba1aac118c23f04612cb65bc8b8107ea07c42ea85330a5228e425f85e5165a2dfc225881914912cb61a086ab16592e060f88b75889626f45ba83cc965b2cb4339820f042209641478b7f939a1e943d087a7155a224a5bec39716e51f5634487df0f6e1f543b54b7b805e0494474850096f30d0443381f116ef0ce44418b7580162dce28080f9024a036a5b8ca3d051d07c655e81f115de2d444a24b6f825a2db64a88032928b25140194b6996c62da41e54b6b89f213ec4de8b4916812da60118ac686e308fc30041f183e20dc45778a9a96cb00cc23889fc957327f40074a9b901e2d8427c43718682219c1b8409b8576026c144437183e22a6c1aa81f515722d941e485c709f22c2c474847308ce2d840678025094e096c1b8821896cf1e443f387e90f46098417e8a050e712d9655c834110ce13e42ef8b63887e0e5c1e54b3d90320a3a54dcaef167a2a6c1ae4b3d805e23a459e4b5384c20bd416d4ab9957207c458580d916a62d861cb800e955b2ab43c14b5585761cf255ccb550682219c55c4b5f8b0616143394a9b80622a6a5aecb2916b70fd4222849495732c2c0928b4909f210fc1cb8ab896b31a943394b57942e1a5a5aac33916a72bbc27c4b49809a2d2a577c34110cd0f4e1fa844507a508ee222867283e308ec0f88abd15c1214e0c78218847707c455e8033046e214c11d85c702e508ee5a8802d047600340048b0b01b62d2c0108ab996820f3211dc1f1001a2ae457785c7047600cc06b812d09fa23a420d8b48847708ec5a7c1e502e52bbe55c81f106722bbc0968ae095df13f406b8ae0957307c45a785c715de23a45a88033025a2d4455c803296a308fc11b860295df2bbc5a9812d16a12d4e27e80cb16a300cc429823702e52d3e00683d1067200845774b3f8d5219ca577caef167b04b409284fc95df002459e41f195de2cfc0f883f7005e00243598b4b09892d365a28079031e00925a5c0f501b507c60178aef006200245a585c7169a11c423c860103e12d364a2802f006200240f8c6b301b6007c0f88b1c969700bc577800d00120f3401080db0d652d061fb84c490d709844354b3f801a2d0459f84131693177c1e54b47816602d407d807e968b20645a1c2bb05112cfe0178aef1682003400485df167e0f2a58bcb170f8d2d06577802f0672002400683d1167f008459ec0db09fd2bbe35982e715de171c58e4b3b8b7a252c3c981810efd2bbe1a0886715dd2ce616485f495df1acc17180d105ce00341cd85d509f2104c20f8467079a0fdc599859315de2cde0ba8b2e966b18343714b3386822cc658f86a0965f23ac2de87e0965b190c34f4b27964e1fa2463c77d118e1f82595c25f16531aac3394b278fb61f24592c7910cab232432a4b2385120a3c15f807c964315543ef4b1f8aaa1f6a475c8eb0fc12c7614e81729637069c0b94b198aaa1f6258bc5190fb12c56144828f059601f2589c59f0b792c461928024961f009420d8952954f28f455349f38042008c19e47158d4e27cc38a443b8d5210ea586c3550701126e40d89b10972126c2594b0b8d6623a427f4b098992014c13e4b078ce619b411682070bc2097a578c02510322bc243dc49310f52c162f0855e92fb065414840bb817625f2581c0d700652c0637380c095ff0b0c1504afd8e12092257dc5850b021302118c2310ce52b963478ae50d29265609b899495f31bdc36249c785e6208a1f7c421158d0fae1f589c707dd2bde01283c9098106de15b8011036d2bd626b8acb09892bce00d80b3015a164426e4ac38ad22b0a42ec64710b92bc6039828a9193155428c86891192210a276c50f09d92bbe01289758cd2197c10c48198652206235ec4fb09f2034420d802483ff0c1c4ba836b0fee225c0ff8a2901d61af2576c323125d04862ce81210b252bae0c685ce95d3062c1444ae78d261a3c572c6390bd5079e0f3803295c7199c2cb4ae186b200ca56fc319062e009256ec32515b70c8c0124ad98d261a3c192863c8a871a8c2a14ad78d3e21244484a5f840a297a56ac64b15a719340194ad18c02181c11c864b00652b3e3f085d90ef9296610287d0947314d4298802486770afc03b833a9127167c52c455f8332157c2e7844d14710cee2fa828d01360854082833a8cab155424b8519116624a42bc889303661a84086822b0ddd18be31786028ca7194c32a4933825a24ca566c4c5099213541e64acb8a7614fc0124ac98a6213fa563c6070c0208e40f64ac5801a10740f74ac3883600942978ac1819613ea48dc12312352afe0ba8218957b04b455c4abb8a1e1a121f4c5d707560fa239bc59f114e183447186470b7622c407882010d72200c39b87f30ab615842924ab9824a13ea553c0d105dd20762f28aa6822b13b4274811510392ade2f28676956b096c1c1443d88ce10f2044c089001d2ace4e687829563161c0a889310ce5) (ReplayFast.packedGroup 6 0x48e21f8339147a171c17482eb16e2036455281df16c1024609180908adb00c42b647b7805e2d2239dc7e10efa1ecc39d879087f31f240f3c5ff0fd1013e02781e70f6e14cc1fc47b783ce112c02785c70bbe178444384bf0a0614a45cb87b692ff155c23f47b78f6e2de449b47b78f4e1edc4bf87de96f3233c14749378d122e0c3c188970f2d07b65c189370f05079e0f381ed16cf22145bd47a98f462c7c4c041ed915a079e02785e103ce171c0f683c90f522e5c5bd47a98bc2138c2e383c90f522d465a88b668f5315cc2548b4513d62de43f347998f320d0c3d44b798f461df43d983f50ece0acc3f482f714ce20dc1b58a5f0c2604dc4ef49eb89ae293a0f6c39b03da0f2e3f487c913d61f6a0f6c04f0bbe0f2c22281ed171a1aa44a0854d0ace2de40194b8d96c613e4569c54d13530fd43504431886226a248fc9cd0f3d160e4d4876687eb1e8c1a187b283db079c0f641238256048c27e41ed805e23a417041e7809e079c08783c90b8e026c5c981ed15a6180c5ae891f0ade13ea0f6c10f07ea1aa4569860316ba247c27d81ed094e082c12d858706fd07b60f68b8f04aa2d7c26243f5821e2b4c3018b5d123e13ec2c184c507ea00ca2c1c5850b062e3248fc91f172225625ccc0cf09f52e4e02781e7021e0f242f085c716d22d6c5c98b97968a1f525c9cb690d562e2c5c6cb070c052e2e3218b9496d315a427d8b7d0236195c32c859883cf013c2ef8b6316d21804303864b05c2079a087c41f021d2e260ee824d04312e1e2aa879e97030aa40ff4b55883e159c27c41d985be0b6c11181d8926f0c1c3cb491f819e003a479c37b06fe0b34484418595f20612441c4b701de12ca429c04b001d17fe28c87da87eb0f3420d8b5d0c0607745c743cd8c0208e43034373831205ca1b8c195051106fe23988e8809f026c1b9893706e2250c2f28021087e0f3c57784ff17161a5c418894d009e06fc479437186e2179c1fb8373126e29f444286970cae0fd41e1891f0bd6040419a820b0c5d0dce1b8809b079a17fc2258883097e28e41b9894304b61f5440c88530cae0aec1bd48538faa26bc5aa45ff879a0dc45c082e108360ce44de894307ee2e1c32d85ff17121f5442984c49713052c513485380f201c440c802510a6003a5c3c37117020b844de83f70836250c19c8b7d09f62e342624b8186e22e4c4a185e50042008c21f8b8715dd2db617e82de96bb079c30143f5867218021e6c37116ba112c44184bf14720dcc1e6894307ea2e045b68b8909ea17fc3ea8b97001e023c0284b97831e05cc14b828c97132e2400780d50a0204ac0284b8983c2181a5b6c6ab16d92e063558ad516db1d3c3394b5d86e22db44a185e50042008c21f83cf15de13fc5c582e1129a002456a860503da1314018825316be2d725bec0cb01aa2df25b6c3710bce0fdc5c483c3098a2e4c5c086430cae29e45b68b95972a23643d14b9591661eba5c0cb81171b15a45c687d497270dc42f383f7171213145c5841f07862b4c30181e7171e2e460ee8032971f0094037c06f001d2e3603c807116fb2df40124b8b89f2049c27f4b8987a20ce4010802309f22e1e27f894d00122b1a5c0c4fb154a01345bec9af001d2dee3d18b1f13021eca1b8cb73126e22b45b9893706e22dec1fb85e50baa24dc5be8b0b123e049e0938b4896fb153449b839b07a20ce421384ff024e15bc22986a1110a2afc5b58b130f921df43d187db0f6605fc510899096f72dcc49b8371013626f41e683cf09fe008434b8831129a246c479804d037f179c15e89d9037e0a825bcc6a904aa14325bbc8b904812dce1cd85d516e52dd63508abf16d6252c3f44b738fc21fa44a587e696db0fdc1fa859286e313e41b8833896d71e841a187b096a31df43d180570f212bbe4de83cd089613e255fc7a506861ed2528c1810f2924de299888291e3095433943738a52220a1b8c4f916d600bc47442318f8e2c5c45d41f197021a2447188f0813707c404d852d1665026e55f85c701360dcc1b88937072a0e5c0f8844b15de14bc0128a510a020b9c17182190cd608c2577cabf03e2112c04d837306e20f04006854b003e034408288d586b223521b8c3970c0e2d443f882e70a0204b41b84abf86e60e5c04d81f116da28e45b781f116da28e41b983b90bce09641cd809b072e17545778501165e0b9c1718abe96df078c3034b6d83e22cb6281839b025108c64ba82190462196c58ec47b0065250e2f085e5079924de0968b7a90ff184c323880486e707c41b9852916650fc606c800e86e707c40fac3f9110504a645d87c8815f04a4019409b83e2026c5a880af001a2dbc0fa40af83e224dc29480ae86bb11e42b740af815e171c0f883f9097e0d742f08341139a210c3cf435d852a0a320fac00b08422dca04dc0af01360f040068943025a07c42e3844b07360fc4404852d0ade00c41ae81f510fe20a41b9821887e3002c09685e107e21f54528c5670b0215fc118803287e3140c19d83f092a314bc012494383e2026c0058b7c87e30fc403e82bf0512233c45d87cc87e30a3c46787e88677040c1f8409b83e224dc05785c70bc214a43ea844b01360cea3eac9cd0f450cee29984bf08960d045b385330a52140c1a0833b051e0bcc3ea4937815e07c41fcc5df110d0fc6082828e86e311e401940af965a)) (q (ReplayFast.packedGroup 6 0xee428085e709e61fa434287e10c1a1f742aa84dd108513ce12d88011112082c47941f5817a28e4225809b009e2b7c17582e901b207d20efc0bd0a66140c04d83c1009e077c3f488cf05d1119e51c860709ea15c21e7c25b15be08620efc3c11472112c0ef83f114650f2e56f82ec849f02f4127880909e6026c2a68571052f22144d4424f879e093c1cd83ca849f02f4225852f004a15fc2c08297049e10fc33943cf88ce02f429983cf07822dca27bc4f30ae228e226ec7e912fe1a22233c3cf0fe210fe3218a78879f02f4279844b013628cc02742978ace15a4019422f845e1f720f9c1f312921e4a0f9c94913361dfa088c2e9045a0dea05ec0bd072e044427c41c195c616520d8c6a906fe19ac2cc4111817a0e5c00581c1022213fc1708b568223026c05e81c1072e0b8408784ff0016285c4a680f3036204442a6839b0baa2dd2088c11113fe07cc2f282bb0fa90446354856702220dfa0f9c5e704ba0b041bc41b187820034005839709fe253400f81f301e60b8450b839b036200cc569825506fe0de432b8297048108ee34b83bd15b5070605e839709fe03440e083cf10ca043c170839b0baa08ec21383b70bce06bc21f82f30636119c2a1856e88cf153422985670e0510fe34b81c0847702f41cb84ff01a208ec0e043cf877e08ee56d8696838302f41cb810f05c213fc11d80d101360f3c1728b7305e619a432b800b07360eec1e085e1077e06c451e803300fe090414b8791053e2bcc0e043cf879e2dca1fbc7910fd20c1c3d943cf8736171c1e083bf0362009401981db12e908ee05e839709fe0b841e780d101360fdc11d83b7004a28f417481db040e119c019423b8a9a026c2f384dd0066094c11d82e9147a111428643f7817a0e5c27f82e1021e0f3c1cd85d5087e0fdc05e839709fe0b841e780d10a9a179c26e803316b6094c28644dd873606c423383bd04b20092233c46b08f219ca1fbc0bd072e13fc170810f079e15341cd85d50ace00cc1fb843f8bca0f421fbc0bd072e13fc068809b0bce094c11d825303522dda11dc1db047208ec01243cf81a2026c1cd85c707760f042f083bf004a06c401981db049e08641798a3d0ade006c2a6869d0c861e44339824116be161c14b829f016a07060e087c8821f0b8408783cd00650dce45c8b0e817b0dcc05e804f01360f3c2a68b6109ee0baa1e7c373017a013c04d83cf087e13dc09183cf09ee0bc41fb81e30256003c012810100a10fde1e784f705e207a45b2800e879f13fc172860686e702f402786bd03c613ec06b84f9083e026c174880f042a003c4808957006502f61fb80bd009e024404d839b0baa119c2a6899d09fe0b8426e8373035e17944a183cf084e1a5c41885a905e60b942a186570cd2069401984530e0723ac35087e10b7a16e4101869d0f2208ac124c7db0f660aa41a386cd100a1c0c09c8248834b06941204373817a02442ea839b06e513760278467133a0b842a683f7017a026c1cd85d509ba17944fe82e903ca00cc2b386a10fd2243c4bfc8eb0fc21a742dc894b0456186434187bf12fe1f724fec0bd05e61fa4487c687118f1f84443c60d0fcd137605e80910baa0e6c1e84467809e0fdc05e809101360e6c2ea8aef110e17940ef82e906460f4647587e116760f442de437391d6231c3c841bf834e0dca05ec04f01220e6c2e383f7001217842ef801b017a150c34b82f306460c944ac8b6309fe0b940b984dd052e0a7c5a387c903821e4205ec5c707ee17842ef804f0122026c2ea80bd133a13fc17081bf03be0ba41088317035611ac23c8567165106fe068839b12b206ac0d8c567079502f60af839b09f2221c47481bf03ee077c229846705d20bcc10883170ce61aac2b9896503621a743c886a104561f9c35087e90f7a1ecc344868709020d1c30986d1100a1ad407780bc83631f9c4b2877d0f221fa43de87b30aca1a2434381ff068a184c36688050e5a24b407581b107d5221e27c84fb087e1b5e068802487ef013c54d899d15710f4e0ef817287a329443c042318d5225020e0c8690ecd048e0f582f08123013c04d81230122112c25f8a39147a243c5b84091809e048c04883f7097a07044de89fd04610ce618a8b388463179c118818b001d08c64ec85e68383171c1e48b708123048c2628071001e013c091809b10ca293c262807900e20f441188339087e13e45648909078600642f382e1088a062c44384790122070436b8289038e2ca20e0c5e7062a0a1459481c1054108c62e383c912b228f411843d18246013c04d84c507a201c452783d3137a179c00c8aef05c2159c0078887831600cc0f281a504a60ba414281c887a71314038807907860ce21e8c07100f20f2419cca3d004a08c617481f583be003a091c1f5024508be28c87ca8247299402783d3079e026c09185d5110e17941cd89fd07a2003c520802300422cdc19c886514822b44355839b046227f41178b79164508be0198b4f12ae08bc3394b7985e629040188b2b0c861fa445388b30fb92b46017802d0c9e2caa118c2310fc9221e532804f0136048c1cd85d516f22b4459b804f0136048c5bc89fd09f2159c4434b7981ae15a427e4b4f969e00ca5b0c8b90c012996027886507360f2c027809b024627f42e384f90ace15a4443c00f035700cc0f281ab02e50ce618a82fb14c9) (q (ReplayFast.packedGroup 6 0x150c58f433b8fd201443f388eb0efa1e4459a87e086030d3c17441b191c606c42fb429989620a0a09bc2b3056a1d5204ec071099101460288633013a04dc5b3417d8aaa1eba09bc6330a5a22b2067c4d90fd902f6045800e80a30cec0be81370c4217440cd80bd03262b1c20d802505ae10842ef800f0f92033c036805101020a64045896705260a2c26f87db0a9a03f408281c085af01e41fd417d817a178427187a3139a15cc3f4877d0f220bf4466873900ae0ab416b84390d3e1a8442484e502f90b7617e826105b1090615682b70ead04de3f48241017a17843be85d50bbe1e8c2d587bd0fce04dc1a486450c8e0c043448687087218542f7833f0d420b742b280e510090cfe281864506961a6c4f7899110ba120438e85230a3e1cb43e483b50fb612144f5858286030bcc17f830105120a2c0cd833f0d4215342b28b1f100a07c42138aa509f50cfe17b87b306020bfc1a0834b0d36264404387db0d520cfa1a4c5ab11b21a7c34e88b30f660d041a4834b163e158c35486bb0e421cc419f86890d0e140c21c8615100a1214291892b0f9200444f58766867f0bcc17f830105120df4402819b02a2109c012413785460aec15f87b307ea1d9c46c82f714ce0dac09b8a5f10920cfa19dc5c3009d090605e85e116a108362fe82ee83cb0c5c10682e8817b02742e285c30c4217842ef86370c6a218c06880bd026b2b7c42a40bd81a20b44120854d026a09b451e8b7103ea24cc177807903ca00cc2b380bc826b1534068813507a20baa09ac9830202132409a424181a2090419d84fa84830f441204471947213ea120c0d105d6260c27d409d8bc2013c04e85d109e61ca42a18471032205b4404868f0d2e199c32b8669064a0094228841304820b8c27d812d0add09061788241160511c604e804f0ba211c4279c86503362022238c04f013a17442a185e1033a08543948b3305d111ae51e82ea87f728e4264437389f613e40688417004906c6281840709f104c60f8859907f6165a04ec131013a178402781b10ba2066c2a6886706820dcc068831f05d510fe1648af083631d2421f86028263027402781310ba2066c0d880d70d7a140420d835b146506c61a681df006504c604e834d03be178402785d10e52180c30386430d3e0d0420d87290066035c0d884fb026228742a5434d8c9a1c320f8c52b12a1077e20f864b0c0106c606b81df1585044645182f082130d3c57f409d813a177c2f0804f0baa04242a681110fd21df43de81f10fb606c41b141f18a9a1a7432186a10952138c2b985290ace15a44f584c1099200cc3b38b5f00a60adc008825513ca07c4050411184da153416880bd0ace15a43f4877d0f7a1f9c3e48033092e086c42083a70d3a1a841498341022e217436c834d012611ac29188050c2a1a1c17983090f661aa4164811088d722d434480ed006e018a1a6c293022e1b1c38b86d10df61d9c15b8011069a05844ca82471009042604e85df0bc2013c2ea854d026a1fa43be87bd0fce1e4434e86a104560d0427987db0d8606c40848347098213242b787b309c202ac2358471014e114456f89fe89e7153434e86430d420ab425484e30ae614a42b385690982132401984d716be014c3b38255002221f44f281f088cf14a426041358d3a1a843f387e90f7a1f243c8822b0c8a125c14983a7022e04d4291880508630c344df4135916a1a24030830d100902f634e86a1017a08ac32287e90f7a1f243ed88e103ce295c4c386890af21854402813514b106c6350869d0456140c51c86890af207dc54f40bd8d421a7411587eb0f7e1f2c3ee85191542295a04ec09d017a177c2f0804f03620d8c51c819b0ba10d8e26084c900ee13820d8c7e90efa1f9c3c88b1f0fb60ab4350869d0682191c36181170aae0d1c26785030f6619f426084c91612138405582f3014e27fa098c4fb05da085451c409d817a12a402784e30a5220ac26084c909ae228c2ef85e100a615cc2ea87e90efa1ef43b382b7002202740508085026207c418a834f036107c600882b70fce1ecc09b81f106c621743998525086a10c21b1c69f0d3a0d141b285630da21bec0b041f18d121a1410283630d3e212443f40bd83e202f45938315069e0aec52587f905d221b414589ff01b2066c0c9807d014607bc11ac2350541093e0118aaa817b1784027824f0bc207c402780bc88830cec59140bd8fd2140c34482f3164e1aac05e85d10326110407c854b088e119c174834106b21a7c3218b2a88cf23e458344418a02110451e81f591aa0baa0f8c1f10bbe178402784670462124456f81f50dae13ea26ec4a70049119e0f885e1009e093a1fbc8411009093e40785d109f213ec068824f0336064c0128417001d093e394824f05d20f461a089650f661e440ff87e8867f043443f424f842a0cfa0f8c52b0a5e00942f0804f03e22b7c0fac5d1069e066c54c41f1809e14ac29780bd0049077e10a82ec817b140c2e8819b0fd20fdc344409b8066035c28040918b1a0dfa027c04f165a02f2027c0bd0a66077c2948a39097e112c281839b0baa07d4027809111d61fa40f886850fc218342de87b502ea225c5b8879081230e5c3f88b6f1715013e05e853303be112c04d839b0baa013c048894307a228e40f1846683eb02f429981df0a5228e4127850301360e6c2ea81f5072e) (ReplayFast.packedGroup 6 0x36c0194145801a0fba08dc04f0a9a07140f88025173215340f88a61009e071401285e5001e046c32b8659024b164c2cc814f09bd046e0ef818b0bca2d740a281c109be01cc54a40db8c9a2d7206ac0990a9a014406a8155164201442a6809901aa0554027804b0bca06fc27d836301b6013426440db89f6298412c801f0046013c06d800f16fa049408d81890cae0cdc1c082cd143e13220dfc0990096140c0df81dd8f4623343c841bf832a140c4678a9282ab008c294882b14c22da45a48acc81ab02642a68155009617941278a6104b2007c01181bf001e13ec27c891b01aa107c56a8945092a1c6c59441bf83c206fa0aac20d0132012c0aa854d043213ec5aa80d500662b540ee860284331534530825904321aa400789af03be196432684670b31086619b800f031306240f0821882ab15341e78195004620640aa8b8912890f3e2a68a61079e003c4d7864307ea1a7a1e7c19509f601344ec420d8132012c281820d079e1fa2233c14b00650f3e281893704b209e412c8503126e1aa434482f311bd09e60a5858d15aa2cfa113c2cd02a60e0a106c04b01321fa40ca8259119e08640ee81df006605540e3c7a3106e1eca0aac6a9029620b204cc54d0132189c3f4860b0d0a140c35e409980a20264025854d009e05543c78b190fca07142c1846703c6071c281827909f5071e44b8689038e1ec20aac54d02aa2c6204cc54d08ce012c106809903c604cc3f48791079e140c27d84f901ae107c11343cf8046225c34487b3038f0bcc0e383ce84f32d5406b8226841b012c2f285d5041a1ef43e487e903ce0eac34484b309720bcc02984af02ea09e4147879088cf10840ef834d01350fee0108b0e859f2a9c012420d8a9a012c2c187e903c60964400820d101e06fc007420d83c62004281820c844f0d34019420d919e08640e3ca5b0312003a0aac04f02aa0716248859482ab05540e281c7147d04ce18e82590265055651e85830267078c0ca821881e728f410640e783fe033e1a283fa813b007440187310fe6120c099404b80a2012c3f0409994721af2025c0510bce039c04c8155013a14cc418862314fa013c34b83d10982132435184d911460b3c50f84fb0d660024025856f0ada2af40d682a0813b01442f380e70132027430586270cbe19844988a39019e03cc4e687e90f221e8c3fb87b301a20c6442a40f394720b5c03c8b40819f13542ce80fb13f5027607980510bce039c04c8155009e119c3be87e9013a27343c887a303020ab4350822706821ecc242830715160a0a04ec7e90fb6013c067869d0c862384350834104521e8c1fa89e70576206428189ff12be256c04e42278d420d040aa8adf044d12162818a390d12078c48c4467809e014423385e681e701442f380e7013215340798b1e82ab189420d848f078614c422841318d362e5204ec4fb14c202742648b7d169503ce26a8529105628b40e08b5514c2197c32b86a901e6046c027815516ba130c035c06b001d026607380510bce02643be87e10262188c02785810aae1a841a080d9139a15fc3d141318f920f8c3f48131084e189420d848f009e114409485030fb6238452b869d0d4206cc24241318fd21f241f185d50b521ecc09887db03ce238452b869d0d4206cc30b84858c3208ac24241318d5204c432d860b0cc6194435086871562226232dc6a9092604c42b485670bfb1a74019864311e116a615989810f461a841a0822705e628f434386890f22288c0c08299853216f22c0c6230836123c29b84508aff089c5768b1087a317ac34b43ad8a46274a1b6c93109b908a651e822785d60ba406885a88133039c04c821f8aae2c7a0dcc6230afe078c19181df146a2c0c17740998b02014407385e70efa1fa404c8b1e827f270434f821f044e06d204cc54d02621ecc15980988263124c09486a90262190c32d864b0c9a1a7c019834102960dfc4458598825318940278594813315cc1f185d50bde1f2453785630aca125c094880307a21bc43918245068a0db434f813f045206e404c8097096e25ac26841298f920eb429081288bdf18642e2c3090d0d170e21c85b88263124c35481310c4e129a098c02502a204c22d4c1e300491656312841b0a5611422c3c30b14f61a222c1c1f10d79160602887e08aff202435e45578a5a2972123c24714c5149621b86848a1b0c3c53644f38a3a185c3424485803a200c39887f3090604342bd446789aa119a220c209151d103652b851911c2279c52c868887f729bc4fc40e781ce1f9a1e8c5650fe6200c1dac5230e9a1a2219fc3ad0c2e16e2073c0e700a217543be87e1067e0ed43f480d90d410ed613688931296238c453817f086a03c4188c6b90e261b0434e86a10c8a21744c8834706210cfe3f085d509c60cfc3f48b1f069314b43518ae481b322141a083f50642291441e80d901a2213443288090a660824220433f9126252c47188a7040210d4078801d0d821cac19f85f70aca217219fc45d08190cee354815310f5039e07387e6860b0c6c34c40e780a20cec47585d50efa1e443f086e303020ab43058611009e0c143e488850f221df415687e103021cec07387a2860b14cc264869700a6294a073c7b3067e191407386a1068e1e2c03083050505039e322869b0692039c3c54349821a156c1b587db05e614b4454433f8d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x64c2e846098c121e8a32cc22d142519464dd84fa8c37095c367447d88fa22fa304c79105fa1fa22e1c5d70bb21dca2d4cadf05d116565b8831d04120bba2c7c9bd0c111636016849d893a0bc22c5c1e30c4e180a108c893136a1efa103c25f040e0844174424d849a03622c4c1e30c36181a04dc02d005e026a2c1c05f05011606129857f835207420c4c18905dd08ce33b866d0466097a2abc6890d0e08bc3068b1689e3140455784fa89db18d448144c3803e066c40a44af947a28fc145819b00e60092027c5d1009e173224ec57103dd026e210809a89371a8434e83410c86240224ac6a904aa1884326866e890b136c24989388907123c42c406180c212d2233c6470d8506de2ee81b688b715cc0094435893213b2024c26500911036351884f11ea2b9a1fdc6a70e2a223441443ef8c8a1e2a1f4c589156104ce2c481328093127402443cf84c22db21d3c2ad0d6d0e5e0188ac486e712fc521436f872e28621b6c21713050d261668aa883bf18840ef433780720762188c6771276125217ac1991525056e25188ae820f064c51d40f5879a284c303407d820e047c0ad404d809a03d403e42e7851205d440d42d78fba04ec3b442cf886a170a14bc2c716fd093e156873e845f08bc3f5424982a21662087c421021d08de26c84c0845319f425a421f8f660aa43c8417383d605ca10cc0fb01fa0a2a106c8e70d1d077644b85030985071626c8a4e837f00940ca8b448373078c17741a5825a26aa0c4c23705d504ce12a864d1561036656f835106fd01464c6867e8097002403e404380a20624021804b034a1f842a685e50baa03640998831135104ce2a688eb026626a43de86a10d3a21843d1822b0f220d2c13087e70f9219141d581bf0fe504ce4758503101207dc0e240d98a9a17940d785d501b214cc4188a2f0a86197c432869705e62b7421387e70f221ecc31486a10d3a0d14322824881b323ac0dc854d0f7a1f9c3e4880b0d5e1a8434e860b0c22036432186470c8a1e4409981dd041a1f6a0eec6a30ace15a434c803315ba094c24886728373140c29b880903ee06e20d2c0510fc21754028804b0bca010c0c481dd034a086441888ff0d462dea10cc7a30fce1ef447587c9075622dc40586af0c2208643ed821f0f2221845bd421f84c205ec09988a50cfd086630587a30d460d2434c879105e609844348a050ece0d041fa82cd02a620fa0d2c5d500a2012c2f280430312077440784fb09f223fc06b865f0cae19a434b832315ba0b9417183730826003c0d28032841b146c402810d068e15ec3d9847d041907764758503101214cc0fb87e1038b1ef43f387c910160eac45b8133097205d43c8805313b106e647587e10f7a1f9c3e4880b075622dc09984b902ea1e440298b708313062402181b9038a077414b420d84ba2d620eec623009e1a841a0857f08361144333868e838b2024278869d0c861cd20dcc189008606e414b41bf8cfe1d042de4189843e010a094c0b916a503ce17a82a906d102663cf82610f19010e2ea80510096179404c80430fd21f8447587bd0fce18342dd88b1012e238c453848101e20c44360817b04e21ab4251867e812f18642dd82010d0d010e02887e10086083404c85d50d3a1a8411580f30fd21e8c3ed89810eba27741f68087100a275423189ed10a2025c26940f380860264350869d0c86012c1a081c507e9029e3c189810f09010e3f480f3025208340c4809900a2012c2f281af0d3a1a8432183410456121410c80a70f221f6c3d9842b010e23844e7830705520d1c40186d504921c14231836f0085029e2f2825d037e130427082cd15be0de405384c8837f189420d8ac908a21814172866711e504a60c4804b0bca014408d8a3904320d8a079c18901320144025812901e61fa42f28529043204a42b984a9035e138c34e86a10c860d0411584c109ae07743c887670f6610ac15788970fee10e44ef81bf124219f44204219809e26f42c5893081e7046c079420d809617943de41dd84ba1aa456f837f0b1e05441b641bf860e06fa079ca3904520b3c01282e705ae03cc02741c5858209742f281290d520e041bd81510296054c012836d0032085424581c9035200ca0c4c5e90132014402585e50baa06243de87e10f921fa43c8842b0a1a1a74350822b03821b043a3864908c6116c1f441c1916219e41d341bf912e0d1c4ef802b01d62bf20d8c275096d06263f481890132014402585e5037e1ef43e487a307da1a74350834104560fd41a581b103ce1f6c23f8688837f09b42f287bb0f8e1e84350898106822dac0d887d9130e10320d8c12904ba0b1c354881906f504a624881288313012c08d80990d3a1a84321834107f608a20a7c315152104ce1d5849a8237189c099409980a21f843f4811b0132053c0254155863a0dc20a7c5d50bca1f9c254854d0362191439b87bc824b0654549411b80a21f8404c805111d6012c2f287e90f92221c06ac6af0f79026604c89310c4e198432f860b0a9a014402585e501aa28e423884f901ea26f426440d58a9a03543f480db829e1a1206ac1f10249026606a804f0a9a036c04c87e881b728e423884f908362a9426440998132035408d80db03ba053e3ed81458a321f2206dc145009e15340e281f1004a2e642a680db001d046e06a804b02362c7a06dcac103be) (ReplayFast.packedGroup 6 0x1ae40fe89f105be0d2c27380c282d70bf447282af04c21ce446385e905fa0a040b587e0866f26b4032416b85fa1a2407787390872098421583e50d721b2437686df0e020cdc0ec850f0a1a0bf4344873904c212b402c867f0186044c16e886b0e9a05aa252c2fd0d12145439c843904c212943ac41fb83f60b723acc1670cfd1d3e17e87390d12145435b843905fa09843a784a50cfd1d3e2d386150e9d0cf61bd89f306791d562f08a468ea3178412e82c103a51d3e46885f30e9d129627384a502c60f3a3a7c0bb05bd059e1018af902cd1d3601380c2809f014c1408175009d059e2d7816687130e244e1426781b200ca082c5a304cd032e0828101019610845c24423801a108a3a4c48d078a10123a3c14b0d9d108e301860708e6108a042c2e906b62b82041c08501061fd231ec06d170912161a28998885f1584366885d085d0cde0328001066d0cc647b833111ee066c14788f70336151c31e84bf0ba10e5628a86c4815f08fc057403b8a1e00ea05bc2cb016d0c3e1a3892281670054187849309b61214202839500d202f4059474588ee193a2fac2bf0be90b5603580b281d3153c2848689040a127c26780e90af219fc275810b00821b0416a8b008e831aa412e8493156d1cfe28a89268cbb052c354865d09221b3a075c0eb10f91cee337893b0c9d1cde46387e88e6b136c51347338aca29da306c3550eb10cb6399832d056e1da430687648e671e0415b876a8e5b1aa440c837d06f60544379c25b004910d635184348ac315841a386a08c83054c35485f88b630c1c4d6440f8b621bca028c17b00a20f921fec15305860e02014c49909d613a41fe80c10052103a0d2c25d0926179422486770c4618cc31d884d0c8209240a88479034a204c1bf47298a46028a292c5210a4a22ea2cdca6f0b361b04067885d0d3d1c8e1a388fa8e3b156c0868578807700ec4d343a7855a0e9c13f82830d7e19ec10286e28e370ab42ec899b0b7a2c4c4bb820514451636132805904fd014633c867d00a1031e04780c71709037626b84c5138a01aa038c0d30b19003e038800e819b033400740c7818e003a069c0d3001d01a6034800e806b00d4007400b8016037238bc75f0ec226b43b5471580ea14fc439470d802a1fba0f8c1f10e191c4e083864980da0a2a255c4971081084e33c8685095616e207fc44f06fa0dec07f82130049025630e809481d303a407885788c7f01dc45544ef8a3a1a120abc0270052192205bc077016d047e1c1837b023e055a139cad911ee18fc277420d911e14f410682728cb31dbc130876c811f023c007460582a61aa41c144ed8bbe13b2196c77f0c1a1dea0f2c44f06da079203fc32d11e90026080807f001206b2196c32d1569027e12a8b0c80e701cc4f4406d80da003a033c04d051500de04f80a1006e019a1b7c66d0cde122c1b786590c091c3656182e087471ac41d1880286b30d644c941e585d6079407c80248e0707ac17742498d5209222f1c3c70bc51bee5658af68ddf17342e5819b10751b5e03c853f09891b561a9803286e30b1c4af881906e1032e06584fe8d9f2b7c1a9837e8b2f16642cb849309bd117626d801508b91b0e0bd8001141a09ec076897a8ca31ac44238385096d17c62f884e88c3b1a7411586a08bf30b3441f459b8a4215fe3098684862709fc13d80ed040a0c4a22ec4930bca100a224c25d0bca241221ac53d14f91006246875084e714f426242578d4a24fa051c05d096900ee24c89ad0d0a12cc10280ed086e1b0435c801d0dbe1c843a284010076018c13980a304ae19fa01dc003007626ca200c499096610dc1d5839d0c3a028c031803b007219fc2f88434814712cc21b89b101461ab21fec003007210d419783f988ba103a16bc2d70f690dc61b88024876f066c01243778c66237214fc17505050a6e3ff87d70fbe14143e6425782b2169430e40a387ca098c30e85a70cfd022e14d808b04ae136414f806901450d261ab82a0853f0b3443c429b8bca0a6c029829e8537095c26c84db0f92125c1fc84b48117022c1668073029a245212bc08b0ca20a6c0a382568537022c00a82cd016601a42f282cd002a097424481d10692100c0b683db001d095e38d80328147028c5084251829a2492045c5e5011502961ed83fc8147062c1958b148117023405282cd002a028c224825100660f6c045837684a30b3400a825081470294166801500d201cc051829b10a6095c20083db00660946128857e853700341bb425790a60edc40c802504ae0a6a052c0a50bca0a7a14dc1d105360de2224c2cd002a24942018401029a111440c897d00490dde007830f8316069c0e7429f859a005414f825d03a10a7e1668015061e0a7c056430f859a0a340de828b052e00540a38377035200cc243830f07fe11dc224430f889a19da02ac2af04ca015413f4271912605ec314859f11c6229c1678271061e19fc36284a513bd11b623684790b35075e0eb85f88d7b189c3a7866e8d77066c2e646b78c261854362466b8ee20adc3ad44f181ae13c2334c0c302c60b7a104c20903dd199e1d584b688af20540cb8024812b146447088b5071e0a4c2bb857908ae025219ec37b07022b7c40c821701fa0cf204ac10b012a1bba331c7bd0cc3175c3f0465f858a00542c045e38bc62baa328c2cd128d08de11b86508cb7)) (q (ReplayFast.packedGroup 6 0x30207dc0fb02b90b7e06982ea859b276c0ac4173834e05ca162c45905bd0ab60ac85bc84a3007439841ad82da06b2107c359006502de03a80b683c3151447b853303c2108a0eec2ad0a2d02de166825080e700541658073016d073e18382830a4e014c2de839b03b906a600a82c5041e00cc0d481cf004a0f0c202844709810b56046870c841f005416282fd004a11a41dc81cf034e02f416a41cf839e083c0e842fd8786121c20240b38bca02ca17dcb3f091612443a3803285c3040c199828a825b04b423a42df8d9a263a16ec18b13b10b6e00784c4823f213434c88f704b6047a0b8c3c902e10b662f082ab857a157a14dc3b716890a1624884508503177c4e8425789b2132a0b8c6350ba504ae51e8188813703c44ef4071825601c404d842105c228e40f18b6f042e1b6a095c071001a035c016835b0939032e463868480e3035c038847106b615c2038c071025a04ac27b80cb05c101c601784f1025a13dc17084250042035c178807102e224cc06b8b0b099204ac0968257050a0a8212bc0d716161304264812b025a01ec05582a08197035c17585710836048c065802483f708540c782bf03f5093e30a86130d81080e0c982fa83fb170c4b9877a83f701a414541f18c3a23843bb41e582a61cd20efc199152617840cc8329102907662aa878c819307ac0f180d30192106401241a5805e02120d0c5e5148d063629081a0830f0c6c12b416b8d0e226434f416781a213ea0b1c53b0875044e19884c9079217ac14740e584ba0392087c741034a18e441440e5859a2072061c31b154607943484057819a0092027c4d715ea01d437d40478bc2215a021c077152e065457a403d87721302013c2c90c09004e0128acb1095001e26a8a268003004c0d780070a1a0002009c2fd004e1a24136845b12ca004c02b818c800f0bf401386890e72182c01e826105a206bc000851f01ca139428a82db079e0abc15487ad02c61d6c3d587af09ae001c0278b6a80031ce417e8689087200f410182610d72059c3768000804f010c17e82610d12009c28f80e500ae0b6c3be834104ba0dbc3ed40278e720bf43448439007a080c13086b90dda043c00981af02ce000633f8281004e00040b182d905be0d2c0614027807a1ce410182fd0d1210e436487010d8a1bdc35c86ed04c2061c45381d9008e030c013811303f5043e01e873905fa1a2421c82030d82010c13085730d52054c02b81670cfe1df42fc834105ba21ac0b184e71312277a027c04f13f5001e10188a70b5e076433f870109461284003404382d6004c0d7804305020bf43408689053612a400981af0e7210e401e820304c21d843e782af12420aac35c86c503be1bb437b88a7049d010e0b5801305fa1a2439c860b007a05d42718043021e16ac2e9839b03fa07c44e880190ea107c600981af0e720bf43448439007a080c13087c50ebe07c449482af05561adc35c86f70dda093e0c3875d0cd1043e27182fd02d61a2439c803d118e17a40878b170b6e07c40fec51910d21d8a0f8c2fd0ebe0abc15581de821f12a40b587390c160bf43448503118e043c2f480130086138c12e8439007a080c0ba82610582072c0d3803503be1d8c3b2892902f616bc36286b5094219fa0efc73905fa1a2421c803d0406098415789210d721b244ef8a250dda1c040bd81d90eba030a0b5c1fd03e215cc17e868105a21a2402b816b031b13940c6416b8d5209b4151816b0ef90636130803d05fa1a2439c843902ce19fc101857304fa12b414089de80af00f439c820305fa1a2421c8261049e015c156886b04fa1394512818d095a077a0fec573007a0bf413087390d1210e410181fd049e015c15684e5140a28920fec1fd0502010c3b04281807a1ce410182fd0d1210e4252839483fb00f439c820305fa1a2421c8261055e225449089df094a1b120f8c1f10ae6114c01e82fd0e721a2421c820300860a0425481fd0ec21d3c28a8a250d8a060425241fd807a1ce410182fd0d1210e413082af124207f44ef4281807a1ce410182fd0d1210e434082610e2e0abc44a89210f8607f64c889a483e3122c354803d02ea0bf439c86890c16140c49d866d04b6192c23c88c7049207c42e98025078a25020f8c48b0d5207c449d85d304b60f245658249004907c631b8863159609220efc4e713bd05ae12e860d07020cf40a58741006600642c040b9891624ec33a893d06da194a01ec26105fa0a0447287390d1210e4077816b0b5600f405c86b9144a1bb436f82af0cfe17cc16c82df022600e419b80c2831b1ce4130867f00ae17cc16e40b984c20bf4344873913e202e42c18519095218540fb816b11ca1a04156889f0efa17840c687630ed21c5c3ad81df092a07c4019418d86820b442ff864107e902e613082fd05021ce40fe82df007202e44f88113068218540b5868901de182c02988e50d020ab444f82af0efa019436c86e70186138c411818d0ebe1eac320829a86df1aa41fe418d8bc20b442e685cb031a0f045c280bd011e1d8c3b4875b15aa1aa41b7403d84c20bf4140868901de1ce447284ad007a1d340fe89f105be044c27380c30dd61b743ac474d807a12b407784390d721b7c3ac416b84c20bf4140868901de23940b584ad007a1d343acc2af00c91ace359856e8e9b0bf434487390872098436c86df0dce) (q (ReplayFast.packedGroup 6 0x2042085c079008903864d4813113ed01164268696807f049c27d84c0805f17d401f83d1005e23dc31883310a7a138426389bd16de03d4147402f807e0f4447b85470a7a18c40f0800f01c200bc1b985e9095a140c022854f07be0e64203849f09d1038656a89530c5e10745c840458f5e127c2ae872308bd00fe2fa83d10a7a0cc447b81f7095a140c13687db0fc2153c2bc849f13ea0b5c0858985007e13a42758409008a038435c810514610f4634b85f5081a159c2b4425780ee095a0b1c1630049044e319833107a2044c34b802100460a1c4ac456989c2131212bc3c304ad159e03c884c8abf105c0074119823229d21a2c7bf0f6a0d143ee429f853e174226fc6a10c8a08ac3998870842f1a3c3498217084a23f427341ef883e1092018c00d006229340f7438392da1f7a060c025087e0a2c26f80c0839711e4201881904b6189c13c8382839307240e585e50031156e574800e8ab3106c303455781a212c44aa83f08963108430043cb83c62dbc19e84b10795154e20f833c879b0f3401984a50849152620f84f50a6d1516300858b0836009229cc51b11de14b223ec69d08fa15da17ec5b90b82168c1008184829b218c0a6831905f914de2018535883e14ce24a84248a630344277452f893e286c30e8733146e119440f42538bc2094c337452d87e2139a295c60b142911de15f84ae885f1874217440388f2123401243e1880611dc1f044dd8032186c01244738d52122c239824909b9011e35480468473095411c8672812311e424686f30d5224ec33b833d012114a606b84a509cd149e24584950b31147e24988d68a3b1784354825d0296215c367423d890e1a3a0e6c6a9044e178412e875500321cec11e81cc898713b42618af085d31784477423f8bc21cec337823f04720ba228dc3c10b95140625a8500880b2104202451791462112280c4a700490696177818902dd00b6016816f034913fe32285590d390c16352830489fb1a4434784a71051049e212812709dd13ee4ce88e90f6e139a27cc4d91095119e24e856d09cd0dbe02582dc82cf059c233828190c623720b3c16706de18dc1404089811200ca074c49f01d2184c488420d89ae083227bc2630d8502562aa8094881f19ec2074057951a015a27ac01f0b11138e27185488017138c00544f189c615aa277c4ff0fa5139e27d87d287e30fc43e944e58a621f4a266c5350fa512d629c87d2896313d43e940d181a21f4a06bc0d70fa512b629987d2882f105c3e944a78a6e1f4a252c5690fa512562b387d2891b14bc3e944878a5a1f4a23cc52b0fa511d629487d2883f107c3e9441388261f4a210c4210fa5106e20d87d28053143c01444718d02155a106c6a30419004e26a801288af178422b41138662044a059c2bf016501fe353807e88d3008c2ca40ff86da03fa233c4d90e29043e353810e8803135420044598bca197a126c023049910ee31686ba884b13e43e9442389fa1f4a14bc5010fa501b6012806d167a0a5c0cf4405861e1874366403f893e00fc27543fd8916164c1248070841312341ff405780ae180a05dc4b3096a017435f4045808a102c20480ba82df05bc10443978fb6259c3e44347881610243fe434592ee187c4d081390e860d1c1a289d70055044e2648113079217241e842a990061cba0ffc3070552225c343851f0a3a18540ff8803061e0d141cb43f38c42180c46e8601087a2c1a1f7c2a90902175c3588629141a05ec4cb83ee879f2a1427741f9868628a41b386e9100607e44e443b7868615d44c040638d8a1afc36e806287671a5c1798b08874f1a5c17481e311ed0e8e13286b4872f154c1ca41578ab6055c34e439588ce1a721c2c61d05310dde2cd8309137d0b6e51e83c90ba20a1c264403d807a0b6a023c25d008d032624985df0cd9015e30081e903c603240198415072e015a19ec3510da90b5612e82c706f50ac630b88028353013442a4163906a0b6a0a3c15309ae058c40c8b3880e7136403981c4816f136405b814709b217940d44147828e0b5213bc5bb04ee1a1a153c25d0c0903b607687d080c712dc4418062854b21042928804846f15344b08a39046d0a6638e81b310e107c638e81f0848b167c4c540e98a1224442f880e8839f23842bb86850d12279c2198a58826f04dc335407192622b5433684a707e6009420a847a80b7054c15f8315069e1aa41be4055835e2b3c02d84390c161f840c082a50a0601543f480710f9216340e787db0d461a6417985270531073e0c0851b0e3612c41d340718d2e0bcc29382830b7a014c1cd84c880ab10e41528181060e186413d8527050619f413182650b7a03bc35f83a30d8a1f2436e86b500ca0e7c1c287bd00aa1f6c15382b1099a09144f1405b8a061f8402d8181054a149c371405b8fc20bcc18387e90dc625a4475405589aa01c43f0818107c612a4157842b1042073c02d80551006007436081590df21c1439085bd075e001409f83b280e301c446e41678bbe0f1c26a849306de10140cb801680e309b430588630c6e0ddc3f4836f067a1a1c3e98609147203440b380710d650dbe26a8acb13950cf63f4833792221f6a199c2bb0922122c306872c844f097411342fd86f219941be415d8c8a1f9a081c51d0afd038e21586c08183040c2ce40b58292023405a40bb817609aa01cc03901c6) (ReplayFast.packedGroup 6 0xbc35286230106190c0ec84fc8107020c311802f04ba1a9433981a1087a1b4a0fbc02f05820c6c1a787fa83b3020c0ec41ef906200ba0f1c02f0d4a18cc18884470a81076646d87da83a712640d8c8eb0cfd04e60a58357070104c601786a509fa18ec4268501110103ce19e837e81c30f2c20f84f481af07bc27380d7006502ae120877c8107258c01740398c1616dc45e8698805f00e401780ab01061f6c2f487c90a0a154424c871d08bd020e3d98039010602ac3d440838c46060c04184a7040d020e1ac8add05d60bbc1ad81e30066009420f84b50a6100e6055803901c2020a01cc2d1010604c409c87e70a0a154434e861d0f6619142b087f312da1ba401c40838fce06c40e980ab0fb61ecc2d285a70cf604c458f80f3043e1e441498a2109561c8c30e8083136e234c1818a8283a704c4055802f03a61ecc58f87db0c3a1a7418783970f2219144f0838f0082234c3f9826300be19420e9c0f3036302ac5bd40f3826203cc31988650a0612d425380250336230c4dc417f918a017c2da417d8b3e18440bf403980720cba079c7b30fc202ac0be802f11d61f243ed87e70d3a1914187861d14420e5c24b80f282ff05fc2dd40f38cfe090c02080f311a61abc09d82c50af505f62aa813981561f6a07bcae7109e1402079c5550c22101436040ab8f6603dc2a1840d0bd202ac2b083f50f461e4456b869f044203ca098c02f0f9104be13286bf036216f2094c60b109a16e406f86be80c3060424c859f130a098c13286290b7a018435f40f78d4603dc319823d0a860dca080c8bb0a06115434c40f78a8603dc017840d0f921e4424c88eb12de1e8a030c4990a22018207ec60b109a16ec2dc80df08c103de2a186a3090e26a42a6821680bb017412840ab8d46121c53e40a78f96167c3e340a38aba10ba044c67f0362206a03dc4a50065011628880a2807f0e7420583d5072500be3d9803f011200bc07b803f095a03f44c087a2807f00fc31988dd014e01ec017821f007e040431980450a9e09cc3de830f143602ac24f84650902187456e868d0da20f2408983b2808b153c3f387bd061e286c3228507008a120430e88050da207dc18188f70d2e2b741e48b090227098c1d1410181ee1f6a053c07b007e18cc017821f095a1a5c1798add07921324029829e80f700bc3c8407582f616f2022c1390a1621d201fc02f01ee011401f83e30202029c4fb8a1b00ea08ac03d879704c20d2c503849f08ca19fc3688725071501ee115869b1302281c24f846500f614ba080c045095a03dc01789a901fb15340ec817d170e139c1a1812881571a841a083a6808b011407b803f07c627dc50d87db05a208ac34d849f123a046442086d10e4a28dc03dc003071a10a2022c0f7007e02ac46580fd095a00bc0228add064a0f0c27c84c9114601ec2334045895a011406882ea81fb12b43118697040e2b72058c3f10ada1272055c4ad005e153427380d1008a0c8c56e83c3046d02a64de8126811303dc070407582261eba01fc08906e600fc256808901ee00bc53e86230d2e0bcc080833511da082c10a81210992130402984e1015202ac403865703a627345568783043e0a0a01fc0f7011212b401f84e100ea13244de8ad3084901d601780f7043e12b401f84bd00ea21344d484ad03b22e1c13083b28113022425688f70646140c098408981ee00bc07e86230d2e2b74192820709e2081c4fb8a1b0682190c48080fb0162131426484e1137a11142c781e905ca0f745c2847b011102c6480806b016103ee20c86008163138407d88a3150e02c4260812f137a11142c781e907ba2c72103c41b09de060e2ab80d715a903f601780f701fa286c4fb869b0306131426484e10736024c103869705e61f84475879102ba1ef420486610b7a09d44c542078736182c3f088eb0f7a19842dc4183805e03f44fb8a1b0d36014c0c1809300ea0114179815d0811060e02980f7005e087c07e89f70682286c34d822b0c8628bc168868109c2228c260839b05d60bc41798add064a1a2c21383bd088a01ec24e8035045a19c42ea87e111d61e440ae85bd0b72060c1a2827d0bda19f421440fd81ee03f4426804515ba0834264839b137a0b5c11d8445084a0b8c17280d707e215b41ae8207163605d43318b2e840f081c2f38670841b03dc07e804505e600bc029820d01260fbc4de82d7084a035c2a6856d0066114c204c21f0c3a1e4413e867d04ca1ccc20443ef843e1f6c58f87e10f661a7430e815d0e461ef43c887f316121f9c13283ee8813234c267420d89c2228c16b84c081fb034416b84c9098201d427040f7841a03f407b863314290dce2ae89a881fb1a8c29e84d501f903de1b9839b137a03dc2a184350aba1a843cc8b6b157e175c295894887a319644c540a78aba029a07bc5430a7a00bc2778695142a03dc31d833486e714f4264853d0d2a239c50a4101820203dc26489bd09dd0cc61ad812e824326f430340fd892604842ce80fd0d290c8608080f705ae13220f0c4e705ae2bea089c3430f3d00be206802f06422dea085cb87135100fe01f84c4805f00bc4b48113005f12b4281802f0216078409880e08227042c08986970c160a3c1458175057a23ac56785bb0fc10b5e277899d09cd078629e84d50989042e206810b095a03840858503095a04c624f89f70aba)))) (q (q (ReplayFast.packedGroup 6 0x13ba003c0070fc102d604c805115be0baa02cc55101c9001e0178007002a12a43f480590f21027602881350133139431282068113153414b4065883e0a5a02cc7db163e2384279842b0c3a1b14360871f00aa19e433e84a102b605ec27b827b00b2175c04e83af03661a0c2df40598cfa238421584f30d82056c0bd827b093e19e4364874b0c3a0164079889302ae1a0c23f40558e660fda003c00701561e443d983070ae600542548001114e10ac3fb88970f461f9c30586170a0601544ef852901be2b542a240558f221ecc18388a701c500d659f82fb092207a42d44007806a001c12e86a9015600543c8800100aa1e8c23a852900a22b5427384ef07d2125420d826680ab02ac01a80070bd2026401c87bc806b001c12e80ab002a12a43c887e700aa157430e803480ab231c2b982710856032c34385d50cc6026c482842d0c8617da01ac8eb093e231c00083e50cfe10ac065873f04ca144c0804007815603f43c88015000e1ecc3be8055112d001e567835f08560004254877d0f460604410813f011211d4294800715aa1ef42d0892d01e6200c362860b0e0a1b740898a8d0962092c0ee803512ba0192044c0b50111001e35484750a5228b40038495026600ca07ec0ab0ae6005425480fd0f21040636083470dc2075a07ec8c711d62b3c37182710efd039e073866c81ef180c35e866f045a097a079c5d70d0e1a14078842b01361b0436285550902044c07985bb059a09fa079c8b3108608ac0bd815b0e661bfa073c43d0c01039648885090c1611f2071c49f0aba286c42087330c3a2242061c2df006502ee24f855d14aa117a03ac49f00ea04644fb40898d0a1454289842b0d8a1c7c36487090dfa1fdc04440b58c321cfc30b86c90e121b1438f86fd0113060409f824b036a068c00284f70b4625741d785bc8107054403040758072217450d405f8d520b0c0a984d7013e149c05a803280bb03c42dd82cf0402277a01cc49f13ee286c39983d70456224200ac7c9002a017c02e80390f2101763e4801500ba017e3c7802f0fb219543f2405d8156017400a805f0fb601d428c84970b5901d628c826f0451017e10f835f00ea1e3202ec7c9005e0054041805f0fca2c5c3ec83a10f42225c28687b10d12032c34282f3061a17a43058a2508662a7402e405f802a017c04180ab0fb6267c3d9405f802a020c1f1802f06be02ac215850d01121f6c0f38a5709e61c740d986e50552017c385857c811300bc286842b0cfa098c13286bf03ce12ca041c02f0f2a1e344648075805e02543ca4015802a1f2202ec18310a9016625084a3003a1b0439086ad075e01d2028c0d11262060a00ac7e10f22005401cc66301561ef424b83ab0a1a2034333852100b202240ac80e2802b1e4401c8051002a02aa028c21f017e0cec22e80e5025a190200ac42b0106136c249877d0bca005429284ab07c2039c22487b280731e4405580510ece0abc24b817f107210ac01c405180a20abc3b340518856143402880bb0cf219ec0c685ad00ba1d9a05dc42b0a1a0cfc3608989025e19fa055c02f0fd10266354874104ba112430589310c862b540a1816a810717640c0805108561434410858d0d821afc156407f8e660a9202ec05d0d81018618c80f280bb017c5068989096e103c33f80398e52098c13286be805f026401783fb013210340178831005e02644b18038807f09e41bf403982620264041802f00ba054c01c877b0efe1db43ba859f058601fc0f281fd102e0f4413280fd060900e63f080990a86176404c802f00ba054c353808300721f2c3c987a5017e0604161807f03ca1efc1d581010c1607ca01cc05d010600e405f8790807302642cf85d9005e054c353803f030201842de85bb0f360b0c130807f007100fe2cf85d9005e054c3c4878305861264405807f130a079413487870756176c259803f0a22283a02ec099010601743bd877f0eea167c24c867f0a86196202ec083015602642a1805d0fc61f2c3c987a50ed2060413088c480bb01743af875701ee1d9202ec0990a8601743c787c703a61e8202ec083015602642b9805d01320f8c2cf85d9005e1a9c0be80c30f121e0c24c8985020a09a409483910175030e2ec817d0b3e060403085bd0b761e6c30782611142234438c86c480bb176404180ab02fa030c3c487870932202c1d5801107d6017425b40c38bb205f42cf802f06be0604030811f0b7a1ee445083a90185047e2ec817d0b3e00bc1af868100c206042de87b90b7606dc4ae83a9073e0874125831302261c1a07bc5d900c1026601780990576047c01786a501ee218441382e1089e138a08fc02f06561a9459c895f023d026604c802f0d4a18cc0c38083156602643ed802f0d4a18cc0c3808308b61e8a0c3c917005d030e36480110e1206ea04cc02f0d4a030c098818703421f643ee809904890686041802f06be153c4e687a5093e137c50d4187805e20c409881870106247c041802f06be27340d0879a81870d3c0614083805e020c1fd802f010618cc2f08a2b0d4a09740f1848312e106862ae8505021f0e144fb4083805e0b040f781f7010623ac0d0810f0cc604c43e487e10f461ef40ec802f06560b9a0ecc7c90f22074e13081d2834307bc01782c104ba1a94098849f0fc21f6c3e48505101a1ef42f2848310521fec1a0882e8107) (ReplayFast.packedGroup 6 0x1e8c02a87c90a4a025424b87db10820fb41d6899100fe27dc350869f0436191c2a687e70d520ccc0e585930b3208c4124814b00e200ca02ac00105760d7c4af805501022b3c33183710046004c02b408180020aec035ca8101c5015600082bb12be01542ea8acf0cc609741b8848f0046109c00987db163e22cc470864307da001c30e8671100a18940ae405580020aec54087e700ea000415d8a810fce001c1f6895f0fb62c7c45989dd09e6210c30e86c1100a0d0402a846302b6134c498815f010201ac150837112f101d600084750a6a183415d895f12621cb4035c00109ca106c09380f50519018602789ad01da269a02fc00106661aa415d81390c16231c56a867280b300040ca818b1596058a02bc0b50fb5013e1368000808f0c5c497403988f218ac20d8549079900d61a58a0080530fe401440158a5214d401940078aca0d2c35040018f22000400382af017e087c3b386a904ba190411381530c1a02e424585e1002a135c236859d06da2cfa000c791000e0abc3b38001000e02fc10f80350f921f6c32a80aa806b01ac0614001800e02fc157821f002a000405b87668003198c05580010fc2231c4758276800317a400087a30f7a00e404e401990c624d401240098a9e03a2003c009006a001c05587910f660c1c3de88970d0e14540718075049d001e01a80090032001c3c880ab02ce011c05887aa808f16c43e4403f886e0c2451240358f22017c004801900c202ac01a804f0156001c39f808306a614740a586a90c42016401f8057113900d600480ab009e002403080ab00be00640038047000e1cfc01a80838f7a1f9c03a8431017900d63108ad500b200d42c586010a9a2b2c20a8472808f1aa4023815704ba2b7c042853f02a203640414085808e218c01281970399020e12e85e1008e1aa40198457091624f412440578922197402b8134806b2b543548033067a09540418863006901860558019000e00240b3804f81621f22024c43913bd00263c8804f0012012405587e70f661f2418385250d0e185425580cf17010126004805f0032001c3108549069a00cc05587b3112e140c294401b86b200cc2528149011a0cc2004c05f05a2013c00c8573000e16ac1af808500c202ac3f3877d0f92125c29284ab0a1a10c439988030d82007415286f10dce21743908141018a1a7c111808700361ef42ee8833027e1d9c0bb800901020b4c02486ac810f0f8c043876710721c9c1d885a50bf500261a786a902a60b0c084809f015a00241be40878d520cec0a981e5092a1294201824d006502163108549067a021c56a852908f203842014061808e17840308adf091a218c048405f810a02aa027c05f0032001c06b80ab0f2204cc0b380e508ea14a42548573009e1ef43f387670efa1ecc21888970fee10e44ef80ef01d5013e0b3809309ae0374262815f00a6013c0c881ab07a6114c14e891305e609f433e82650e661ef43f387b3090a1fcc46982d30d61039623a85290266039443180d10642139c24a8189006503962f084750a5214e4174851b0a9a12541f8869d00660784321825281af017c06181010f0a1e0c0f689370d0e1c8c1a1836b0872161c063c1f906d1030e0a180aa80bf02ac00c80070186017c042c1430f21017e0b3801b0d52031c23a852900660954041805f069e1aa4431808509220f2411c81110991021656f802503b60212063c47509161254124842510c6104c23940c38032030c003406184ba011c3548adf047e218c0a8852700c1030e12e85e1008e11d40b382c10186054c0a884dc81871aa4293860d070102f6127812f0d8102d628485510d3a187438e81b311220e540e740198fb600643e48b25015502c6287889b0075021e02881230c0618042a284b103d2107c18c80c280df1e6c04a80e480b3188434e80590d4100660378019139a001c08587db010e1ecc055879103fe1f9a043c11307e6190c326869d0d3e15342a8834101ae02640288a3280df02ac00c89cd01621f6c003835f0f4601bc598879112522c7c3de87e70efa18740438431072a1774360880300aa043408b815b0e0a15ec269817707ce06ea037c62100de02d404c80e1099a0092058c007003227343d187db0bbe0d7c05e85510a12043a037c5510c4220bc34e805989360d04321858b00ae06744ac831905d500663c880ab00b2006400380010216044c2f0806f16621ecc3ed8341112e1fdc28185090c1614e4477851b016101be2f0862102d2173407388ef0a360f240cb8ad5004a01bc06340598032001c05587b30fee182c46e40198f2202ac12e835f000e17840008143069e055c0358019078e178c2e78197046e016205ec85b09da218c0688134803301ac0ab834f058209742f0801909c207442c0875102da05bc05e83c907822b7c22b80cd05d902f62f0875310c6172a035c34f058217840a688ef0a3602f40358b850b9603341e4845682af1784310816911de146c1e48457019a04d202cc6a10c3a1f6c14c80590a06145c233414380021e8a069c0d3170904ce23a81318a52014429a820e825f144c342403f8d522b2c12d8317007d00be0178382825b00bc39b4129805e0cb208fc02f045d046601781e6822700bc3554101805e1e5207ec02f0f9903ce017854a81cb00bc3d340df8c320ac201ac6a9006902d602880b50aa6)) (q (ReplayFast.packedGroup 6 0xd64011802e8093000403b85f505ba28f404c84e509920b5c1de83f0808f07ac3818a3d0c4a1562018c001001a01cc22c87c900460124017c00700a20bac1a0835b0d4200cc2a680648047000400382f3147a1a242388625003f140c103400d80020034003833901fa0b2418a828b00a6007c02d802e801b0004003833906be024c00f805b0019007e00f8007010a000410182c9062a0a2c257802300d20efc20b8399060200c41ef401f81560004003804b05920ce418a835f069e016c567801f008e24340cf8288803f013c00382d1118e032c4758687162e0b3c078801e809700040038339062a0b2415387c9012602ac01d885500a201264638a570fb500f60008a7f0d0d008631e8000801b00ec05a87c4800f003401080070efa0acc3d94021815600340038021000200f4024800d000e0a8c04980b300aa198c02787a30fc21ef43e487b307ea0bdc46c83ed0382125c25583b50e4620140828063044a280a01ec0010092003400380430041004e000804309aa00f436b81a70316004c12c81c8809300345bd40278fb6271c2fa40218f660ad43b3400d8156009c0258007001a01b402f400d8002019c025800d0102001c0138021054602c40358086801b001c0258067002e009c01082a3001a01b4024400d80020ccc26a800d159614ec193872d168a2924306818f097e0294007400d80021aa45168071001a253c2008819169a2922033c0010042009c049814700bf00ec3e440278002012c010800705460ccc04e807f0102009c033805f10c60a6c59f84790c8629e4118405f80020ccc35485e700be01ba013c0070546009c0588087016212a415180270ae601d409488eb01960174343407f800e012c1518021004e02e4041806700fe021e3bd82b70ec9019e0008027013a1aa412a825b00f6100c0128597010e0dd4019841300ce108a03fc04f159e020c35480070546017c09c86850d0e140c07882f30f920dec109852106aa183403d83fd11d601fc3be80970cfe041415b826900c5020e000847509aa01c426084c507862d32013c00106661aa40a9809f00f6166423c84031032096c013407b892a01ea025c021009600040ef825d00be1aa434382f305aa0d044fb404b8042000400382a303be097402f83330d52020c02586850d0e140c179823101120b52025c6a908921d04321804b14e203fa025c0010e821aa40258443120e0b54299860c80df1a1c179806e809702740254089892a1832041c00103be097402f857309520dc421386850d0e026c17f87a280df19d4539837a809706fc0004021815a012c1af80070042020c04480bb00da01ba044c02101060d7c04987db00df15540a281f08043012c00380210ece01b615b877c80431f6c025806d000e0a8c054806f0042008c312841b12a6156456a879d011a0d22037c00110320224210828903f610fa036c0010bea18fc179881908821a1c30585590259012e3ed800103be097400382a300de022c054804b0042008c312841b06de2b1a025c00110320224210841f0c1a0a2c1bc81250432012c03640a9918e295c3e44089800220641af8089024e0a2a044c04f0a0603cc07c8089039d022e000837109ca022c270836301521312045c00106e2139412e83c30992030414381c9034e022c00740c180020dc427283c30992156c045c417024d01be02781af06be001c04982b90e1e1c4437a808b00de1d744ee813d079e200c1f687e08117000404585f50c7e0dc417983270316139434383630c16231c4de8ac6817f177c48540bb8ef20adc3b140b78912192c338409580022b2c12b8024810f1aa40a584a50b2d01fe00087a50ede1e842ec8a8080ab2c14000404980761d7a004c0090ed1007e04b87d0800f02ac003801f06e5001e024801f0f461ecc1fa87c905ee14941b5807f000e031a024c001010e015425482d9003e15cc3d187b307ea1df40e38a6700fe091c0244087803e1e8c3d987db05ee0edc41b401f803e02aa01ac0950105007e3d18055010e02b405b8001015a1aa415d8333017200d40008021003e054419480c0806b000405680b906660aec3548863053600d422582310a9a1a74321866d0b8e0a3402989a70f9100d6000829b10c600d405680b9066602fc28180bb0d0902fe24f823108a2153420384e90a1e1f2205cc00106660aec0ef85df010a005c05c802106521c4c39683bb0c1a0f6c1ff40b98002077c04280170bbe0ccc35488630536032428f83c504aa0ffc0b48744816f0154058c0010d520aec199895f10c60a6c1e4853b0cb61324228800f08221744306828706fa0be41bd409181220202056c35f00ad024600082bb12be0a02043c00100aa02443548333012a0274431829b010e11e4118854d092a12942fe409d80021aa415d802102a2123439685270c19021e00081df010a005c04385df06661aa4431829b0a3e032423c83c504aa0824228846f0c9d025600083330576257c23a886305360f2432d84510abe1322048c05506be020c3e480950fb5021e00082bb0bbe041c21d816909da00941dd88190c91021600082bb0bbe130a041c0010576257c431829b0792139446e836281031ef42ee877c80ab02ac3f080550f461ecc1fa82f706d61a1c03f80df14520da203fc3430b0d015602a80aa80e3000426a803c80ab1f8400082bb06be) (q (ReplayFast.packedGroup 6 0x3c0d2802d0016007c3f0854d0ade1ecc391861d08a617bc402400380022b3c3318015000e026c2ea801b0096004c0898003011a01b4039800f126200941dc80fb0832123c22886770976070c1f0400380021754003808907861894247866d15aa000c007808f01a5000e003808905e6106443b8450800302ac0008011007a000c151800d00aa04da000c011000600a41518003001a001c09b80430002021c17983c910bd00a600382a3001a019c03f8079069e21541808029141208d40b7402b805e00ac3e5402f814602f412785c48057143c4d68abb007e268a00fc4e5082e1092008c01f002200d4254802780921eca00fc5e901c6000c3108007069a00bc1798089003e1a22008c7c9000e000c0228041006a003401381670f661d9c3be87e70f7a12143918011005619142b1869c805700ac36386cd0dfa1b7c0b0804f0b0e00dc12783670d0d013e1b083650d1202840778036804f1ecc01387e70fb62c7c27f848502060c3c09d88e114d62012022c0430bc201dc0b8886300e6022a020c7c9000617a401a800701c6014400e809902260fcc052835b15a900d601a84a9007b001c033800d0352030201ac00306be1f2401a80b100ad00c606384c88053001c02c8067001a02d403a834f10aa06b450482a0804f00343b340238932011200ec03100d601440dc80308007000c0554015800e009c0144005831201ec273400380060074463803d00461a1434385130a2a0c2436080a30fcd000e00a80030082007446380da8007001c00e88eb118e0b44254803d0d0a1a1c28180f100460c243f085b90b760b3c02e839b0d8a1b242b980930e3e00141f18179075e000c042838880471ec447588c7000e0b443428687012e0b3c078809c803b17a40278023003a1f22011c00700a2008c098840300d606e2011c023009f001c00a80c90132014404482ef05d6110414a8070807b001c00a802980ce0c0422080b4803b1264287800705a2013c34484b306160c244d38685086e007435c872b0dda04541c38028802b005401e87c900b6018200ac5e901c600f400380150045018647588c7000e0b4434380cb0a461484030404f8a1e013c3424061813a025c3f0405986a207a4061404f8932143c00382d10d1212cc102843700c10016342868701e212a40068097009e16ec06786c5013e138438f800507c60eba01ec059014e006c475803d0fc1016603e80070136029c00d833715961a1c179806d00e603144988025077a10641424027800e009c04180b900ce00341a788551412282c0de837b06f224242c88058819f1a142818a890981029e05388c7019317a407140139596004a053c8c700fb001c0068015013602640288089014e00941758073099a01f2063c4e5099a022c0318024809f013c17e400185ea0002062c55b0001030e3e080008183292400040bb94d2000205cc14f000102d65a18000816710ec000400f801e0002056c2ab000100de027803681531bbc00040a786e20002052c46b0001027e0278184813b013c3e8409b8236000204ac1550001024e1b18000811b2a4c000408b96e20002044ca3d0001021e51f8000810b013c365408392be000203fc825000101e6436800080ef21bc000407585760002039c079000101c6144800080df0a3c000406d85160002035c31d000101a618f800080cf0c540004065850e0002031c19b0001017e0c9800080870664000403983160002013c2c70001006e15e8000801b02ac006801b0002001c04984770c6a017c2fa82f310ee0b6a006c01b00860004013800d000e11dc01c87b300b71f24024c049092e1cca024c7c90fce125c420837680870004003801b08ee18d402180490f9223243ed4049800211dc2fa84e505b5010e00687b28063100c098401b803602aa013c00108ea27aa00dc0270086006c01880630002001c03b84d70c7e17d4220821505e628f456584cb137a1134303890e8063000415f801b004e07f4021800d00ca15cc003805b0a0604c4463868701e200c429080490002013c179800705a2084c108817504020a443e88053023a1efc25587330b35010602d80670081016e02d800680cf001c2818131118e1f8447586af0f91009e0138043000e018c000863f0bea085418f8094804f001c01383e30086006c020c0070082016e34480cb05e601441ac802e80832b3c2b980070a0604c4463868701e200c429087e1009e2b3c46388eb000e0b442dd82130b72025c0d883a50d8a0594392826b008212ac1ec84d08087024c021805f0036016c00080770c7e17d422082f30d121a1c281860b118e048426440438002006c02d81fd00ce0afc0214067803601960008077000e0afc2fa873d05e6011c487405b80b6018c00080070bea0bcc51e887704ad016e00d8acf00020afc00380270087008c02d4027800201dc26c81c5098e133427283b9004a2dc40c783f108d1006e055801b004e00040218062804f006c049805f004e0002031c09300bd006e00d80aa80931ec43f187bb0e460c2424b83d70b3500c63e380a700b90056000811b00a2100c2778015083604aa00dc001000e00c402180b30036231c47587e101aa1f2200dc0010236014429b801a808f000402880468063000401882cb000e012433180230002016e0658b171502047a025c001031605ca011c00700a2) (ReplayFast.packedGroup 4 0x156003c00480030b56000400880810f921ecc002850f000e1a24185802a800f00042ea80070166188427680bf069a173412f8089004a017c05b80cd00660d6c1754005801e000400880090102000c0028013000e00043e4808100061a2434282f30c1602fc00580010baa00340038053009a12e40d2839b0b9d004e00380010baa02cc3108051008e007427680bf069a044c052802504be03dc010893b015d001600380010f92020400185030a321f6c00e8005002601bc05d81a501a20fc443180be8027124c006801700021754003808900d6004c31a874900be02fc11985850a5900160068007009a0014032801280230044001401380021754003806b00d20062008c0010baa02b2007c0090079002e05d806f07e2018c0fa40098016003c00180010baa0034003804501021ecc1e381670fb6004401885090a9e2304004401180e6218c054400f800600042ea80ad03aa0202005c0030002001c03f8090800702ac00580030f92003c0138001000e17a400e850f0076268c4d68abb004610dc2d982051449003e055800100061f2408c80cb0d121a142f482050a4a22ec1da85b31449002e055803d000700043318007159e006c04a8003118e0054009868705e601b40398025084e032c078808d0072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434502 : (runProg 6 (evenMask 217) (s2434502,get4 s2434502 0) p2434502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  intro h44 h51 h56 h58 h59 h61 h64 h91 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have u120 := (R (R (R Z4154 u51 51) u56 56) u115 115)
  have u60 := (R (R (R Z4155 u51 51) u115 115) u124 124)
  have u63 := (R (R (R Z4157 u51 51) u115 115) u127 127)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2434502 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u6 Z1074 6),Z1849,(R (R Z2747 u113 113) u125 125)⟩,⟨Z474,(R (R Z1294 u58 58) u154 154),Z2022,Z3158⟩,⟨(R u70 Z676 70),Z1491,(R (R Z2328 u105 105) u125 125),Z3524⟩,⟨Z860,Z1638,Z2464,Z4046⟩⟩,⟨⟨(R u70 Z278 70),(R u7 Z1120 7),Z1895,(R u120 Z2780 120)⟩,⟨(R (R Z553 u44 44) u140 140),(R u91 (R Z1369 u89 89) 91),(R u57 (R u43 Z2078 43) 57),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z721 71),Z1514,Z2346,Z3641⟩,⟨Z898,Z1698,(R u57 Z2496 57),Z4083⟩⟩,⟨⟨(R u1 Z382 1),Z1158,(R u70 Z1940 70),Z2804⟩,⟨(R Z601 u5 5),(R u91 Z1406 91),(R (R Z2164 u105 105) u122 122),Z3372⟩,⟨(R Z763 u8 8),Z1534,Z2369,Z3813⟩,⟨Z984,Z1727,(R (R Z2567 u58 58) u178 178),Z4111⟩⟩,⟨⟨Z440,(R u57 Z1223 57),(R u7 Z1976 7),(R u120 Z2897 120)⟩,⟨(R u6 Z635 6),(R (R Z1454 u61 61) u157 157),(R (R Z2274 u107 107) u124 124),Z3422⟩,⟨(R u1 Z795 1),Z1589,(R u63 Z2398 63),Z4023⟩,⟨Z1037,(R (R (R Z1798 u67 67) u107 107) u115 115),(R u120 Z2686 120),(R (R Z4147 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1089 70),Z1860,(R (R Z2752 u113 113) u125 125)⟩,⟨Z501,(R (R Z1317 u89 89) u122 122),(R u120 Z2043 120),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z686,Z1496,Z2332,Z3550⟩,⟨Z872,(R u1 Z1649 1),Z2471,Z4052⟩⟩,⟨⟨(R u7 Z296 7),(R u7 Z1129 7),(R u6 Z1909 6),Z2784⟩,⟨Z568,(R u60 Z1388 60),Z2117,(R u120 Z3310 120)⟩,⟨(R u71 Z729 71),Z1519,Z2356,Z3663⟩,⟨(R u91 Z929 91),Z1705,(R Z2511 u51 51),Z4090⟩⟩,⟨⟨(R Z391 u137 137),(R (R Z1186 u8 8) u56 56),(R u70 Z1947 70),(R (R Z2829 u51 51) u56 56)⟩,⟨Z609,Z1413,(R (R Z2168 u105 105) u122 122),Z3378⟩,⟨Z772,(R u63 Z1549 63),Z2377,Z3823⟩,⟨Z998,Z1736,Z2586,(R (R Z4117 u51 51) u115 115)⟩⟩,⟨⟨Z450,(R u57 Z1235 57),(R u71 Z1991 71),(R u120 Z2903 120)⟩,⟨(R u6 Z647 6),(R (R Z1476 u89 89) u125 125),(R (R Z2297 u61 61) u173 173),Z3443⟩,⟨(R u1 Z804 1),(R (R Z1609 u64 64) u160 160),Z2412,Z4027⟩,⟨Z1045,(R (R Z1820 u44 44) u164 164),Z2700,(R (R Z4156 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨Z161,(R u70 Z1097 70),Z1879,Z2760⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1321 u122 122),(R u120 Z2051 120),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z697 7),Z1502,Z2336,Z3586⟩,⟨Z878,(R u1 Z1659 1),Z2480,(R (R Z4057 u51 51) u115 115)⟩⟩,⟨⟨(R u71 Z313 71),(R u71 Z1144 71),(R u6 Z1920 6),Z2788⟩,⟨Z576,Z1392,Z2135,Z3319⟩,⟨Z739,Z1525,Z2360,Z3696⟩,⟨Z963,(R Z1716 u2 2),Z2551,Z4095⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1194,Z1952,(R u120 Z2886 120)⟩,⟨Z616,Z1428,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3385⟩,⟨Z781,Z1562,(R u63 Z2385 63),Z3866⟩,⟨Z1002,(R Z1744 u66 66),(R (R Z2592 u113 113) u122 122),Z4133⟩⟩,⟨⟨Z457,Z1274,(R u71 Z1999 71),(R u120 Z2908 120)⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),Z2304,Z3470⟩,⟨(R u65 Z830 65),Z1617,(R (R Z2434 u107 107) u127 127),Z4035⟩,⟨(R Z1054 u69 69),Z1828,Z2706,(R Z1054 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1105,Z1884,Z2771⟩,⟨Z538,(R u123 (R u91 Z1358 91) 123),(R u57 Z2070 57),(R Z3210 u122 122)⟩,⟨(R u7 Z706 7),Z1510,Z2341,Z3613⟩,⟨Z886,(R (R Z1687 u105 105) u113 113),Z2485,Z4078⟩⟩,⟨⟨(R u1 Z373 1),(R u71 Z1152 71),(R u6 Z1925 6),(R u120 Z2793 120)⟩,⟨Z580,(R Z1396 u27 27),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3325⟩,⟨Z755,Z1530,Z2365,Z3749⟩,⟨(R Z976 u148 148),Z1721,(R (R Z2562 u58 58) u178 178),Z4102⟩⟩,⟨⟨Z431,(R u120 Z1202 120),(R u7 Z1967 7),(R u120 Z2891 120)⟩,⟨Z625,(R (R Z1450 u61 61) u157 157),Z2264,Z3412⟩,⟨(R Z789 u72 72),(R u91 Z1571 91),(R u63 Z2390 63),Z4018⟩,⟨(R Z1027 u5 5),(R (R Z1769 u3 3) u51 51),(R u60 Z2662 60),Z4140⟩⟩,⟨⟨Z466,Z1286,(R u71 Z2004 71),(R u57 Z2926 57)⟩,⟨(R u70 Z668 70),Z1486,(R (R Z2323 u105 105) u125 125),Z3500⟩,⟨Z849,Z1634,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4040⟩,⟨(R u6 Z1060 6),Z1841,(R (R Z2725 u61 61) u181 181),(R u6 Z1060 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u6 Z1076 6),Z1850,(R (R Z2748 u113 113) u125 125)⟩,⟨(R u43 Z478 43),(R (R Z1295 u58 58) u154 154),(R (R Z2034 u8 8) u56 56),Z3178⟩,⟨(R u70 Z677 70),Z1492,Z2329,Z3545⟩,⟨Z863,Z1639,Z2466,Z4049⟩⟩,⟨⟨(R u70 Z279 70),(R u7 Z1124 7),(R Z1900 u69 69),(R u120 Z2781 120)⟩,⟨Z554,Z1375,(R u57 (R u43 Z2080 43) 57),(R u120 Z3304 120)⟩,⟨(R u71 Z723 71),Z1516,Z2348,Z3644⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),Z1699,(R u57 Z2497 57),(R (R Z4084 u51 51) u115 115)⟩⟩,⟨⟨(R u1 Z383 1),Z1163,(R u70 Z1941 70),Z2806⟩,⟨(R Z602 u5 5),(R u91 Z1407 91),(R Z2165 u105 105),Z3373⟩,⟨Z768,(R u63 Z1538 63),Z2371,Z3816⟩,⟨Z989,Z1730,Z2579,Z4114⟩⟩,⟨⟨(R Z442 u2 2),(R u57 Z1225 57),(R u7 Z1977 7),(R u120 Z2898 120)⟩,⟨(R u6 Z638 6),Z1457,Z2276,Z3424⟩,⟨(R u1 Z798 1),Z1590,(R u63 (R u43 Z2399 43) 63),Z4024⟩,⟨Z1039,Z1799,Z2689,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1091 70),Z1869,Z2753⟩,⟨(R u91 Z503 91),(R (R Z1318 u89 89) u122 122),(R u120 Z2045 120),Z3199⟩,⟨(R u7 Z691 7),Z1497,Z2333,Z3559⟩,⟨Z873,(R u1 Z1650 1),Z2474,Z4054⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u7 Z1130 7),(R u6 Z1912 6),Z2785⟩,⟨Z569,Z1389,Z2122,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u71 Z730 71),Z1520,Z2357,Z3670⟩,⟨(R u91 Z935 91),Z1707,Z2541,Z4091⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1187 u8 8) u56 56),(R u70 Z1949 70),(R u120 Z2835 120)⟩,⟨Z610,Z1415,(R Z2169 u122 122),Z3380⟩,⟨Z775,(R u63 Z1550 63),Z2381,Z3824⟩,⟨Z999,(R Z1741 u66 66),(R (R Z2588 u113 113) u122 122),Z4118⟩⟩,⟨⟨Z451,(R Z1237 u27 27),(R u71 Z1993 71),(R u120 Z2904 120)⟩,⟨(R u6 Z648 6),(R (R Z1477 u89 89) u125 125),(R (R Z2299 u61 61) u173 173),Z3445⟩,⟨(R u1 Z811 1),(R (R Z1610 u64 64) u160 160),(R (R Z2429 u107 107) u127 127),Z4030⟩,⟨Z1048,(R (R Z1823 u44 44) u164 164),Z2701,Z4160⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u70 Z1099 70),Z1880,Z2761⟩,⟨Z527,(R u91 Z1354 91),(R u120 Z2054 120),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z700 7),Z1505,Z2337,Z3602⟩,⟨Z880,(R Z1661 u161 161),Z2482,Z4058⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u71 Z1146 71),(R u6 Z1921 6),(R u120 Z2790 120)⟩,⟨Z577,(R u60 Z1393 60),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3320⟩,⟨Z746,Z1526,Z2361,Z3742⟩,⟨(R Z972 u148 148),(R Z1717 u2 2),Z2553,(R (R Z4096 u51 51) u115 115)⟩⟩,⟨⟨Z421,(R u120 Z1196 120),Z1958,(R u120 Z2887 120)⟩,⟨Z618,Z1431,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3386⟩,⟨Z784,Z1563,(R u43 Z2387 43),Z3868⟩,⟨Z1003,(R Z1745 u66 66),(R Z2593 u122 122),(R (R Z4134 u51 51) u115 115)⟩⟩,⟨⟨Z459,Z1275,(R u71 Z2000 71),(R u120 Z2909 120)⟩,⟨(R u70 Z661 70),Z1481,Z2306,Z3472⟩,⟨(R (R Z840 u89 89) u113 113),Z1622,Z2435,Z4036⟩,⟨(R Z1055 u69 69),Z1833,Z2707,(R Z1055 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1110,Z1886,(R Z2775 u56 56)⟩,⟨(R (R Z550 u44 44) u140 140),(R u91 Z1365 91),(R u57 Z2072 57),(R u63 Z3231 63)⟩,⟨(R u71 Z714 71),Z1511,Z2342,Z3632⟩,⟨Z889,Z1693,Z2486,Z4079⟩⟩,⟨⟨(R u1 Z376 1),(R u71 Z1153 71),(R Z1926 u166 166),(R u120 Z2794 120)⟩,⟨Z590,(R u91 Z1402 91),Z2156,Z3328⟩,⟨Z758,Z1531,Z2366,Z3756⟩,⟨(R Z977 u148 148),Z1722,(R (R Z2563 u58 58) u178 178),Z4106⟩⟩,⟨⟨Z433,(R u120 Z1204 120),(R u7 Z1968 7),(R u120 Z2892 120)⟩,⟨(R Z627 u69 69),(R (R Z1451 u61 61) u157 157),Z2267,Z3413⟩,⟨(R Z790 u72 72),(R u91 Z1572 91),(R u63 Z2392 63),Z4019⟩,⟨Z1032,Z1773,Z2663,(R (R Z4141 u51 51) u115 115)⟩⟩,⟨⟨(R Z468 u66 66),(R (R Z1291 u58 58) u154 154),Z2005,(R u57 Z2927 57)⟩,⟨(R u70 Z670 70),Z1487,(R (R Z2325 u105 105) u125 125),Z3501⟩,⟨Z854,Z1635,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4041⟩,⟨(R u6 Z1063 6),Z1842,(R (R Z2726 u61 61) u181 181),(R u6 Z1063 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u6 Z1077 6),Z1851,(R Z2750 u125 125)⟩,⟨(R u43 Z481 43),Z1307,(R (R Z2035 u8 8) u56 56),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z679 70),Z1493,Z2330,Z3546⟩,⟨(R Z866 u2 2),(R u1 Z1644 1),Z2467,Z4050⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u7 Z1126 7),(R Z1901 u69 69),(R u120 Z2782 120)⟩,⟨Z557,Z1386,(R u57 Z2081 57),(R u120 Z3305 120)⟩,⟨(R u71 Z726 71),Z1517,Z2351,Z3645⟩,⟨Z925,Z1701,(R u57 Z2505 57),Z4085⟩⟩,⟨⟨(R u1 Z385 1),Z1168,(R u70 Z1944 70),(R u63 Z2820 63)⟩,⟨(R Z604 u5 5),(R u91 Z1409 91),(R (R Z2166 u105 105) u122 122),Z3375⟩,⟨Z769,(R u63 Z1543 63),Z2372,Z3817⟩,⟨Z990,Z1731,Z2580,Z4115⟩⟩,⟨⟨(R Z443 u2 2),(R u57 Z1226 57),(R u7 Z1978 7),(R u120 Z2900 120)⟩,⟨(R u6 Z642 6),Z1462,Z2280,Z3427⟩,⟨(R u1 Z800 1),Z1595,(R u63 (R u43 Z2401 43) 63),Z4025⟩,⟨Z1041,Z1803,(R u120 Z2692 120),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1093 70),(R Z1874 u5 5),Z2758⟩,⟨(R u91 Z506 91),(R (R Z1319 u89 89) u122 122),Z2048,Z3200⟩,⟨(R u7 Z694 7),Z1499,Z2334,Z3560⟩,⟨Z875,(R u1 Z1653 1),Z2476,Z4055⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1139 71),(R u6 Z1914 6),Z2786⟩,⟨Z574,(R u60 Z1390 60),Z2124,Z3317⟩,⟨(R u71 Z732 71),Z1522,Z2358,Z3689⟩,⟨(R (R Z947 u67 67) u115 115),Z1710,Z2547,Z4093⟩⟩,⟨⟨(R u65 Z399 65),Z1191,(R u70 Z1950 70),(R u120 Z2836 120)⟩,⟨Z612,Z1418,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3382⟩,⟨Z777,(R Z1555 u27 27),Z2382,Z3825⟩,⟨Z1000,(R Z1742 u66 66),(R (R Z2589 u113 113) u122 122),Z4121⟩⟩,⟨⟨Z453,Z1269,(R u71 Z1994 71),(R u120 Z2906 120)⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),(R (R Z2301 u61 61) u173 173),Z3446⟩,⟨(R u65 Z821 65),(R (R Z1612 u64 64) u160 160),(R (R Z2431 u107 107) u127 127),Z4032⟩,⟨(R Z1051 u69 69),(R (R Z1824 u44 44) u164 164),Z2703,(R Z1051 u69 69)⟩⟩⟩,⟨⟨⟨Z187,(R u70 Z1100 70),Z1881,Z2762⟩,⟨Z528,(R u123 (R u91 Z1355 91) 123),(R Z2059 u72 72),(R Z3208 u125 125)⟩,⟨(R u7 Z701 7),Z1508,Z2339,Z3606⟩,⟨Z882,(R u65 Z1670 65),Z2483,Z4061⟩⟩,⟨⟨Z368,(R u71 Z1148 71),(R u6 Z1923 6),(R u120 Z2791 120)⟩,⟨Z578,(R u60 Z1394 60),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨Z749,Z1528,Z2362,Z3743⟩,⟨(R Z973 u148 148),(R Z1718 u2 2),Z2557,Z4097⟩⟩,⟨⟨Z424,(R u120 Z1198 120),(R u7 Z1962 7),(R u120 Z2888 120)⟩,⟨Z619,Z1434,Z2260,Z3388⟩,⟨(R Z786 u72 72),(R u91 Z1565 91),(R u63 (R u43 Z2388 43) 63),Z4015⟩,⟨Z1004,(R u43 Z1748 43),Z2647,Z4135⟩⟩,⟨⟨Z460,Z1277,(R u71 Z2002 71),(R u120 Z2910 120)⟩,⟨(R u70 Z664 70),Z1482,Z2311,Z3473⟩,⟨Z845,Z1627,Z2439,Z4037⟩,⟨(R Z1056 u69 69),Z1837,Z2712,(R Z1056 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u7 Z1116 7),Z1890,(R Z2776 u56 56)⟩,⟨(R (R Z551 u44 44) u140 140),(R u123 (R u91 Z1366 91) 123),(R u57 Z2074 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z717 71),Z1512,Z2343,Z3633⟩,⟨(R Z892 u66 66),Z1695,Z2487,Z4081⟩⟩,⟨⟨(R u1 Z377 1),(R u71 Z1155 71),(R u70 Z1935 70),Z2796⟩,⟨Z596,(R u91 Z1403 91),Z2158,Z3351⟩,⟨(R Z760 u8 8),Z1532,Z2367,Z3769⟩,⟨Z978,Z1724,(R (R Z2565 u58 58) u178 178),(R (R Z4107 u51 51) u115 115)⟩⟩,⟨⟨Z434,(R u120 Z1207 120),(R u7 Z1973 7),(R u120 Z2895 120)⟩,⟨(R Z628 u69 69),(R (R Z1452 u61 61) u157 157),(R (R Z2270 u107 107) u124 124),Z3415⟩,⟨(R Z791 u72 72),(R Z1584 u127 127),(R u63 (R u43 Z2394 43) 63),Z4020⟩,⟨Z1034,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u60 Z2667 60),Z4142⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1292 u58 58) u154 154),Z2011,(R u57 Z2928 57)⟩,⟨(R u70 Z673 70),Z1488,(R Z2326 u125 125),Z3505⟩,⟨Z856,Z1636,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4042 u51 51) u115 115)⟩,⟨(R u6 Z1067 6),Z1847,Z2736,(R u6 Z1067 6)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u70 Z1086 70),Z1852,(R (R Z2751 u113 113) u125 125)⟩,⟨(R (R Z495 u3 3) u27 27),Z1312,Z2038,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z682,Z1494,Z2331,Z3547⟩,⟨(R Z868 u2 2),(R u1 Z1647 1),Z2470,Z4051⟩⟩,⟨⟨(R u7 Z295 7),(R u7 Z1127 7),Z1905,(R u120 Z2783 120)⟩,⟨Z566,Z1387,(R u57 Z2083 57),Z3306⟩,⟨(R u71 Z727 71),Z1518,Z2352,Z3661⟩,⟨(R u91 Z926 91),Z1704,(R u57 Z2506 57),Z4088⟩⟩,⟨⟨(R u1 Z386 1),Z1174,(R u70 Z1946 70),(R u63 Z2821 63)⟩,⟨Z607,Z1412,(R (R Z2167 u105 105) u122 122),Z3376⟩,⟨Z771,(R u63 Z1544 63),Z2374,Z3818⟩,⟨Z995,Z1733,Z2583,Z4116⟩⟩,⟨⟨(R Z446 u2 2),(R u57 Z1234 57),(R u71 Z1988 71),(R u120 Z2902 120)⟩,⟨(R u6 Z644 6),Z1468,Z2283,Z3441⟩,⟨(R u1 Z802 1),Z1601,Z2410,(R (R Z4026 u51 51) u115 115)⟩,⟨Z1043,Z1806,(R (R Z2697 u115 115) u124 124),(R (R Z4153 u51 51) u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u70 Z1095 70),(R Z1875 u5 5),Z2759⟩,⟨(R u91 Z512 91),(R (R Z1320 u89 89) u122 122),(R u120 Z2049 120),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z695 7),Z1500,Z2335,Z3582⟩,⟨Z876,(R u1 Z1656 1),Z2479,Z4056⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1142 71),(R u6 Z1918 6),Z2787⟩,⟨Z575,(R u60 Z1391 60),Z2126,Z3318⟩,⟨Z735,Z1523,Z2359,Z3690⟩,⟨Z951,(R Z1715 u2 2),Z2548,Z4094⟩⟩,⟨⟨(R u65 Z405 65),(R u120 Z1193 120),(R u70 Z1951 70),(R (R Z2858 u115 115) u127 127)⟩,⟨Z613,(R Z1427 u124 124),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3384⟩,⟨Z778,(R u91 Z1561 91),(R u43 Z2383 43),Z3854⟩,⟨Z1001,(R Z1743 u66 66),(R (R Z2591 u113 113) u122 122),Z4132⟩⟩,⟨⟨Z454,Z1272,(R u71 Z1997 71),(R u120 Z2907 120)⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),(R (R Z2302 u61 61) u173 173),Z3469⟩,⟨(R u65 Z824 65),(R (R Z1613 u64 64) u160 160),(R (R Z2433 u107 107) u127 127),Z4034⟩,⟨(R Z1053 u69 69),(R (R Z1825 u44 44) u164 164),Z2704,(R Z1053 u69 69)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u70 Z1103 70),Z1883,Z2770⟩,⟨Z532,(R u123 (R u91 Z1357 91) 123),(R u57 (R u43 Z2067 43) 57),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z703 7),Z1509,Z2340,Z3610⟩,⟨Z884,(R u65 Z1673 65),Z2484,Z4077⟩⟩,⟨⟨(R u1 Z370 1),(R u71 Z1150 71),(R u6 Z1924 6),(R u120 Z2792 120)⟩,⟨Z579,(R u60 Z1395 60),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3323⟩,⟨Z751,Z1529,Z2363,Z3746⟩,⟨(R Z975 u148 148),Z1720,Z2560,Z4100⟩⟩,⟨⟨Z425,Z1200,(R u7 Z1965 7),(R u120 Z2890 120)⟩,⟨Z622,Z1440,Z2262,Z3390⟩,⟨(R Z787 u72 72),(R u91 Z1566 91),(R u43 Z2389 43),Z4016⟩,⟨(R Z1025 u5 5),(R u43 Z1751 43),(R u60 Z2661 60),Z4138⟩⟩,⟨⟨Z463,Z1280,(R u71 Z2003 71),(R u120 Z2911 120)⟩,⟨(R u70 Z667 70),Z1485,Z2317,Z3491⟩,⟨Z847,Z1629,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4039⟩,⟨Z1057,Z1839,(R (R Z2721 u61 61) u181 181),Z1057⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u7 Z1118 7),Z1892,(R Z2777 u56 56)⟩,⟨(R (R Z552 u44 44) u140 140),(R u123 (R u91 Z1368 91) 123),(R u57 (R u43 Z2076 43) 57),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u71 Z720 71),Z1513,Z2345,Z3635⟩,⟨(R Z894 u66 66),Z1696,(R u57 Z2493 57),Z4082⟩⟩,⟨⟨(R u1 Z379 1),(R u71 Z1156 71),(R u70 Z1938 70),Z2797⟩,⟨Z599,(R u91 Z1404 91),Z2161,Z3353⟩,⟨(R Z761 u8 8),Z1533,Z2368,Z3773⟩,⟨Z981,Z1725,(R (R Z2566 u58 58) u178 178),Z4108⟩⟩,⟨⟨Z437,(R Z1210 u72 72),(R u7 Z1974 7),(R u120 Z2896 120)⟩,⟨Z633,(R (R Z1453 u61 61) u157 157),(R (R Z2273 u107 107) u124 124),Z3417⟩,⟨Z792,Z1587,(R u63 Z2396 63),Z4021⟩,⟨Z1035,(R (R (R Z1797 u67 67) u107 107) u115 115),(R u120 Z2685 120),Z4145⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1293 u58 58) u154 154),Z2016,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z674 70),Z1490,(R (R Z2327 u105 105) u125 125),Z3517⟩,⟨Z858,Z1637,Z2463,Z4043⟩,⟨(R u6 Z1073 6),Z1848,Z2742,(R u6 Z1073 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434502 ok2434502)
