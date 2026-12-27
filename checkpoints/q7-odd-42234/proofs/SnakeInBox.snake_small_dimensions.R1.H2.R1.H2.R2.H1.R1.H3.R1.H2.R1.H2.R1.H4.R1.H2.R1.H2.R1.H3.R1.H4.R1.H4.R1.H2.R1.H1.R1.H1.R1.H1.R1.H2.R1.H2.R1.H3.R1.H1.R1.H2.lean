import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2178986 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856897103) (lf 155653) (lf 155653)) (node (lf 7084274890716363292816) (lf 3457353) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 11584834533905444192282) (lf 126458870415456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 101553901283135817486237712)) (node (node (lf 1679517) (lf 8121024568) (lf 1679517) (lf 1679517)) (node (lf 57728185999397) (lf 3506547) (lf 57728185999397) (lf 57728185999397)) (lf 140200686117039) (lf 1558297154224275530)) (node (node (lf 47830836371475) (lf 141303419248833) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 12214255623) (lf 3154468903) (lf 3154468903)) (lf 565315) (lf 1843297)) (node (node (lf 837756402579759250) (lf 3391779) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1387141674337337364) (lf 139648178307096) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 8560262142083443753096) (lf 1908841))) (node (node (node (lf 1335443) (lf 140203907735727) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 3473749) (lf 11476967587) (lf 11476967587)) (lf 8389107771) (lf 712787)) (node (node (lf 1433735) (lf 208915598770236) (lf 1433735) (lf 1433735)) (node (lf 128104984289417) (lf 3441023) (lf 128104984289417) (lf 128104984289417)) (lf 35738356260913) (lf 139103053766813)) (node (node (lf 6715326495144419672198) (lf 3350935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 16107044871) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 123709890896033)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (node (lf 101167352037526) (lf 117659958689846) (lf 101167352037526) (lf 101167352037526)) (lf 5167996997) (lf 7047028777))) (node (node (node (lf 319495) (lf 111225344864161882050265136) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 3408225) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 47834326425623)) (node (node (lf 1543675923) (lf 210015244501054) (lf 1543675923) (lf 1543675923)) (node (lf 12550774955) (lf 12214255621) (lf 12550774955) (lf 12550774955)) (lf 141300197744801) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3326221) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 12885426193) (lf 132503030849705) (lf 132503030849705)) (lf 8486430125394151096454) (lf 7047241765)) (node (node (lf 6375596055) (lf 3408183) (lf 6375596055) (lf 6375596055)) (node (lf 8120705081) (lf 138550948364346) (lf 8120705081) (lf 8120705081)) (lf 8707854109071898132676) (lf 1117024664621465768))) (node (node (node (lf 368657) (lf 132506789224625) (lf 368657) (lf 368657)) (node (lf 127005875314855) (lf 3539303) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705591) (lf 136904298930391)) (node (node (lf 1677893651) (lf 141304359002305) (lf 1677893651) (lf 1677893651)) (node (lf 11879686315) (lf 16107044869) (lf 11879686315) (lf 11879686315)) (lf 5570601027) (lf 123710025162911)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840803) (lf 16912449553) (lf 3959840803) (lf 3959840803)) (lf 119311039013063) (lf 13208364209916567371846)) (node (node (lf 53330676293663) (lf 3375425) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184553) (lf 136352864600136) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 7584194605)))) (node (node (node (node (lf 286727) (lf 69826438291535) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 3195211) (lf 1335331) (lf 1335331)) (node (lf 105015911211163) (lf 139653010145376) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595533)) (node (node (lf 385041) (lf 17249018089) (lf 385041) (lf 385041)) (node (lf 89464347790445215167578120) (lf 3187075) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866551) (lf 122610379350171)) (node (node (lf 84023517438318590189256710) (lf 9482770504547611443392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468967) (lf 12885426183) (lf 7449468967) (lf 7449468967)) (lf 630853) (lf 193520556818464)) (node (node (lf 1286173) (lf 3162407) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 109962437656616) (lf 34638307680279) (lf 34638307680279)) (lf 1486237360290619458) (lf 7047274537))) (node (node (node (lf 1089541) (lf 17114718415) (lf 1089541) (lf 1089541)) (node (lf 2751766563) (lf 3408215) (lf 2751766563) (lf 2751766563)) (lf 4362575901) (lf 6107619411)) (node (node (lf 1695919) (lf 17249050861) (lf 1695919) (lf 1695919)) (node (lf 8560118005452542083208) (lf 57349) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738221944865) (lf 1008927827197264028)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 16912449543) (lf 62126769446959) (lf 62126769446959)) (lf 98531217821735768159698950) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3457327) (lf 14832345237) (lf 14832345237)) (node (lf 4362543159) (lf 131953610063926) (lf 4362543159) (lf 4362543159)) (lf 7315497029) (lf 66527500509225))) (node (node (node (lf 1368199) (lf 132507192107241) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 3514795) (lf 56628540153895) (lf 56628540153895)) (lf 1564735) (lf 1540278906820018198)) (node (node (lf 1812127763) (lf 141304358887615) (lf 1812127763) (lf 1812127763)) (node (lf 12550758563) (lf 12885426181) (lf 12550758563) (lf 12550758563)) (lf 141300197728433) (lf 52232909938719)) (node (node (lf 119309428007061) (lf 3260687) (lf 119309428007061) (lf 119309428007061)) (node (lf 132504104607917) (lf 14362001425) (lf 132504104607917) (lf 132504104607917)) (lf 1646665) (lf 7315726405)) (node (node (lf 12819112095) (lf 3522871) (lf 12819112095) (lf 12819112095)) (node (lf 35737953443865) (lf 119859653066816) (lf 35737953443865) (lf 35737953443865)) (lf 6376005711) (lf 16040960203))) (node (node (node (lf 630789) (lf 8892402629997261095088) (lf 630789) (lf 630789)) (node (lf 127005875364007) (lf 3309935) (lf 127005875364007) (lf 127005875364007)) (lf 69823216672799) (lf 136903762043033)) (node (node (lf 1946361877) (lf 141304358904033) (lf 1946361877) (lf 1946361877)) (node (lf 11879686309) (lf 16912449541) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 140202699612375)) (node (node (lf 10404368998033204142098) (lf 3522841) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094058533) (lf 92369177608216) (lf 4094058533) (lf 4094058533)) (lf 119310502125705) (lf 13208364209916567142438)) (node (node (lf 53330676293657) (lf 3522881) (lf 53330676293657) (lf 53330676293657)) (node (lf 1116994424628641944) (lf 123159664394326) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16040714439) (lf 8389500973)))) (node (node (node (node (lf 548899) (lf 16175194343) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 3440973) (lf 6644080675) (lf 6644080675)) (node (lf 103366643761306) (lf 139653412798566) (lf 103366643761306) (lf 103366643761306)) (lf 123709085556937)) (node (node (lf 385055) (lf 16712016057) (lf 385055) (lf 385055)) (node (lf 101716168335525) (lf 3416479) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 14362001415) (lf 11879702695) (lf 11879702695)) (lf 112163408068740) (lf 123710025212121)) (node (node (lf 2214830101) (lf 3309863) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 126455112319016) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14698520779) (lf 66527500755017))) (node (node (node (lf 565253) (lf 9372026984762097385646) (lf 565253) (lf 565253)) (node (lf 335909) (lf 3539287) (lf 335909) (lf 335909)) (lf 8389107757) (lf 6107586579)) (node (node (lf 270353) (lf 16980484317) (lf 270353) (lf 270353)) (node (lf 32438613270563) (lf 139269) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779502624) (lf 1826911)) (node (node (lf 31338296188951) (lf 3211529) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 10200743953) (lf 62126769446953) (lf 62126769446953)) (lf 118211393167559) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3309873) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558569) (lf 105565599039546) (lf 35737953558569) (lf 35737953558569)) (lf 14832738507) (lf 136904835915977))) (node (node (node (lf 79790579942186610048679940) (lf 132507192074449) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 3457381) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956091) (lf 122610110881943)) (node (node (lf 5570256915) (lf 140754603065534) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 14362001413) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 69825364418591)) (node (node (lf 7969714099905612644488) (lf 3391763) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827497320592) (lf 15033171985) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 57729796874309) (lf 1603340847951921188)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (node (lf 94300641436780481776779288) (lf 136352327729216) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 7449731147) (lf 15973843146))) (node (node (node (lf 9887797121271134814212) (lf 811091) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 3441009) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96114251522628260181950494) (lf 136903761928345)) (node (node (lf 85771907383428) (lf 141304224751841) (lf 85771907383428) (lf 85771907383428)) (node (lf 15906218149) (lf 139271) (lf 15906218149) (lf 15906218149)) (lf 13624713411) (lf 140202699579599)) (node (node (lf 120407194837147) (lf 3277083) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094107669) (lf 109961363914776) (lf 4094107669) (lf 4094107669)) (lf 128106595131529) (lf 128108608413863)) (node (node (lf 88521357631641) (lf 3490115) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064487963) (lf 138552827412566) (lf 33539064487963) (lf 33539064487963)) (lf 53331750412361) (lf 16175177901)))) (node (node (node (node (lf 1597573) (lf 140203907735783) (lf 1597573) (lf 1597573)) (node (lf 3422904355) (lf 3342673) (lf 3422904355) (lf 3422904355)) (node (lf 35738222026797) (lf 138555109113976) (lf 35738222026797) (lf 35738222026797)) (lf 8265082710607389065360)) (node (node (lf 1302673) (lf 141303956054201) (lf 1302673) (lf 1302673)) (node (lf 128105521160359) (lf 3539325) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 123709890977997)) (node (node (lf 100615985488019) (lf 3260675) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 15033171975) (lf 12819226795) (lf 12819226795)) (lf 56629748359235) (lf 123710025113761)) (node (node (lf 10805813403) (lf 3457321) (lf 10805813403) (lf 10805813403)) (node (lf 101717107859607) (lf 139649252048936) (lf 101717107859607) (lf 101717107859607)) (lf 14698504387) (lf 7584161865))) (node (node (node (lf 1613957) (lf 62129856913457) (lf 1613957) (lf 1613957)) (node (lf 92370051022980) (lf 3490139) (lf 92370051022980) (lf 92370051022980)) (lf 106115557187741) (lf 186922480205844)) (node (node (lf 1319057) (lf 2089087) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 10200743941) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 53332690034719)) (node (node (lf 10330428900450345598984) (lf 3195149) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645356941328) (lf 12214255633) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 127007486173379) (lf 811043)) (node (node (lf 2080595991) (lf 3473717) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136297) (lf 123157785346106) (lf 66524279136297) (lf 66524279136297)) (lf 15906513101) (lf 136905372803241))) (node (node (node (lf 6198790635083801870468) (lf 132507057856721) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 3408231) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956079) (lf 118761685827734)) (node (node (lf 10403111059) (lf 140203706269886) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 15033171973) (lf 7315267629) (lf 7315267629)) (lf 9445602263833815416992) (lf 140202833862875)) (node (node (lf 7969822190145161560200) (lf 3227927) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 417811) (lf 16107044881) (lf 417811) (lf 417811)) (lf 12101532530700077023240) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3162431) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107875993) (lf 119860189937736) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 15973564586))) (node (node (node (lf 1286277) (lf 2072825) (lf 1286277) (lf 1286277)) (node (lf 26940786663433) (lf 3359091) (lf 26940786663433) (lf 26940786663433)) (lf 140200686117051) (lf 1117012018962432152)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 10200743943) (lf 3288719403) (lf 3288719403)) (lf 4899512387) (lf 9371954918371161194654)) (node (node (lf 102815008776339) (lf 3244321) (lf 102815008776339) (lf 102815008776339)) (node (lf 1387141674337452068) (lf 126454038577176) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 7969930299079227113608) (lf 1071984270166769830)) (node (node (lf 106113677893785) (lf 3342663) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834534455804051498) (lf 131956025983066) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 62127843418185) (lf 139104396091565))))) (node (node (node (node (node (lf 286725) (lf 62129856897071) (lf 286725) (lf 286725)) (node (lf 8264866511433774596240) (lf 3490121) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 105016045559979) (lf 131956428636256) (lf 105016045559979) (lf 105016045559979)) (lf 101553901350691461298487312)) (node (node (lf 1679533) (lf 991288) (lf 1679533) (lf 1679533)) (node (lf 57728186064937) (lf 3539315) (lf 57728186064937) (lf 57728186064937)) (lf 140200686117023) (lf 1558297154224275482)) (node (node (lf 47832446984211) (lf 9482770506747171700960) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 12214919222) (lf 4228243499) (lf 4228243499)) (lf 5167980613) (lf 53332689952801)) (node (node (lf 981871590655615122) (lf 3424547) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 7584161895))) (node (node (node (lf 1597587) (lf 17114718439) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 3490133) (lf 11476983971) (lf 11476983971)) (lf 68723570860077) (lf 745555)) (node (node (lf 1695879) (lf 25502392380) (lf 1695879) (lf 1695879)) (node (lf 6789194545579406164104) (lf 3473791) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 139103322218701)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 141302345474209)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (node (lf 855785096552431766) (lf 119858981978166) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497035) (lf 66528037642313))) (node (node (node (lf 581639) (lf 13577312605488510795824) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 3440993) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 1540282755446358086)) (node (node (lf 1812111379) (lf 1720444884026638398) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 12214902838) (lf 102816082649251) (lf 102816082649251)) (lf 106115557171377) (lf 69825498701855)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607919) (lf 12886089792) (lf 132504104607919) (lf 132504104607919)) (lf 8486466154191170060422) (lf 7315677253)) (node (node (lf 6375858207) (lf 3424567) (lf 6375858207) (lf 6375858207)) (node (lf 3825541145) (lf 139650460008506) (lf 3825541145) (lf 3825541145)) (lf 1695823) (lf 1080992019110232232))) (node (node (node (lf 630801) (lf 141303419117745) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 3178861) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705583) (lf 123709622509721)) (node (node (lf 1946329107) (lf 141304358969585) (lf 1946329107) (lf 1946329107)) (node (lf 11611234469) (lf 16107217008) (lf 11611234469) (lf 11611234469)) (lf 6644342851) (lf 140202833862863)) (node (node (lf 50031738740763) (lf 3424537) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 16912621692) (lf 3959840787) (lf 3959840787)) (lf 128107132035271) (lf 13208364209916567371814)) (node (node (lf 35736342732825) (lf 3408193) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184537) (lf 138551887888456) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619) (lf 68727060930637)))) (node (node (node (node (lf 548871) (lf 69826438291503) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 3244363) (lf 2617548835) (lf 2617548835)) (node (lf 104466222637226) (lf 131956831289446) (lf 104466222637226) (lf 104466222637226)) (lf 123709085573321)) (node (node (lf 647185) (lf 17249018073) (lf 647185) (lf 647185)) (node (lf 89464347826474012186542088) (lf 3219847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866543) (lf 121510733373595)) (node (node (lf 84023517546408279781031942) (lf 9482761497348356702400) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 12886007872) (lf 7449600047) (lf 7449600047)) (lf 112713432342723) (lf 1585320401457250336)) (node (node (lf 2214830107) (lf 3211559) (lf 2214830107) (lf 2214830107)) (node (lf 30239992635415) (lf 117659019165736) (lf 30239992635415) (lf 30239992635415)) (lf 120410416455883) (lf 66528037642343))) (node (node (node (lf 73733) (lf 17114718383) (lf 73733) (lf 73733)) (node (lf 303139) (lf 3424599) (lf 303139) (lf 303139)) (lf 8389140541) (lf 5839151171)) (node (node (lf 927837191354318982) (lf 17249050845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123400) (lf 1105925) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96716463925156082222497824) (lf 1135030266232520860)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 16912539772) (lf 35737416605737) (lf 35737416605737)) (lf 113812943986883) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3178801) (lf 14832607389) (lf 14832607389)) (node (lf 3825655849) (lf 136351656640566) (lf 3825655849) (lf 3825655849)) (lf 12249124497688531386436) (lf 136905372803303))) (node (node (node (lf 1630343) (lf 141303419363565) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 3375461) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244535) (lf 1540282755446259734)) (node (node (lf 3422740499) (lf 141304358756543) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 12885991488) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728417) (lf 69825364451407)) (node (node (lf 101715631349897) (lf 3293455) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 14362484822) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453701) (lf 7046996005)) (node (node (lf 14966595743) (lf 3178809) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (lf 7449747535) (lf 16040960171))) (node (node (node (lf 368669) (lf 9445818464107209818288) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 3342703) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96111964126363120197550110) (lf 136904298930377)) (node (node (lf 204821) (lf 141304358904001) (lf 204821) (lf 204821)) (node (lf 12685025453) (lf 16912523388) (lf 12685025453) (lf 12685025453)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 10404369013426501156891) (lf 3162395) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094058517) (lf 100065759117336) (lf 4094058517) (lf 4094058517)) (lf 128106595147913) (lf 13208364209366475784230)) (node (node (lf 87045020344130017658339344) (lf 3547567) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1116998273120665752) (lf 126458199326806) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040845519) (lf 13429788193594314162220)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114734831) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2886000675) (lf 3490125) (lf 2886000675) (lf 2886000675)) (node (lf 104466155389082) (lf 136355548954736) (lf 104466155389082) (lf 104466155389082)) (lf 132505178579145)) (node (node (lf 647199) (lf 16711884985) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3441021) (lf 101716705222823) (lf 101716705222823)) (lf 7084410014100092207262) (lf 999920078253801626)) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 14362402902) (lf 12819243183) (lf 12819243183)) (lf 112163609419908) (lf 141302345490653)) (node (node (lf 4093911069) (lf 3375401) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 131952670539816) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410416439491) (lf 66527500754985))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 368677) (lf 3359067) (lf 368677) (lf 368677)) (lf 8389107741) (lf 5570600981)) (node (node (lf 401425) (lf 16980484285) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 1187845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238511067168) (lf 53332690034775)) (node (node (lf 84626873552489231146975240) (lf 3227913) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91880723694654925561987088) (lf 10201735192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007486189767) (lf 9445746396616225063072)) (node (node (lf 2214846487) (lf 3375413) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 109963645616186) (lf 35737953558553) (lf 35737953558553)) (lf 15906480331) (lf 136904835915945))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074417) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 3506533) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356211759) (lf 122609976533143)) (node (node (lf 82814444134824463330082835) (lf 140754602934462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 14362386518) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545760) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161576596) (lf 3522835) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 450611) (lf 15033573472) (lf 450611) (lf 450611)) (lf 12101532530700077023300) (lf 1603338648525766692)) (node (node (lf 12819095703) (lf 3440955) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 138551351017536) (lf 106115288719529) (lf 106115288719529)) (lf 6375989319) (lf 15973843114))) (node (node (node (lf 1286289) (lf 811059) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 3457393) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 1117015867454570696)) (node (node (lf 85772108734596) (lf 141304224751809) (lf 85772108734596) (lf 85772108734596)) (node (lf 15906349229) (lf 1187847) (lf 15906349229) (lf 15906349229)) (lf 13624729795) (lf 140202699579551)) (node (node (lf 102814874558611) (lf 3440925) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825508373) (lf 117657945423896) (lf 3825508373) (lf 3825508373)) (lf 128107668971721) (lf 131407143297191)) (node (node (lf 106113677910169) (lf 3162439) (lf 106113677910169) (lf 106113677910169)) (node (lf 33539064422427) (lf 139652339056726) (lf 33539064422427) (lf 33539064422427)) (lf 62127843434569) (lf 16980484301)))) (node (node (node (node (lf 1204359) (lf 132507192058063) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 3375445) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311931) (lf 139654620758136) (lf 68723839311931) (lf 68723839311931)) (lf 8855378520966094717072)) (node (node (lf 1433745) (lf 1153058409375531192) (lf 1433745) (lf 1433745)) (node (lf 101716168319113) (lf 3359103) (lf 101716168319113) (lf 101716168319113)) (lf 9371810785588483047582) (lf 139103322218715)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 15033491552) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 141302345490593)) (node (node (lf 10537361557) (lf 3506473) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (lf 981897982156300482) (lf 7584161833))) (node (node (node (lf 1105927) (lf 62129856716849) (lf 1105927) (lf 1105927)) (node (lf 94569074278532) (lf 3318163) (lf 94569074278532) (lf 94569074278532)) (lf 139101174472891) (lf 186922480205844)) (node (node (lf 1450129) (lf 69826438225983) (lf 1450129) (lf 1450129)) (node (lf 11745468587) (lf 10201636888) (lf 11745468587) (lf 11745468587)) (lf 106115691389089) (lf 53332690001999)) (node (node (lf 10330428900450345582600) (lf 3244301) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97318524526761) (lf 12215001142) (lf 97318524526761) (lf 97318524526761)) (lf 127008023044291) (lf 6913024067)) (node (node (lf 4228112411) (lf 3506485) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136281) (lf 126456320278586) (lf 66524279136281) (lf 66524279136281)) (lf 14832738501) (lf 132506789159081))) (node (node (node (lf 7379382255801213173892) (lf 132507057856689) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 3424615) (lf 127004935774371) (lf 127004935774371)) (lf 69823350956063) (lf 999917878962077846)) (node (node (lf 84672462880915) (lf 141304359002361) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 15033475168) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 123710025195679)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 16107315312) (lf 3959873587) (lf 3959873587)) (lf 12101532530700077006856) (lf 61029942616135)) (node (node (lf 1318945) (lf 3277119) (lf 1318945) (lf 1318945)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 1941613))) (node (node (node (lf 1417349) (lf 2064632) (lf 1417349) (lf 1417349)) (node (lf 57727649128487) (lf 3391859) (lf 57727649128487) (lf 57727649128487)) (lf 106115691372719) (lf 1117015867454455960)) (node (node (lf 30238650343447) (lf 141303956250849) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 10201653272) (lf 3288719399) (lf 3288719399)) (lf 4899512387) (lf 9371954918371161129118)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 1387141674337452052) (lf 131951596797976) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 123705863938201) (lf 3375433) (lf 123705863938201) (lf 123705863938201)) (node (lf 11584834534455804051482) (lf 136354072559706) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 62128917192781) (lf 1135039063399170220))))) (node (node (node (node (node (lf 548869) (lf 69826572574799) (lf 548869) (lf 548869)) (node (lf 8265006124671624773776) (lf 3539273) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105016045559963) (lf 136354475212896) (lf 105016045559963) (lf 105016045559963)) (lf 114912858317001)) (node (node (lf 918828892453732484) (lf 8121024568) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 3252619) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309487) (lf 1558295504352788506)) (node (node (lf 47832447049751) (lf 9482770506747171569856) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 12482723847) (lf 7449468971) (lf 7449468971)) (lf 5167980613) (lf 193520556818512)) (node (node (lf 981886983952629915) (lf 3457315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638441930775) (lf 102265856147496) (lf 34638441930775) (lf 34638441930775)) (lf 1486230763086635074) (lf 8121032807))) (node (node (node (lf 1597603) (lf 16040911055) (lf 1597603) (lf 1597603)) (node (lf 93469629776035) (lf 3539285) (lf 93469629776035) (lf 93469629776035)) (lf 68723570860061) (lf 680003)) (node (node (lf 1433759) (lf 208915598770236) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123428) (lf 3506559) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356228129) (lf 139103322218653)) (node (node (lf 7896026205551489900678) (lf 3449251) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416622121) (lf 16643981319) (lf 35737416622121) (lf 35737416622121)) (lf 98530627489893313900199942) (lf 123709622460577)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 104465886920854) (lf 123157516910646) (lf 104465886920854) (lf 104465886920854)) (lf 5436448837) (lf 66528037642281))) (node (node (node (lf 1122439) (lf 13577312605488242360368) (lf 1122439) (lf 1122439)) (node (lf 30239724216359) (lf 3473761) (lf 30239724216359) (lf 30239724216359)) (lf 1135011022429847708) (lf 12617996332616565440534)) (node (node (lf 3422724115) (lf 1720444884026638398) (lf 3422724115) (lf 3422724115)) (node (lf 11745452195) (lf 12482723845) (lf 11745452195) (lf 11745452195)) (lf 141300197728441) (lf 52232909938767)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751766697) (lf 13422362641) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489772093574) (lf 7315677221)) (node (node (lf 10805829787) (lf 3473719) (lf 10805829787) (lf 10805829787)) (node (lf 8120639529) (lf 109964048269376) (lf 8120639529) (lf 8120639529)) (lf 5436465227) (lf 1117020816129196200))) (node (node (node (lf 237573) (lf 9445818464107210014928) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 3342701) (lf 127005338427555) (lf 127005338427555)) (lf 69823216705567) (lf 136903762043081)) (node (node (lf 172051) (lf 141304358969569) (lf 172051) (lf 172051)) (node (lf 12684992683) (lf 16643981317) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 140202833862815)) (node (node (lf 50031738707987) (lf 3473689) (lf 50031738707987) (lf 50031738707987)) (node (lf 3825623077) (lf 17046683665) (lf 3825623077) (lf 3825623077)) (lf 114912455614601) (lf 108202919607636519910162470)) (node (node (lf 53328528777241) (lf 3440961) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614182553) (lf 139651399532616) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443) (lf 68727060930605)))) (node (node (node (node (lf 286739) (lf 13503521126143398363182) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 3260747) (lf 2885984291) (lf 2885984291)) (node (lf 104466222637210) (lf 136354877866086) (lf 104466222637210) (lf 104466222637210)) (lf 132505178595529)) (node (node (lf 253959) (lf 17249018041) (lf 253959) (lf 253959)) (node (lf 89464347826477860678582280) (lf 3375485) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3162371) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 13422362631) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 918844288368394372) (lf 1585320401457250336)) (node (node (lf 1946378261) (lf 3227943) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 119858042454056) (lf 34638307581975) (lf 34638307581975)) (lf 13893214411) (lf 62129454243913))) (node (node (node (lf 172037) (lf 140203773452495) (lf 172037) (lf 172037)) (node (lf 3020234789) (lf 3473751) (lf 3020234789) (lf 3020234789)) (lf 68723839311917) (lf 5839151123)) (node (node (lf 1187857) (lf 17249050813) (lf 1187857) (lf 1187857)) (node (lf 8560118009301034107016) (lf 1089543) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 1135028616763637916)) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 17046683655) (lf 62125695672361) (lf 62125695672361)) (lf 118210990497987) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3211569) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655833) (lf 138550679928886) (lf 3825655833) (lf 3825655833)) (lf 14027432139) (lf 132506789404873))) (node (node (node (lf 1122313) (lf 132507192107217) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 3391845) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244527) (lf 12617996332616565440534)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 13422362629) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 69825364451359)) (node (node (lf 119307817394313) (lf 3326223) (lf 119307817394313) (lf 119307817394313)) (node (lf 7084346957107568115856) (lf 14630469649) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 57729259987013) (lf 7315431461)) (node (node (lf 10671579287) (lf 3309881) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023577) (lf 126456722931776) (lf 66524816023577) (lf 66524816023577)) (lf 5302214727) (lf 15906463915))) (node (node (node (lf 630813) (lf 9445818464106941382832) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 3375473) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96114251527134608856825886) (lf 123709622395033)) (node (node (lf 237589) (lf 141304358772929) (lf 237589) (lf 237589)) (node (lf 15906250925) (lf 17046683653) (lf 15906250925) (lf 15906250925)) (lf 97322144410151951708749891) (lf 140202699612367)) (node (node (lf 87421711769747) (lf 3195163) (lf 87421711769747) (lf 87421711769747)) (node (lf 3422855189) (lf 102264782405656) (lf 3422855189) (lf 3422855189)) (lf 128107132035269) (lf 131407277777095)) (node (node (lf 87046200935750735069642768) (lf 3391811) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1531963) (lf 131955757547606) (lf 1531963) (lf 1531963)) (lf 8781650092566125297862) (lf 16980517101)))) (node (node (node (node (lf 1204357) (lf 16175194319) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 3178833) (lf 3422871587) (lf 3422871587)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 132506252353741)) (node (node (lf 647215) (lf 141303956185305) (lf 647215) (lf 647215)) (node (lf 97318121824393) (lf 3473789) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751548590) (lf 120960977551514)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 14630469639) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 123710025179345)) (node (node (lf 4093878293) (lf 3408169) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835849238) (lf 136350717116456) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13893198019) (lf 57731273269289))) (node (node (node (lf 1220741) (lf 62129856946257) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 3391835) (lf 95119098552483) (lf 95119098552483)) (lf 95509714830349899919622172) (lf 22817685572)) (node (node (lf 663569) (lf 16980353213) (lf 663569) (lf 663569)) (node (lf 1342097980676988962) (lf 1089553) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 11806208974138999439392) (lf 53332690034767)) (node (node (lf 10330428900450345598996) (lf 3293449) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91882494582086001678942224) (lf 11274616849) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127008023060679) (lf 843875)) (node (node (lf 4228128799) (lf 3391797) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023607) (lf 117660227125306) (lf 66524816023607) (lf 66524816023607)) (lf 14027432133) (lf 128108608430249))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363537) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 3539301) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356211743) (lf 122060287959238)) (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 14630469637) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 123710025195735)) (node (node (lf 7969822186296669536392) (lf 3162391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 483379) (lf 15435874321) (lf 483379) (lf 483379)) (lf 99135754491495030974873608) (lf 1603340847549022244)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719513) (lf 139650862661696) (lf 106115288719513) (lf 106115288719513)) (lf 7449731143) (lf 130857723052202))) (node (node (node (lf 1417361) (lf 679987) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 3482023) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405487) (lf 1008925627905540248)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 1105937) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 111063963566275) (lf 9371954918371161194702)) (node (node (lf 120407060603027) (lf 3178785) (lf 120407060603027) (lf 120407060603027)) (node (lf 4093943829) (lf 119856968712216) (lf 4093943829) (lf 4093943829)) (lf 128107132035209) (lf 130857454854342)) (node (node (lf 123705863954585) (lf 3211591) (lf 123705863954585) (lf 123705863954585)) (node (lf 32439015923739) (lf 123159932829786) (lf 32439015923739) (lf 32439015923739)) (lf 62128917192783) (lf 16980484269)))) (node (node (node (node (lf 1335431) (lf 132507192058031) (lf 1335431) (lf 1335431)) (node (lf 87650737709102135901454371) (lf 3391829) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094124077) (lf 139654889193596) (lf 4094124077) (lf 4094124077)) (lf 8855446076609906966672)) (node (node (lf 1695889) (lf 2072701) (lf 1695889) (lf 1695889)) (node (lf 128105521160357) (lf 3383707) (lf 128105521160357) (lf 128105521160357)) (lf 9371806279240076607646) (lf 123709890977949)) (node (node (lf 118209782145171) (lf 3293443) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 15435874311) (lf 12819226791) (lf 12819226791)) (lf 56630151028807) (lf 141302345474265)) (node (node (lf 12684861595) (lf 3522857) (lf 12684861595) (lf 12684861595)) (node (lf 104465954168998) (lf 105565330604086) (lf 104465954168998) (lf 104465954168998)) (lf 1679437) (lf 8121032777))) (node (node (node (lf 73735) (lf 13577312605488510992464) (lf 73735) (lf 73735)) (node (lf 94569275629700) (lf 3342687) (lf 94569275629700) (lf 94569275629700)) (lf 139100906021037) (lf 22817570836)) (node (node (lf 1712273) (lf 210015244632158) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 11274616837) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 69825498701911)) (node (node (lf 88520954929301) (lf 3260685) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 12482723857) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 6913024035)) (node (node (lf 6375596059) (lf 3522869) (lf 6375596059) (lf 6375596059)) (node (lf 4362543145) (lf 131953878499386) (lf 4362543145) (lf 4362543145)) (lf 15906480325) (lf 136904835670185))) (node (node (node (lf 7379454313395251101828) (lf 141303419347153) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 3457383) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148527) (lf 122060220711062)) (node (node (lf 1220629) (lf 141304359002353) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 15435874309) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 123710025162959)) (node (node (lf 50029859676187) (lf 3293463) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 16643981329) (lf 3691405347) (lf 3691405347)) (lf 128106595147973) (lf 61029808365639)) (node (node (lf 35736342749209) (lf 3309887) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 126457259802696) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 8389533805))) (node (node (node (lf 1679493) (lf 2039929) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 3424627) (lf 26940786647049) (lf 26940786647049)) (lf 106115691372703) (lf 1794139)) (node (node (lf 47830836387863) (lf 141303956250817) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 11274616839) (lf 4228259887) (lf 4228259887)) (lf 5167947843) (lf 9371954918370892693662)) (node (node (lf 120409073901723) (lf 3293473) (lf 120409073901723) (lf 120409073901723)) (node (lf 1387139474911428628) (lf 136349643374616) (lf 1387139474911428628) (lf 1387139474911428628)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 3408201) (lf 123708011454621) (lf 123708011454621)) (node (lf 11584834534455803985946) (lf 138553095848026) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62128917192777) (lf 1957999))))) (node (node (node (node (node (lf 155655) (lf 69826572574767) (lf 155655) (lf 155655)) (node (lf 8265006124671624741008) (lf 3162443) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 123709085573325)) (node (node (lf 253969) (lf 8121024568) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 3449251) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105015911309471) (lf 122610379350219)) (node (node (lf 84022336846697872777953286) (lf 9482770506746634698944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 12483354682) (lf 4228243495) (lf 4228243495)) (lf 598085) (lf 1585320401457250336)) (node (node (lf 981886983818403986) (lf 3522851) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772698647) (lf 105564391079976) (lf 31339772698647) (lf 31339772698647)) (lf 1486237360290627659) (lf 7047274569))) (node (node (node (lf 873787397950718084) (lf 16040911023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3359063) (lf 1351717) (lf 1351717)) (lf 4362575917) (lf 679955)) (node (node (lf 1695903) (lf 208915598770236) (lf 1695903) (lf 1695903)) (node (lf 8560081976655523119240) (lf 3539327) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356162593) (lf 1135030266232520908)) (node (node (lf 7896026205551422750854) (lf 3482023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695688745) (lf 16644104312) (lf 62125695688745) (lf 62125695688745)) (lf 98531217785703672605851654) (lf 141302345375905)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 1515577) (lf 126456051843126) (lf 1515577) (lf 1515577)) (lf 7315529805) (lf 62129453998121))) (node (node (node (lf 1237127) (lf 13577312604388730732592) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 3490145) (lf 56628003282983) (lf 56628003282983)) (lf 1135012671898615964) (lf 1540282755446358038)) (node (node (lf 5570207763) (lf 141304358887647) (lf 5570207763) (lf 5570207763)) (node (lf 12550791339) (lf 12483338298) (lf 12550791339) (lf 12550791339)) (lf 106115557105825) (lf 69825364451415)) (node (node (lf 101715094446217) (lf 3244303) (lf 101715094446217) (lf 101715094446217)) (node (lf 132503030833321) (lf 13422960712) (lf 132503030833321) (lf 132503030833321)) (lf 8486466157489704943750) (lf 6644342821)) (node (node (lf 10805829783) (lf 3506487) (lf 10805829783) (lf 10805829783)) (node (lf 8120639513) (lf 117660629778496) (lf 8120639513) (lf 8120639513)) (lf 5436465223) (lf 1117024664621220008))) (node (node (node (lf 368645) (lf 9445818464107210014896) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 3285391) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672815) (lf 119311441666201)) (node (node (lf 1946361877) (lf 141304358969537) (lf 1946361877) (lf 1946361877)) (node (lf 15906218155) (lf 16644087928) (lf 15906218155) (lf 15906218155)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 10404224882845128286226) (lf 3490073) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825623061) (lf 17046839422) (lf 3825623061) (lf 3825623061)) (lf 128107668906183) (lf 13208337187768711561254)) (node (node (lf 53330676293661) (lf 3473729) (lf 53330676293661) (lf 53330676293661)) (node (lf 864792845495894168) (lf 119861129461846) (lf 864792845495894168) (lf 864792845495894168)) (lf 14966972615) (lf 8389501005)))) (node (node (node (node (lf 548883) (lf 13503584176538181550126) (lf 548883) (lf 548883)) (node (lf 3422855203) (lf 3342667) (lf 3422855203) (lf 3422855203)) (node (lf 855787295844155546) (lf 138553901154406) (lf 855787295844155546) (lf 855787295844155546)) (lf 132506252353743)) (node (node (lf 647175) (lf 16712016089) (lf 647175) (lf 647175)) (node (lf 89464347826477860678565896) (lf 3391869) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833775) (lf 122060556427466)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 13422878792) (lf 11879702699) (lf 11879702699)) (lf 109964384813188) (lf 193520556703776)) (node (node (lf 4093878299) (lf 3260711) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 123156577386536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980291) (lf 62129454243881))) (node (node (node (lf 303109) (lf 140203773452463) (lf 303109) (lf 303109)) (node (lf 3020234789) (lf 3490135) (lf 3020234789) (lf 3020234789)) (lf 68723839311901) (lf 6107586627)) (node (node (lf 139273) (lf 141304224653533) (lf 139273) (lf 139273)) (node (lf 1400875) (lf 1106053) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 1135030266232406172)) (node (node (lf 31337759301653) (lf 3178761) (lf 31337759301653) (lf 31337759301653)) (node (lf 62126769446957) (lf 17046757502) (lf 62126769446957) (lf 62126769446957)) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3244337) (lf 1302559) (lf 1302559)) (node (lf 8120639543) (lf 139650191573046) (lf 8120639543) (lf 8120639543)) (lf 13758980293) (lf 132506789404841))) (node (node (node (lf 40134926082057) (lf 141303419363561) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540203047) (lf 3424613) (lf 56628540203047) (lf 56628540203047)) (lf 35738356244511) (lf 122610110881991)) (node (node (lf 3422773267) (lf 140754603065566) (lf 3422773267) (lf 3422773267)) (node (lf 3288703019) (lf 13422862408) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 69825364418639)) (node (node (lf 6789122479188201341064) (lf 3358995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855234388183685070992) (lf 14630920282) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 1603340847951921220)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (node (lf 66524279021593) (lf 131954281152576) (lf 66524279021593) (lf 66524279021593)) (lf 6375989323) (lf 16040681643))) (node (node (node (lf 630829) (lf 9445818463007429755056) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 3408241) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96114251527134608588390430) (lf 136904298930329)) (node (node (lf 86321931657363) (lf 141304224751857) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 17046741118) (lf 12684992677) (lf 12684992677)) (lf 13356277955) (lf 140202699612319)) (node (node (lf 102815008792731) (lf 3244315) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094107685) (lf 105563317338136) (lf 4094107685) (lf 4094107685)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 87046201075363972919820304) (lf 3424579) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638710399003) (lf 136353804124246) (lf 34638710399003) (lf 34638710399003)) (lf 1712209) (lf 16175177933)))) (node (node (node (node (lf 1335429) (lf 16175194287) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 3211601) (lf 6644097059) (lf 6644097059)) (node (lf 4362575931) (lf 139654083887216) (lf 4362575931) (lf 4362575931)) (lf 132506252353737)) (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289447) (lf 3506557) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548574) (lf 122060489179290)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 14630838362) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 141302345490641)) (node (node (lf 10478020867438799962132) (lf 3424553) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11437260579116744491030) (lf 138549740404776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14698537163) (lf 8121098345))) (node (node (node (lf 1351813) (lf 62129856946225) (lf 1351813) (lf 1351813)) (node (lf 774711505958748292) (lf 3440987) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557187757) (lf 22817685524)) (node (node (lf 1187977) (lf 1153060608667254972) (lf 1187977) (lf 1187977)) (node (lf 1342104577880981547) (lf 1187973) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115691421873) (lf 69825498701915)) (node (node (lf 10330428896601853558792) (lf 3178765) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91882494649641645491191824) (lf 11275477032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118211393151171) (lf 811075)) (node (node (lf 6375612447) (lf 3424565) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 119859250413626) (lf 31339772715033) (lf 31339772715033)) (lf 14832771277) (lf 136905372803273))) (node (node (node (lf 110512261243017) (lf 141303419347177) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 3359079) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956087) (lf 122060287959190)) (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 14630821978) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 123710025195727)) (node (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 417827) (lf 15436226662) (lf 417827) (lf 417827)) (lf 12101532526851584983048) (lf 1603340847951675428)) (node (node (lf 14966841503) (lf 3178813) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184567) (lf 117661166649416) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 15839346858))) (node (node (node (lf 1679505) (lf 203416228479026) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 3506545) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405471) (lf 1117015867454570648)) (node (node (lf 30238247673875) (lf 141304224686273) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 120409073885339) (lf 3211553) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172407341076) (lf 123155503644696) (lf 11363464596172407341076) (lf 11363464596172407341076)) (lf 8560262142083443769540) (lf 130857454854310)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (node (lf 94902964506261946789871642) (lf 126458467762266) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 53331750395977) (lf 139104396091597)))) (node (node (node (node (lf 1597575) (lf 140203907735759) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 3424597) (lf 11208532131) (lf 11208532131)) (lf 4094124061) (lf 8855446076609906933904)) (node (node (lf 1302663) (lf 25502392428) (lf 1302663) (lf 1302663)) (node (lf 101716705222793) (lf 3408255) (lf 101716705222793) (lf 101716705222793)) (lf 1581121) (lf 139103053766861)) (node (node (lf 118209782210711) (lf 3326211) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 15436144742) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 141302345474257)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (node (lf 104465954168982) (lf 109963377180726) (lf 104465954168982) (lf 104465954168982)) (lf 5436448843) (lf 8121032745))) (node (node (node (lf 188423) (lf 13577312605488510992432) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 3375457) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 1761367)) (node (node (lf 1204243) (lf 210015244632126) (lf 1204243) (lf 1204243)) (node (lf 11611234467) (lf 11275378728) (lf 11611234467) (lf 11611234467)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 101715631349911) (lf 3293453) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 12483436602) (lf 106114751783081) (lf 106114751783081)) (lf 7896134315035445444742) (lf 7047241797)) (node (node (lf 4228112407) (lf 3359031) (lf 4228112407) (lf 4228112407)) (node (lf 4362543129) (lf 136351925076026) (lf 4362543129) (lf 4362543129)) (lf 15906611405) (lf 1117024664621465800))) (node (node (node (lf 237585) (lf 141303419314385) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (lf 34638576148511) (lf 123709622509769)) (node (node (lf 1677893651) (lf 141304359002337) (lf 1677893651) (lf 1677893651)) (node (lf 7315365933) (lf 15436128358) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 32437539397651) (lf 3375385) (lf 32437539397651) (lf 32437539397651)) (node (lf 3691405331) (lf 16644186232) (lf 3691405331) (lf 3691405331)) (lf 110514274869385) (lf 61029808365607)) (node (node (lf 53328528793625) (lf 3350935) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288604825) (lf 131954818023496) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831) (lf 7584194637))) (node (node (node (lf 1417373) (lf 991336) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 3473779) (lf 31338833158153) (lf 31338833158153)) (lf 140200686117047) (lf 52232909905947)) (node (node (lf 47832447000599) (lf 141303956119745) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 11275395112) (lf 7449485359) (lf 7449485359)) (lf 5167947843) (lf 9371950412022486253726)) (node (node (lf 120409073868947) (lf 3359011) (lf 120409073868947) (lf 120409073868947)) (node (lf 1387141673934684180) (lf 138548666662936) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 8560262142083443769480) (lf 130857387475110)) (node (node (lf 123708011454617) (lf 3424585) (lf 123708011454617) (lf 123708011454617)) (node (lf 11584825526706189451290) (lf 139652607492186) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 101553310987325458780586000) (lf 69826572574823))))))
set_option maxRecDepth 524288 in
private def p2178986 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ca688c92314b134363308d0c9a1f1ac432b4d0d8dbe195a685caed1a1311fc1cf4cc78dd61972033c88315c9000e07a8067000603fc5608abd047e331c683c1311105340640988ce998f2b944dec3db0741263e2cc8696923724ac4de400380ce08fc09881b901ea0194001800115523404560810b12ae256c489891b12da263c0b3825106aa0c1c180888315ca33744d9892d139e331c1fc841715913406098838b1a0134161f08d0386960aaa680c031005e00b467fc37d137633f64948a230c7933ee4d98cf9925a2a6c45f4cf78882021267ac929144533ce4918a4d0ea533c631c8cef94a229d45104ced86fa33ae5118ce9949226ea673c9fd19cb2a4450e4ce38ffe156c45f8ce1931a27ea661cc931371263654e8a9a89531ba432e43f3934a05a21bbc51d0ec109ee39a875280cf08fc09881b901ea019c1bb827b07e603fc560898d15ca330c2544cdf86fa33564dd8ccd9252288c31c4cc38b8608fc0328ab1005e00b40008aa919862b140b3896d07420e9448983d7089212244a28ac915da025c18488bf153624b44d9838108563322661ccdd06aa26cc49689cf198e2b2420b8cc307f1331e1eb83a08953337c2548ac9158a105c66e89b51246278c2568cc388920e924c6c781047e1e943c98ae1198a2b7248bca8513190fce1bb8067047e04c40dc8065156200045548ad107e62b94661810b12ae25644ad8913122e246c4b68947131e059c1aa8cdd136624b44e78cc7012e0c1c1fc8421199321e45744cc780062aa404a878904a9330e11f83f315ca1e041248add19862b343d38ae1198b20443bb43f38f26335456e437780ce08fc09881b901ea0194558802f005600045548cc501fe2b046668ae506ee0a3c4c98995125a248c54d89b519ba2b140b384a912da0e942e18913089212244a28aed012e0c2445f4377847e2b0466482fb00ca2ac40008aa907e6025c4a2891312da059c1aa8cc706ee0fe466bc92d139d0fce2e184a907e62b12254ccd707490fce2e18cdf159212a4253835506ee2a741f94cdf95662aac1eb83a308fa11ec0554cd795662aac2438485015533160338131037203d4032802f005600045548cc51582042c4ab89591226245c4b6894702ce22145728cdd136a248c4ca8cd7051d33761aa8cdb805e00b41be4cd7847e0d545588aa905f6025c6638377125a0fcc664c449094e0e8c1eb8ac8998f0c8c0ed8415095210845648ae907ae23cc26c43f38646076c4e78a9b07f210542548ac907ae0fcc26c4cc595a208fc09881b9156200c4015800515520e2c124824515ba33345728cc3159a0fd449189fd19890fd6017802d136a0df21f9c8e711fa2bb45708805117d0ace4948a0280cf0c0466380670f1206e415983f307ea04c4017802d00560a3c66489949997148c32185d70ec1019e66381b90602019c0018aa91996335a66cca2b150e2a82665cadd047e04c407f8ad1199633545728cc30f422b3266ac7810f522b34668c5350ef5332e5688add156200c4017802b000a2aa4147899b1252280c6658acd198b33142ab80970a52251c4fbca8513ed332e6618cd0998f06e418082b307e60fd4098806700ca2ac400180011552331c0b48ccb19aa2b4466c8377125a289c66d8cd3812e334c4a24cdb8c521b14291864286ef00bc01689b306ed3366180806700062aa466bc25519a6262a66ac30100ce000c0008aa90c7e042c4ab8cd39226268415a4ccb83720c0413d823f026203fc1248ccb19a3221c5724ccf8c4618e2666c131110d332e5688add05660fcc1fa8ab1006200bc016802b000a2aa46618acd199a025c4a3891713ee14a46658556999b00bc0168cc5199727f4664c923136a0dda662c03100563312663c30100ce000c4d2c9711236269415a4cc58aae171c2ad4cc38a6a1ec43bd42b380ce0194001800102ce0acc660c971197f299c4d24cbd86aa10841bc4cbb86a60eac124837d0ece32e64d98cb7953a295a65ac5070ea532ce39a8750995717a46554cb185921f62657c25b0f661dea656c8110fb132ae19080aa9953238c4674ca78b661a52652c28714ae2a744c94ca3903e328646e88ce993f04140818c3c993b03ac5bb4c9b938a297653a8a5c993305bc2064c9782fe1a4264ac4770819324e4938a50992308c45c74c8f81fe0e42646c249071d322e0758c898c8e18dc643cc75144d32162df87d0990722ac46748cd919a1032640c923136a0dea63fc8dd18fb204c4684c7b9226039463cc911002531de4918a1d0c6d31d64968a1a98af004c1198c5698e71a7c0424c718916104a637c43f18a131b63e987d905e616cc0424c6b863a0892634c879180d319e46d88d298cb2514631c0711273244c49c4c61921e0394486c90d0025317e2cc87d698bb039462dc0ed18b3004c62bc071121a2a2449b4c55953a26fa629c92d0a3e295c3b04c518fea1fcc0424c4f8b2e3136376868e9897118445f4c498fba311e21588a0988b14d432a4c438a0e2f6a620c59309e930fe45588d2987b09341278c3b8026025c4888a8b128930e64a28096986f24945494c3589e21f42619c87f11061e2c1da8bce9863045c32c4c2f8f162202616c53504c21dea615c797110130a61da8882984f1e2c43f4c25973a308e1e58b8298430ebc1e08b9c983f307c60687831825307e3c287971815) (ReplayFast.packedGroup 6 0x35f444d8ac110f21e041a98ae906fa26e44938a511b4336843ab87dd15c137160008ab907c633245644d9795ca36a4664cd971991370e35e8dbe9b2f10ac6cb4dc1953a292a6cbc02f005a365a6dfc457118136f635e80651b7733643214db9950e28aa6dbcc870c8536d654e8a269b6731d445e4d518cde354456c4db186620a3a6d7ccb7149536863c087ab04f62b726b3c1db02ad34f604b846b13b7252453389da947b147c3b049d78fb6273e15787d2800300046b349b592aa2a244ba494d8b92275a492ca3d1243025c490894c800303d4000892501fe2b0469e83a7077e2b246c48ac5136a24b44e78da09b5b11240324da190f20d541cf8ae90892367e21083fa9b37295c54e89fa9a7b249407f80f51a79337e3108cde9a8318a435986829a7b2b0469e8ac907ae36246a08ac49a7734ec66d4d3d805e00b469e4d7788920e7a68dc923143a18e2492cad101ea24946bb8665159a347c51083ad0786249c5608abd14a2346c56e878704f535de1d38d7d075a2b026bacd770c7935b650e8a911481338e018802b0bfa1e346714d219aea27fa492cad1124a34843308ad9005e00b40158da1159221e44498d1f15d228745118923125225844dd813b19b60e0465e81db082a0d4c56284d308e62b02690cad101ea00bc0168d6d1592366c56083531a4135b607a8ad1005e00b46d08ad910f235b45748a23085624a44dd83809aab13bc2a04925806200b46aa8ac911e623f4574892515c13556018802d0056355457688e51b3d35566aa844901ea115c5608dab911a0e7a6aacd551b532b2447988fd15d2369e5708031005a249631e8a1f124a36965498da38fba227a6aacad1006200b40158d550cc2367e6cf8ad89aab00b40158d5515da239446d8ad915d207a409d8963124a27946ab4d5595a203d46d08ad91ada355450d4da1806200b40158d9f83d204ec4b08923143a18f26cec17f08252676495899c9b370f5c6be4d99901222f24cbca87132d365e1c08d959a5e228a6c9c5350cb100060008d679b062b9213dc031005e09ea692c78510fd0e263fb886e800b1fdc6b34003879a220a000c003000a03fc56080f5000211241c48d25159134be61b89b6871311240ad83bf071210541f78d2e9b2335cc69c4d8f986e287a000c0f50372000c00280ff158200041d383bf1592362456289b5125a29e41e18355157a0e84130862115ba1cd443b4d8d8ffe362e39a87609b0b1cd43b349b5943634e21f8c7350ffe1e0c3b1400182b600b4015813b12c2248c4da8389082a00046c28aec800300ac016813b0712258449189b5005e000456483d71b122b141f8837c9b1311cc1cf4d8784c21dda6c2cab1158a0fc466d4ab189121032000c02b005a04ec4af892d1536258c49289e5000212ca032c6bd118100060328ab100022aa446088bf0d9e1b1c17f8944800b00146c1c3c7110536063788d0b905a233a66ec5350ee925b645e8707931a28fa1c4c02f005a00ac09d838100d3341c4b0400595ca01940dc800115520e241c1810b12ae244c4b6816902ce2824568800301ea00c40168cdd074e0efc5648d7d0cc22b64311863d143628744968923146629046858069000a1adc34087071aff17142c24d7d95662aac6bdc6570cb20e841cf81d70bce35e618e80aa9aef287c3878d75924a290a6b9ca23114624a454b4c7598ea2a6a66ec02d005604ec4b08923136a33721fac5150ec10e2e68389e28713000c560838b070a0e241fa4d718e1a275e2e588bc87eb00b401583f4886b275c21a4d07952226d21c5c003005a00ac683838707160fd609d896112460fd26b7c65f0cad35b66678ad51ad71b5432b4d6993fa29365488a4c9acf1fe40424d6598aa264a683c0031a0d358e1dd888292cf29244b34d07875a00c4016802b0276257c4b0892d124626fc50e8d069ac31ffc45f4d5f8dbe234a6aec5350cb5356e20a840c9ab326fc54e89e09aaf10ac257496b951225aa6aac92d1536343c4604d5383ae126a6a6c8c10bae22fa6a5c6e90d21341e1c788750c71251604b8169128a04c6545896c800706e407a8131000603fc6838ac91582352c56c8d4d089211fc5768d518d7a230454d892d1436347a6a7c7dd0f0632ca6a2cd45136535365648ac1110634945724d4b80ca2ac4000870103de25d4487896b02ce3506017802d06aa35026a4c6430baa22f26a3c805117935164968a9b1181350e1a584d69a8334ec1be4d3f87b60e7a683c003026200bc0168d0715ca34f643c8ae91a7610ac1c04d3b937624a45118d39806200b46964d378dc634ca69ac60f10d534ce41488ce9a631e944424d2f881a2b12696c6210c7134ae20d88a29a5326e41458999924e2662693c87713662a7453c4d238dce34362cb869680cf10ec20640038006112407a80671a1a2b246918ac11a4b0f5c1cf4d23826200bc01683891a430df44dd89291446347e018802d0c79343656880f503d22b6468f8d0d15d9347e0dc806500022aa4228845702ce042c4b68a8b12ad347635888bc9a3320644684d1587a60e7a033c13100cd2a3e5488a8e8007000c09881b900ca00045548d150216255c489896d02ce34640b44d1b87b6345a68cc02f005a0d541be89bb1252288c6674d0987ae342268bc2610741333e018802d199d3456017802d06a60df41c78d1398aa)) (q (ReplayFast.packedGroup 6 0x1c463888edd1dd22d6a775c2310ea53ba6771878110f23b9e43f8b5e9dc71fb405e80bb1dc620444378b5711de3b966928b5e9dc702f405d886d115e21a2770c0bd017623bc76fc7ab10d93b7638888791db72d7c76cc79710fd3b5e3fe88bc9dab1f6c3a74ed3996e286a768c53516ad3b3e05e80b70a6a1ec4332857e9d9b03ac1be4ecb84921d8a764c5fd0e09344612488770ec6344453d4ec788ae36fc762c38f1d872a844e1ca8713853b065508ebf950e296a75ec23106f2330c65a4ebb954a33d431a4eb9875e220a75bc11707aa055a75ac7fd0fa13ace08b81568e231c4403b80730d5e1b543564711813a026475987110df93ace03b80731d621abc36c86ac9d6321e445588b116be3896712887e9afb14546be4eaf945e3aa652489c6925b28a45488a7a9253092459b492392462872389c6210a3e141c3218c870c691c463888713125224b45af8ea9168524b65a5892916be1c4c358892d1d5b2ccc755c87f11061e041e78b371cde388e6928b56944f02ec05c83a70776388a496c621017a02e405b815702a20f7c1d380dd166e39cc50d892d144e190c44285150f021ea47454ea9817202dc0018b331cae055a494cb4b016e1c4c05c892902ae2ccc31086b100ee01cc43c86af0d5a03ac36c8e7316ce286c4968a2715363a3459d839f08922302751c415114524a63898b4b0d6202e405b83a71d462ccc0a883e507c6037459b8b4312523a82753c37d125326ec4948a231ce53a966db8e729d470e9c31080eb1ce6286c511892d1252289c4dd8e8d16760f5c1ed8b43166e3a8643c8b63085608c41c04db1846236c274fc5150af13a6e07f81e90c8e3a56513892d147e1c22644c1e90e111c4e358807700e61c4c3578c89191721e45af4c89969603d431080bd017202dc644864701ba289c4968a1b01d618d46e68b3309ee2d0c0ac83df074e3a52389c0f516961ac405c80b70e262d7c64480dd01d62ccc72b81588e271ac438980f51696188474d8c8b16653a6e05c80b700e62adc74d810f07ba03c40ac4e9b81ea2d2c31080b9016e026457b8b3b024e0d4c06a8159074e0f941f18b3716863a6c4e38e9d925228bc3234e9b87260e44124844908ae2d5c5b38e999046234274bc507168d3a564428b370f021ea4749c581168d32263108c889d23321c3234e8f90da2d6a746c0ff0c8d3a2e2bf8b469d13286c07f892d144e191a743ce7706f53a163f6886a9d070cc441f4e818cd62d1c73fc5070c6939f631086349cf71ff43b04e79817602dc1ed8e0a9cef36d44d94e758ffa233a739c6210c6d39c60ef870c9cdf02ec05b83a7077638da736c785110939ae133877e9cd3099c3bd49e9817602dc3c0879f055a2cda495c92b13d1399e35e88bc9ccb188431b8e639b1e2292730c35b0721397e4528c37986e293a72ec5fd1079396e2fe88469cb302ec05b83db0559395e1d388829cab14143a74e5381fe394622583909c9f18943138c589c9b26fc54e895e9c9719242a7813692232a2c4884c7983ca04d2489c9130a0231e2632cc65012d392616d82d50969391e6cd85529c8b0d4c1c84e43817602e41e083af1c462d0a720c0e706f534b60758d2c9c7f105c2574e3d8f6a1dd271dc261074924de49b80709c4b02f405d87810f2e389271cc6b10e5d38de1558261167538d63108e3381d618da718c7b5079e2cda717c5070e9d38b6224840a9c5733c43a7490f89ee15ea486c90f121938a628f86429c47388c59d4e27874e105426c8b429c4b21bc5ad4e2388fe135a710c42b1145387e075837a9c3b141c3a78e1b99de18d270cc097101a252c51d8a68940f2a245034e1789e216bc2884e158e6a20446064e1391462a344968a9b189538461be837f074e383e20a84d89c1b0f4c705c261055533de2218cf69c132074703c2650eed38161e9839c9c0707f4352872c9c03233c4698483195537fe3d3878f17c214d46064da98a7a36a26fecdfb17b619845eb4dfb8cca19ac5f44df98b7614426fbc81d10d937d605c80bd16962d4c33087309be71e0c5f54df18f422f926f7c3c3009e04ea6f6cdeb17ba1e845c84deb8f0e1e245c44de98d6e2fea6f3c6970d1e197406c86a10301379632b85610cb9378e0e381d309a931ce3508c729bc317942ec886c91af120441088d69bbf207c306886c9bbb11fc4694ddb87be37660ff81569baf19b43984dd58a661dd26e9c8110ee937463d687769b9f0d2c2684dcd8782220a6e5c86f062a2192491c92314821c226e4c2590741280653a8a009b8f1b74298865a9b53206c3ba4da7847e1dfa6d0c5150efd364611f838e9aa311840324d3b85fe12ca664c23f0eed249e5728cc91a76249a528c23f0741249e6a88da114a2249c5108d1e9afb24b451386429aa30e9c44d887915d2369c0008ab90cd22b446be8ac9074e03d46c8841508422b146c48ac1070a0eac6a88abd15da0d2c23c84d09a7733245728d3b1b51365e6bd889e9a770e9c1d48ac11a762b4443c8ae91afb10ac6c84d7b931a2a3269dc001157203d45598aab0cd235ea664cae51b2e000455c8d7d15a234ec6648dc71591368643c8ae90f0200c40178da09b8f03d4017802d10f234e45748a23125226ec1be8cbd06a62b146c48ac09a770f7456083531a7537164098ca89afb000455c80f5006200bc01686691b8a) (ReplayFast.packedGroup 6 0x3f562f785789fa71f744504f038fba3f3252bcf0314ad3f463de889a9f9f240430b886c9f9b20fc7e5c8a11f932a3c5374fc78826102c0ce8c6c93e72a244f94fc584c20e7252dca8714b61d8a7e1c79b1d053f061ad846107f53efe62588bf1f7b11445ce449784ce0e9224ac497014a12523c8c79110fd3eee5498a431146064c3844fb988d23ede36888c09f6b3c146254fb381fe19227d8c7691f5f296c5438aa1117d3eb65c78c0318122ee4198845109593eae2438caa8d4b1a8c352808485370a7414d85809f531aec38685c70c853e9e23e8113073d3e962dc86189c3b1cd470e4fa387620d6c7d0c44b071d29ee53d88769f3f152c3824f9d8a0e2f626b4cd690aad3dfe1248f7f0ec135e60248d789f37208424588d09f330d04410886c9f2f2ecc5db8e7f8c4639fa7cac49111a53e4e1aa835317353e4624886f311a53e3e1188f6d1b813e3659380aa9f17074c32e49439512250a7b6ccc306f136be3b08daf0e9d24b643b892d0c853ac63598f589d2720645ad4e6f91b2233c23c890a943f2d5c7588b63143a2d7c3d18f6d16a6188443f87810f2e1e743cf8b5b168e2cdc7a9889f15262a1c50f8635110613dc7378e930cda2cca7b6ceb11ed93e2604b81071292299c4ad4f8786aa0de27c2c63519de1d4a7c1c48907493e067ab86429eff326c1c74f7d8f06141c2a98f7999ce18d2747c8db119d3a2e2108e8195262292674c331108d314e3c1874e943b1e8c50e8b570e2202f405b807300ee21e45b186af18a62d9c674871d111223ec5ad87831dc6145428f8e8a99d3314c5b38735017a02ec05c8731111e19bc3358b33168e03ac28f87871ce6286c54e8a570ec236343fe8e8e98a71cd431080bd0172239439888cf0cd63a043fe8813168e286c5ad879918a528760398077143a21e43574a1d943a02f405b8ab700ee33a45a3866b0afe1604297851099d31e8c674869b16c6188450e863f017a02ec03a8af7013a01dc2a48f7910222d6c7bac7dd1ee93dee5438a1e9ef31dd429f85990fa21fec47d886c943b1e8c3d587b116b62d1c50e8b631eef1f743108f758a0e18d47b9ca1f150e3dc6549889e9edb01dc03987010d5d28763d88b470f561e8c67487110d362d4c31085070c6a28745488a411eda3dbe46d8f329edb2d6c5b386bd1d913dae677874e9ecb1e6444f8df5986e1d42527ca87149d1e8e3d18b5f10f237d24b1ca8712c53aa67b28aa294073aa45014df59bea1e8c5af8b4b00e601dc33086ae9beb1c445a587a316be195c07a8df516762d8c05e80b900e601dc357873111ca23fc5b38b431ed3115c7b1c3531c420ea47b34df596c62d2c3d18b5f0e223d8c38086611bea3bcc47f8b331686222421580eb077e38845498a87136e0e0475082271cb22cda775c7350f123baa771c7dd1b1a3c2c44f49ff950e27fa3d1cb4b00e601dc7718f6910fe1abc3c08711017a02ec05c80b70f461cc432f8663168e2ccc3c887a900062d5c59b8e0d16851e8e3d18b5b0e221c7448086571686045c0018b329ed3220c7b48b3b0e2202f405c807300ee0eec3578b330cc61cc27b4cb3b11061e8c5ad807300ee0ed4357890116853d9e54989c3072127264f589c89ecb29743b04ee396961e8c5ad887f0f023b8a7b1c07300ee1aba7b0c44909a91e8e3d18ead0cce3bb45a34e2f8e6a1f747174e7b9cf61f427afc7fd0fa53cc6283863c9da30f7c2674e3781b210323d1c87f0f463b445a34ce98e2202f405c807300ee33a435486ad0e6223d479888f916b62d7c71b8b429ebb237440c88ce9eb7147c7acc6430ec23d5e52e8a2c92531e043dc89289d0b02f405d8e849eab1e0c6c68ec111813d4e05e80bb0fb63d4640888689e9f096c3bb4f4d8ffa22fa7a5c44907393b4605e80b70f021e2c768857e9c6f02ec05b887f11061e043c587a5074e0ed45ab8e37166d3d2655188451e8b29d45394f3191e21cc2494c9290ec5390e2fe855299d31c4479887010e3a390c5a58df50cbe198c5af8b4716660f1c7a24a23944633a41bd4f4788a222fa7a2c79d110d390e03980771c862d7c43c86ac9e871ffc28f8f419b7622f279fc0ff07663a3422b8f359d5e0e42721cb4f1e621c7479a86c716ce390c4414f3d8722327c1c74947928e025a79dc81311a93cd679a88829e7316842c24f359e6a2d9c798871d169e0f1c599866d168e0e9c31480bb01723ce45438aa11182112426b83c116853ce650f8a2b0c6a190c79bc54d10fd3cd67988f351105289e5138b429e6b1c74721c3a71c853cce41188ce9e6301cc03b86a89e5f23746804e858ffa3a12796c78110fd3cae3fe886a8e0f1c1c3844f29879e39bc59b4f278f222d5a792c8e11bb9291e5248a469e470b242094f218fba1d3a78fc6970f9e104a78ec81312153c6e47380bb017211fc78cc3d709ad3c5678a8b369e2f10844514f159c1a2d5a786c0bd01763c32789c48911a13c466da8a3e9e1f1f6c409886a9e1b204c4364f0b996e2a32784c8a304623c1e54c891b06f13c1641e8a9b95363c0e54e8a6c9e0320c43e84eff9af6228a77ec89f1af622f2749c0bd016e1e043ce8e929df711cc59f4ef988563bde38488a31deb2a3c5204ef3817202dc08b8ef187ba055a777c7b3166d3bb63d1887e9dd30d4c1bc4edd907e1ff44684dc1846232ca4dfcdc1137d))) (q (q (ReplayFast.packedGroup 6 0x3e3e051809f0df9363642788570fa12cbe0ea812296570754093405d816e0172593c021062e0b2c03a801a96472dd407f8ba2963f04741cf4b1b869e0bb458bc2e10fa52c4e21087dd160634bc4504b0f81020602585c04b00921dfa320c64107252c1e3e88ab70ff508de1108236960708c465e4aff8f062e4257dc355077a2bde118837895eb112c1d884ac95af166427a4ab78fa20b9c3ec4aaf83d20f2425a423785c608da555c35b08960ec4124838f153b35642564a91845e32ca545c7891f1d2a263c18d8c804f2b8c0134a8395a62a0a540cacb150129fe5618a7e94fb2bac53e4a7b95b629ea53ccae714f129d65778a7494cf2b3c5334a499576292251dcadf147528e655f8a38946b2b1c51a4a3395ae28ca033c47300cd02ae55b80aa945f2adc5174a13956a284a022c033008900ee556803a93bf00a44ef4a87806e3fda542c30f20a10176019805c80b300cc02c405b8066016a029c0af00a50146057805080ab02bc02a4053807a014a028c03d00a1015601e805481572abc055401f803e02aa00ec01d0155006e00d80aa804f2c8c0134a839626009a540cb0b004d29fe581802694fb2cac0134a7b9636009a53ccb27004d29d6597802694cf2c3c0134a4995f6009a51dcb1f004d28e657f8026946b2c1c0134a33962e009a517caf7004d284e57a802681430284013409f813e009a025c04b004d01260248026808b0114013403b8076009a4efcaab004d028e0518026808f011c013407193be01c2009c9df0025025e51d8096923b28ec48e497d947625f24aeca3b12b924d651d8934927b299c49e491f94ce247a48cca67123128365338a0c922b2a1448a4959950a2562499ca85126528265458a0893432a2c4d049d9951227624cfca89133d2626544898892ab2a244aa4987950e261a4bfca8712fd2546543895094232a4453d44ed952213b24a9ca9112a5034e54880d293e32a4451a49d1952227424c2ca9d1309252e54e894a92832a744a049eb953a28ca4a7c9eb129d25264f5894893ab27ac4ea496993d625a22d5ca490b5525ce524897293df292451c49ed949228ba186ca750619087653a821c90ef2a0c43b49a9950221da4c3ca7d10ed261653c8876930729fc43b45ab942616aa4c0ca110b5513b64f684ec92ff27bc276497393e213b2186c9a9061908764c2821c92a7260410e4951930608724a7c9870439252e4bf821c832f25cc0cb40d392a2034a4a4c95301a525064a780d2812f252c04b493d9292025a038c94100e124ee49d8070923f24f40384013923e004a48ec91d0025246648c8012922b24540094ee38f063b8a236c7ff08d93af63d08ebc9ecb1f747b24daf8e6a36ba70ec7871c39327e01f8c9e987b010461e505991063012717c78d1c5d415e1e388849d430ef47504e01809638027fdc3e51ff53eae0258faa9fdb0f947f6505587aa3e9a6e0c7891b81235e47588d69bff1e946ff4e0391f2380a084c03f02110cde0598336866b02cc19a433981660ce20f5c0b103d507be05881ee83db02c40f6433381660cca085c03f0215041e01f810684a7010412942518082094212ac04104a9149602185248a53010c29445278086149a2ffc0b50bfd014e015805280a300ac0284603816a180a300c0b50c01015601580549fef0b8c7fb5051817641427d2c0bd1f493bce3348ef29aab012c6aa4e798f6639e26fcc0391bf1187e05e861e8a8f012c2a3453f809614fa2a1c04b0a85151602585448a83012c2a0450f8072143a02ec04500b9186605e86188c3b02f430e461b817a186a078c03501e10d3e05d834e869b02ec1a6420181720802103c0b9040d0166022805880b7011402d42038172080a655c04b1955048602381208247011c0914125808e0492137c04904dd09ae024826a824f011c09340f3806a03ca1a8c0bb06a108f601b823c840b02e41024271809209c2136c04904d9144601c85108a1b00e428645138072144a11dc037047508e601b8238846f00dc11b4fdd81723f727fcc0351ff1385e01c8e16a0a7198432a505185c20d42827c1e9077e12ba826c1ab0d5e412e0418446a093015c0ab50478a7a1dfa822c72f0e5207fc33c50438b2e1f42820c1f909b140fe2f585dd10d940f643385df10dd40ee3ce887ea073165c34750378b2e20943e850358b2e17b2819c3ad191d40c602b8158a05f1f3434a502d86f226de54389b6a05706642695029a0323862813c1d10819409630a872ea0471fbc3f88084a0430b0420549439286025a80fc6d911a5407635888d2a03710cc451501986160c241c7501788d2405636188c0927f01c451d893ea0271b1c808c6290c85403e438874e8e4b1c94437500d90ce16e44364a7394e629d4522500b8396135a804c35301fe0eb41c98eaf0c95401e5478a28a00b3f2c41e500383fa1352800c6d50ca93ffe29a8e3c922324440094939866601c449c89ac9ffb0b1c2054a2b950e28ac3234ffb8f7a19c444d4ff981ae066c0784ff7844208ea7fac057029d3fce41187769fe3088c2054fef8a2a1dd27f6c0570ce2055a7f5c393044e08fc1524fe9904623627f3c7fd0ee9276e126873d0ec511b64008803012e276c2364fe58f7a3f8e332889a9fc30b242054fdf8dd223627eac5151fa93f760e2819904053f6e0ed870c9fb306642064fd789ee) (ReplayFast.packedGroup 6 0x1adc43c8b950aa21adc4608451170e11243118e57213d15465508aa51ef6291c31b863510fe220c6c187050e1203742a883a721262da40ed8b890cce44a608b8152a24f03ac5b451258c622452891c3cb110144863cf8880a23f1d4c61c85a918c544763f5807114c9446e26e8528a2332d5458e8c64a22f179c82a86faa22b045c32b511383d61c3a888c247048630ea887c5f70e0944365ca90f11825442e19884aca2130f54883c117073d441620e9103845a0de2880c28f051a082c12a50ff8662211287ecd6d0c6943ee3ff90f992da3b2287bccd9117943d64958aa69d873fdc23083ab04923b0c84550f386b60ec41c750f186620ef425650ef88c20e42876ca1121d72a7c45e50e98bd214fa873ce8d175143962ed86189f2f1bd41f68f96a1c711942318c64a1c324544d182b4a1bf03d41cf50d582ca3162857c5fd0ab1423e05a80b10e193e5e84784491f2e42bc5c28bc110f243368488bbea1771cd44118bbaa15f42bc85d90cf21ba1acc86a50bba16a31a435990b2969f2d3c00f801b003a28ca857d0cd21aa437486783550c4242bc5ca90bb130a26a451f89ed13de1c246e688831b06191c34183af136942ee85790bb119d42be84890aea1bb2e3c86dd091180943664d98afa95570cc455550cda16a433485950d78e6a208c5fb50cd98d221f485790c4a1771cd44118b909f2f42347cb90bb20f223045508a9f1ef636e486790d50c52190c32389f1199e18dc3408635018213942d08507219943565f790911715433602190cca1a70d5450850cf971a42445fd4f97a11a2f0c5628b05176e2ed446090cf0c462a8467289f11b723e5c73e8e730d061a042a4850101da039486950bba11a42d4859887d2176230460490af173142ee1aa862115422a7c7bd8db9130e27c466786430d02173485b508fa11e234c84690bb17722f0c5628b05167a2edc5da8623219e33944f88f970c6a39cc34186810a92140407680e521a627b46da8aa5147e230445e8709036a174418590a302cd434e3218647219606e4508816706ae434648a896ea19f2ee45db8623167a2c145148a41153e190c32387050e12230445e85c703660c2c490893d13f228644b890d10d0628dc7bd8f970c6a433c2a485090ffe1802868c1b30192062c0b350cf976e188c7cb86350a92140429350cd8b9a432c50883612141432e39a8739217143262318f88a18f25644a350bba16642ec862c879172d430e7fb90c194222a7a85dd08d10fa42d463490af8c460d5485d8a291482190c32387050e12171c49381b3215e0eac1de83c3136a1a0c51b8f7b216e261a4dac1b302c205940f589b5020d42be05a85c7008608c431190c10e6e1ce485b8a1b144a27ac48d86830d023e1c0b081650b3e42ba85bc7390e6e1cd402186351ce6141c07290b6a18302d4118862306aa261c4d48877146e33d448d86830d0239cc57d8f8702c2167c075841d217f07ac85ec91f12f542ee311835519ca341c4f88a11199e18d47398afb0d061a0439a87370e72141c28480ed01d603940b190b90c8636d451f87050e121714506c1eb0b0a28344bd50b98086173485bc527002627e285ac87917e142ce43c8bfca1630d546728d0714220df47c387370e7203b4072841d121a24dc856c5090c6942862c289151415423e469908d20f242845728c05172a2c945fd8bbf18322fbc31183551a8a423c5508a9f154a3dec4c389f1148e42b4739508f977e35145e8835504622d745928b5f15ce2b94838908f074e0f545be8ea781d63a9a850d079211a395c850509d8e6e427283ccc1b20f221fa857c41d18b142868508ae515ce2d7c6028b95164a2d745fd8bbf18322fbc31183551a8a2f448478aa1153e2a947bd898713e2291c31b90ad8e6e1ce4341870901860634075890d02c642ae4ba81eaa11f35141aa86230462230445e846508c6423c1e190a9148629047bd8db9130e27c431b86430e6e1ce434180c30baa30ea854c6230e0a1c244a6893d12f607ac0c581910d0618dc853cf7b146d423e46090a7148629044db89f1211e3e1a853c8c108c611941aa87050e1225340ed8c3909a6282420a8cf71f0e16744d989eb130a1a0439b85849a8b11446a28afaa1434284852d0911709428e0988c38a143425c8488b8f172e2e2c5c683550c52427c5508f7b130e18d439f887ea13f2afc59b88bd0ffa21fc3c087971726427c5218f7b130e1cfc31a509f8e0a1c242f781db10ca134c2218004a13b1ce461d509b9412161284cc6290c8d425e441909587820f145c35093878a0ebc5c15091878a220a847c3ef0d052bee20b8afaa11b42348478bf50d8e2fa2847c6b70d7a2f9a846cc0917e61acc5ff508b86b60e3a844c2bb0fa9421e37886f3003d42162ee85e70afd420e5c3879b179d42061648fc6a0ff2b946028b2516ba304c5be87090e0a07940ef907d8bf617d4632507b83a2060a83cc79f173141de0e58202a0eb0c6c18f8224a0e709943bf507197562efc7fb8c1aa0df0b2481187d2a0db408c3e8506b8152178c3ec8ab7059541a63d68774a0cf179c2f184f4a0cb012c0238658824b0754092506396da3fdc5b550618bce151a82fc1210cb141467de9050a0bb11442308b9c9f7b23047fb8fbca0b707440c05051976236fc5cd4ff788c2230237cc0a50df91bd637c80a70de9)) (q (ReplayFast.packedGroup 6 0x99c32e86e7229d45fe4608aa11b723dec57283550c42191c4c38643233245fc04990b6a333188404a90b6a2ff2a844c387370e6a3dec5ae8b2516be2eac8bf917108f611f42e18f8ca32f3afc7bd8a4f022e465c8c78be0a32f199c6c98659181a14543c48d8a9b27199c6c9519596be2b9c35886bd226e2fbc23d847d022e197465583a12312462e136801d0446165c3ec518984ce14f48a7518796fa2d7c5738bab06aa0fb4224913722fe22f43fe9055073e0e7407a8117021e2fbc31086471452284439a8c0d04ce09a4023914f0b3241ac3e888b10d1d45fe5508db917562df489b910917de45ce31090df0c8d45c6490894713f2256408380e50a4e45262838638a26f1af48838bee843b21e48b9917111060872748c0af01660a3a10ec21d08921194230846317562d7c5738231230e462445e87fd1d2236644028c0d18261fb43e8859119ee22dc3508c7322920d2407983d509a13a461189187231222f45ae8b2515ca0d5433e8943128e256474889b9136626ec64989991b6a33d44b38a47226e188432190b7130944de66b8b5d164a30e4098809714d226444a38bab15ca0d545f7913722fe01ac20e918b0c4a189c0b4891523270ac41ff518b8c72261439c87350e7e0954406832d050d45fe4a18a15125e45ec8c5918f0e0a01b402986010f3620ec1474e9197562d74572835522ae44141be917f126e03940758bef0a12041c3108e911cf946265d58b5d164a2d7c5738ae506aa1ac436086bd012e2fbc4c8917f137226cc4dd8c931332335c67a896722122df48c582cd083a31cc348868f02b60ffc16782b105a637042c8825519ee0a1c45b879b2311462e075894712b245ec89a81e50c4e042c09a517f86aa0df489bc0eb226d08761189187118222fc03286b10d821b0c5af8ae706aa462c4d98cd7043a0b3420e8c7307f631e60ad8690843b462c4dc8c93137633d48c78be112ce26cc66b8c5517de2d745928ae506aa19f48c987db1b82303429a917f0caa197431b866701ea21c4312862716fa31e410e51938ffa2d745928ae506aa19f48bf863710e21894313821d083e46464e783f8843b45ec1828309043a46128bfcbef16ba2c9407280eb16fa431c333917ea31f141c3d0863510e232d28c5cbef0ffa2d745928ae506aa455c882837d01ca03ac5be918b132a27044fe90c71756045c32b865d0cce14545f085070f42154c2fb8c631872463617f8309050d462e5ae8b2515ca293485888710c661d4c3c087a10f122f8466e8c0ca3131fb4609518796ba2c945af8ae715ca0d545508a9f149e26dc858837d10e2188431980eb17de1d4c5be87810f361e843c48c1317c2461c6065185923224544b8894702d246128c3c6670a6a41a43bd86551b522074375801d229d46161828400a30718f48968509126d460620a815b07f545ee4a189370a1218f28b9c87922f645ca27ec62509fa18d28bdc87922e2114420b917b22422bec68389e30fda44328bdc35508a2105c827867d10f245c48ba88bf0ffa45ec35e86c10d861ac48c08f871366341c66b89e307f60fe425784ad02b6062c18280b106460cc4195888318262b945928b7d17de45f44358943175624dc34b81170b3a17646f28618a30321e41189170a2fb0d545928b5d22fa26cc62a8cd70722431c06483faa2fb0d548ab837b01ca2c945ae90c722fa2702863c3912032431c084517fa22a2eaa8bec9d107f625141fc517b8cfa45d4460917988a245ca8bbc94d0e0945d68a9917391062f428a9caa1136e44148ab8355154e24ac54f89d108a2105c8ad84ad07f60fe47c3837b064a454a8b8c883172945be07286389de72cec5998ef3169545b62838756a2d71ffc5e6516987c60f5c5b551678bf61c2a8b2d08f217e1c228b1c6650b01458641f883d064e41f2827c0eb209e0e2c1bd515f857e1f4a8aec6210c8d456e20b81e1095d45663108986a2af0d5420f915581da0dea8a9c0e5041a0fca851caa712562a7c4e88aa1136e0d54228841707f60fe41bd84ad018605a417c90a2a2a3072c26a514f803e006c024514d809e156a8a5c7df0bf620f288fc2310e6a3704405911ea29322c463987d10fa61a2c2cb859905c20aec15f8b0b0036378c06d4c6984621d5a4a2c305128915462a88c6921b9451e29a87ad1ba531a62a88c68a28b2754553514398021ffc60145518aa22e6460e913190f2424460d50b1846242c27cbc62306aa33b47198229045a286c67289eb130a290434186810e0a05840b284eb0b3e31622a8cf970aa2450c898510586aa44128a1d0910aa144e61be913390e218cc3a95131a2662ff460c86b7226223047fb844908a20fbc5d68bd316fe0f5c88351318d6e188c5748b2906aa2a8454f8aa51ef6261c4f88a47226144ce89991390d6e44ea8a0c7ff189544fe114822d1c9d259650089649a27344c57d513d8a2a2a2289cd139227721e45fd51399182114422483ed10f241c45e883ef226f44245be43ef8c460d541e180eb1c66286c51289eb12361a0c1f7837aa26b0f0c676c0eb19da38ca899c35515422a7c5528f7b13e2291c43c8ae5164a2fec31186b7130e44c6719912f8d061a040b08d7f82ca058c2758d450e7224440098977141e07ac385859f1afd44b63128627121944ae3a9863306f9427e7648b7a8aa30d545cb8b8d0c46) (q (ReplayFast.packedGroup 6 0xd548ab837b01ca05a286dcf17152626dc7bd83550842347c86d83c5164a2d7461c8131239a47760b480ed23b70dfc31b91d7845246a28e6c62701ca18da86dcf1715263dec68f8a97148e2a344c689b706aa10844418f8722ae44141bd8b2516ba08a407291b69fc70874230845121b63f8c5a98b8f174a2f2c8e683c316ee46848eb51d994ba260a8ebcbe90c422ddc5e58ba507ae08c41aa8f171526293c7bd8987231e1cd45ed8c0123ab19c43d8889aa3a71cd475e51d181d6472c1bd51cf8f6e226a8e6d1c3171d472e48d8a991e2d35263678d48a393175432151c58d9e36ec6cc4fe388a2118c230846508423c5c5498a8d152e3dec4db898d148e3f8c8e289cb95fa2af459a887d06aa45dc4a18c3913960f440758e3306fe471e11591a8a38b2bf455e8b3508c611941aa8f8722ae0dec072898d045608cc8db4fe39e2e2a5c5238a8d131a2a4c4db845108c611941aa842123860e9c1e18fe316de08c41bf80e515922c245a08f7b149e45dc61c918f238a2f128dac7e90fce31627f1d1c307860e9c78b8a97148e2a344c68a93136e3dec527845108c611941aa84211a3e45dc8da8b3115f2250c61c89750462463c1bf8b7101da03940f58d710e12261c35e913316e61e047f151b5951a263454b8a4722ee2a4c6dc89b71ef6293c231846108ca0d54118918f06fe03948da86bd0c42191c847803f219146d67798a93149e46d45888b4917ae30e48e2c6711ae2226c4c38781226546d65498a4f151a19a48d0889b16022ce43c091b51871470e78b8a93238326dc58151bf96222d248db50db88a2118c2308465089222741f690db171e2cd457e8b9517062e1c78b8a8d152e263452388831b060e9c5b485cb0d7a46ee8838b8aa1b746ec86d51bd856a0ffa8ddc45108c611842328449113a0fb478b8a8d152e263452391b9074e0f141e18b2516ba2f445d58b7d226e172e38488bd0e0a076c2e584d309ae250c1758975088a06240f55137889244da8dccf17152e291c546898d152626dc7bd846308ca0d542108f8722ae441466d837b045203944418b2516ba46de8d891778d8245da8d8c943236230e2074c0e9027546d68998912a367141c2ab51b1926e13f448851af8a6a19727edc5350efd244e6b889850ea60d844894d718e721cdc48845518d7a457210ec21d180e2e3c43c90da843b0d542a8821d172e30746b88b7f07863f6c5e98451233d3f6e1188fdaa35b38cc8d4c6250c4e24427edc0eb06aa0f0c33e8d8318323f6c1bd89bb12ce26cc4c68cd7137226645b08b2923520fec1fc8065118222fc0de830517e21ac43608c39026246b46f7813517c603d43328656a35b06f40f281690c4e44d28d5c0c9021546a61e18b6315d60fb42248461175a0f5c1ce839f047e03d409a81db09a6135c19182eb06220a1c22287890356067460786950d22099c0ea85e3229d46164dd8cf51372324c8c74fdb8462107420f841501d60f0c5748b6116520d541be89b9136626ec4cc898d19ea291c7ed8065118222fc5f886c30d821ff48bd880b100e0bfc1848c0f182a0a143d5804f19ba2f8a7edcae916c22ca4224846508c2118c5d6917b07ae1b044a68fdb09a544ae11182ca9ae32e5c5b18ae916520d5433e912b074e0eac1e283bd175a30645e98d71234241545f882310d7a18848c2806515422a7c4db8db9130e27441bf86470e721cdc1fd80ed01ca24540dc896f02d146163108b6315d22bac5b08b2906aa11242328463073a0e7c07a86471452341c508837f0e721cd439b80e51222303c8c28c38a19311948644d71972e44ac1e28c1907562eb41de8bd3074e2d8c5748b611652105420f841d06e246845f88d71234f019455091a59ef639ca8c2c26904ce170c8a74d718c421af4224846508c6134c1cf81db01ea191c51489ed1b6a33945528a3f1ae245ea895cb9706aa220c60c912b17a6114457d91319366341c4c6806511822fc435886690cae343c08b8baca2572e5c118913122563e1a898cb97110630641f183551366341c4c6913117e218848c28064a2630f8c5b18669226246846878baca2572e5c4418c1907c62d8c5748b6116520d54895918523462fc433491a1175a42c4687c9c1153e0e4446080f51a1d468e03290b1153d46861f186690ee2226a8c2cae916c22ca4224846122622eb45f8839f0d7a03d48588a290c8d44ae33e8b971106306420f83e316c62ba45b08b2906aa21c431086250c4e2fc4334889b0f0244c43b88bad230a292c4d9912aa30b315466b898d071e230445f901704821b048c24771a0aa045c32b8659073e0e84373877108f600741365131889211848838bac843b154410e9130a33f105c827519d8c422fca898d1311731466e5ea844b175d46665118e72a30f26145258750a2ff05a41fd421d90f208748bf8b9521260f1c5b49187231623045508db910fe34943c0879d0f2e2e445c48b93232a2e2c3108643232f14546e95195822e364a8c5c3c716d21ac435e8b8b022e195c333903b1711461e1e38b69074e0d54224839f073a03d408b810f17161af43108647145227b45088aa50e6a21fc45e8b910f021e743fe82670eea2e242978a38a2ff08741d3887907560f141de83c317a2461c5d58b7d046246544608aa116be2b9c8bf8bef022e44248cb847b08fa1ff41d0918b2312) (ReplayFast.packedGroup 6 0x9e43b451b78cba37fc8a5517986aa339468391cd220a0df411491b6939f0e0c10e9179172e2cd459b8abf15fa2e545b491df118222f4224846508c611443fe8b8707aa23dc5c98805128625d488389cf17163dec6dc8621239a432432351df96d21ac435e8b8b022e195c3338b891dda2e4c47b9096a2131af45c5844908a244245c35179843a45e414088bd0ffa2304228846308ca11241c1909118322b9c5af8b2516fa2f441ea88f7182620144a18975139e3dec6dc91cd2192441c8ae8bee939f0d544e98a430e1207ac0c4841f031631444e783fea2f308748bc88bf04ff09fc140d09116b909fe35e86b106aa477c4db89ff212230645be8bef022e195c32e86670a2a2f84912841f01da455c1bf83bd050209fc5e8855911ee17f46095225a3be26dc57d91df21221af45f78b7d0d62045c32b866717c2197428a8b2515ca30647bd91cd13fe1b04361867d06aa48945e88a4111ee274460988071bfe17f461c85530262140c0b48c63083a0fea8efc7fd0d620d544e991df083e42441fc83fb18320abc0ad8691115e1f4a8efd1df21222df28efca4313ca274c36086c30cfa0d549128417077a12b41fd832511062c9461c813102d2477c67591cca44b1af4912909117dd489636086c30d62045c32b8667212230645928bd117c223dc60988070bfa250c91251eba1222f448f58b7ca2f31af48488b7d17de112488383a707aa45e2889d07d222548964ba9112a44711942318c38a4431fa4548521f86b643ba90ec8c108c61194451889f0e0a45dc21185a718c9484e8498882a13b16b430c45cb883607a425745c598721f9c6314303a2ee250c90089750b4e444a10ec21d0606172c2e24a0d82561c222e2cb991e2e2a5c5238a8d13d62a4c7bd8bff18120d548e1862307560f141de83c3130e2ebc60d8b81243a1a04341816102c613ac38285c51419172e18183ed043a2274909909d171e2cd457e8b8d242e3c5c224846508c611445498a8d152e2e1c7bd898d148e1adc1d386231c66172a84ed213060608741d583c5078642749108ba5180a487c5bb5221a42e2e8c5fd8b75243f48748fb509da4260f0c1e283ab06060d5410e846508c6487c58c8ad916a22fd45d28c0516ee48743118f1715262a344c389eb131a1a0434188bd0ba2059484e521fa4260f0c1de83c507560e9c181821d08c6119422483ed113a486c78b8a93151a2a5c4f5898d148e487c35b88bd0d6e3dec23283550c46261c34086830ba213ac0b08a0d8c6a1c2438285a51419487e58a8b4d17462f245ba85cb243b1ac48f1908ca437118c232835517f62c945ae86230d6e3c5c5498a8d152e261c4f5898d148e1a0434188bd0ba213ac0b08921127a283c4bd858503d6167c385521386060d5410e842124362e3c59a8abd15fa2e3435b92171e2e11942318a93151a26dc4f5898d1f0e0dec45e862301ca261c34082112425486e8e1821ca433423c8bb87092157250c0c890aaa42f1adc8fb52159af623026f4cf17151a26344418de911812bc62c28a0f00e22bc400952138ba213ac61d41b9837203240b452118e6a1e243a9520f803a28e2906d1070dd61b9c23d8f8ca417007453c52098cd2343a903ca97148e1c22902c20d05a20ad2066c64b0c8603340835203818218b4323520198c645dc61c51ff869221ba000c02d0056000409b51fd822e05528f5c3d5226d47064dd8967026d46861148c589fc718b40648646934b085c12a43038cfa0d5410e8421134a30245768b2d16ca2d9c5cc8f1715262a3454b8f7b1b72335c52391c307560f141de83c3175e306c5ea8b8123422fcc3108e7d1ce647344c384e301da0c0c1fd83f9043624544b781690d7e06c438443038606070c237c1b50e110c0e73980ed1cfa138c8e6862106aa11bc18183ff02d225bc39c891488df11bc4ee897d012e3ea60f58fa8934b08747f189a516a62e3c86e91eb23820eac1de83c3174a2f2c5bb91a117d21b448fbd1f1118147068fb88c123822a828fbc355084206f48fb83faa3d743745c791eb23fa0eac1de83c3174a2f2c5bb91fb05ee2d4c56d835508421ff4403880b060a300c60083f90f561dd43bb89d504ce2a6445090550fb6453c2ed8864a3fb47e48fdd1f1117d47e61aa8421060a0fe48fbd1c113a547ae86e8b8f16a62d4458c867d23d60eac1de83c3174a2f2c5bb91a117d218848f88b1916a210846a6893d012e25c44d38f1723eb0d545498a8d136e261c66b83fb07f2086c15a806b045a05a48f9c0e506fd47ae8f58d4d23e32a7c8f7ca8f1e2d47b64b58936a3d7108449e89711e2e0d545498a8d136e335c8ef83faa0b30f1482c51e5855e3d7a4d2c35508423c5c5468cd7131a0fec1fc88bf11820c144d2918aa3bb478c5e349a59e2e2a344c688c10d821b0c45f842106aa335c1fc830507f62a4c4db8f7b0cfa347c8e689a5166a2bf449e8c3912e205a4076837f0c6e08348d449a59ef6473446086c10d861ac445f830500ca26dc33e8355134a0eac1de83c323ca2cc457c91dca3cb3bcc8e6867d23ca2c0459c893d12e205a48f4c23123cf03b41bf51e5a39a19f48f091e31692477649e8c3912e247728f1c6692229478658491a11621269646086c3117e0c144db867d1f0e44148ef82291349462e36086c321b62e54441918b2125436e33e90daa3bf))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba45b08b2906aa118c45d92231f522f8c2fe87a720b13ea633286550462145429a837d181e09fe4dc8a5d1511046647e8c1515d22d84594835511823fdc45e844908ca118c5d6827f0ffa20143ff8c0f02322f8c7d48b7f220e2fc43108ec914863dec6dc898722ba190c274917082332d8c57587b10eea1ddc297853304ce09a453e914f02320e7a878c0f507560e42778c1170cd23bc286ec4e90a4d436e07583c306aa467a858c7d1115e1a3a82cd0b10f4e17f407583c3148629c4422832d0e1e07948bc8c6313fa41627d4c7a70bfa22f440292231f5242c64db89ff1bd24166281914c9f53290c7644f978cca31126f4c3c31bfe44146314d7f88a2359e20b90f099ff11444604c7b8bb61872528c6b10d7a478c5f8441da26a1a3a13fc3d711e62eb20cbc21d032e2274482849f04fe2e54602841d074e0f0c1d58bab14a22fec90d921694a3301478b8a97148e2a344c68cd7152626dc7bd842106aa294446088bf07f60fe46a686c3060a436a528cb7d16ba2c945728c0506aa11942319137243245dc1bf863723ae488a4e7d055229d10766028b9508420d548dc8de91e2e2a3466b898d07f60fe445f841d118109fe13f9059171d09fe10e8197113a240c4198905093e10841aa8883078a0f1c59a8afd16d23c5c5468a9719ae2634523827f0d6e2e344e788bf07f60fe420ec305231509fe460846308ca45dc382887f0e12250c4ba8a1503d601b43ce8600832f43740cb8aa11d7e08748c98b95183235fc1d383ab077a0f0c5d58bd116fa23dc20e86bd19fe44dc5f7827f18f6294220ecc13083a2df45e88355182630343ff8aa11d7e2a7c5288bef0c421cd4508441d964a2b945ca8aa5148e2a7c4f88355083a2fec311912f142110763ac8b7d17a219f463d8bef15423dec20e80ed1ce531ee5af920d236110765be8b5d164a2b945ca8aa5148e2a7c4e88aa11b7226dc1aa8bef0c42190c8ae8a1109d203d46b38fa9026206e485e841d045a0ffc1bf82b118f5359e2a485fd00ba19cc6b3870c9aff08740cb919316ba2c945728b95154a291c54f89f1154226dc1aa9157216233fc5fd86231f2e28443408d7f0d0542c610e819723260d545ca8c19154219f48ba88f7216246ac5be86bd17de1ac48a98b5d164a2b9475f90ef175647ac13f8a512363045c1ea8b5f15ce441c32e9055074211ec8c450ef8d821b0c4db9157220a270c7bd835508c20e3c1208245239a46c2858cb950cfa45d447b8c1315423afc1aa90ef181a3b0c3ff8bab23562df452890b117dd29461ea8c13172a30343c781170e6a29443b150b196ba2c9457290b1153d43be5ca867d22ea23dc609835523562e545528a4721de3b245f050ef96fa2a845ae8b2515ca270c54f835521de2fbc858c62121613ea64bb89f51f52149a8d5caa1136e03ac8cfc23106f9464e8c99091172d464e848887f1106425447b8797172543be6c9919521dd3ea65528a47154236e40498fa8a17b1c2438281b303d617ec85e50ef81ea43bc5d551918bce1bea8bec461191d45860b086829b4308fc6d0513583a21a5288dc1eb221324f44bd50cf84d21dfa857c5830fa142a6131839ca0ff20f442282d906653ce602785592236156a734c043007a42bc5864197832e4372720c461222a2e924a2c35506f60fec1fc80e5037a25121f7d10717d1065e1aa821d032e33fc46088bd08ca118c22883ef172e2cd457e8b8d172a2e1c47b8b93100a488c5048d831c810fbe73488c107de360c5fd4e69918211442318465117a0d548488c1917f62c945ae8bd111ee304c40292231412390631190a9148629047bd898713e218d434084e31e7133fe35b90ce939f11848848b8284fb13048834197843a0fb40cb827d1fee41c48488b8284fb09f49098b9484fb273c1e186c10d860d540758cff1b0630645728b251756118413e8c4a939f0a0435e86c10d8619f41aa909118322b945928bab08c20eac625917d082e107c20e8bd111ee304c4038279928641f44ba81eb0e1e290c7bd89c3239a431a0cbc67d043a273c0cb8e4107862304228846308ca22f41aa80eb19fe360c60c8ae5164a2f4447b8c13100a488c0988279083a08b488291351366189c8d48cd705620ffc035816884f32c9457283c301d604a483f82791485065e0cb8e419b062e526ffc355083e39020cbc3c30d821b0c1aa80eb19fe065c45f8d8318322b94592827d9bce2f4447b8c13100e09f47bd89b7239a44148ab837d045246c26f3c355233d09f635883c301d633fc6c18ae515ce2d7c59289d30d861b0461c827d0ffa0d546f38189083e31448c84de7964a0f0c0758cff15ca0d54118837d137633d48bd4cff816a02c4057870f0276258c521419788a203ac1e186c106aa360c60c8ae5164a2f4491188f71826065c13ccf7b136e38cc8eb837c832f1b0436184631b062c944a3895901d60f0c35e838304f2107c0f29157032e26ec8d58967026909e635886c30d82118c6c18ae515ce2d7c59292230d7a2fbc4e9827d14e2290c45d80eb07860d541f6917912c2296413c427d86aa0b3420e822d18e644d434891a902b6464a13ccb2515ca03ac1e18c6320fa46dc07a811f026e013c5f082791bce37fc422916104fa16a467f4dff96be2b9c3c0878f181a1dd4734877b063e17948a742798a2a37fc29a8845181a) (ReplayFast.packedGroup 6 0x1dd287ac451221643d4460523198262f3c5ef87a9224548be2cb85910c35486610e9219221b489c91792332462341c4f1910ca4670f141de8bd0a21b34c48865231a44e34c457d8bd0a45f11449068bd0a45b443420b922b93ca278c4f089b713a226348828f8705630fec15883f8a217105c88552299a622f42913d091182548960758638a437197c622510d97a2105c886521991f2484e60c8c15241b0f14698520788a247d446051f98ec221c432151f5953e47465478d2a864f201c19391d0a3e71f8c44f51eb884a228a8f4cda3152e291c764442388461f963f288a0a3bf36e47bd915d025639ca8eeca9f23b72a3c6d14a0d9ef636e45238e73141a457277acef5113d475e4a189471356245c880833705b2108c45051d19e9222fa8dfcaa11d7e2a228dcc7df108d46de1e481e9096546c63f0883ea0f31cf41218762934b0cb43f0822f050e26943a84cc989e216bc286421d843a0d5408c8aed165a2d945cc90790842424460d919f077a0f0c5ea88fd182e08c43cd87dd11422a4c54a8a4f132e26dc7a28dc118d21d441bf8c110e6e1ce428385091f5a03b40728be5126224543d8805312763ce419687fd19920a228d1cef50e15467e8e18b98a327481c78b50798232307443c9078a2f324cc49d49cf939e154a83cc11920f144be2fd85a91079272e311863487df079c38441978e6a304208cc355043a065c08c8b1916a22e3c4e58c0708420fbc47e8bcb08a20ef48f888c11a9a22fc8fc912f1e2e2a4c5468a99136e335c495915707f612bc0de9109a21207b21f7c119043a065c4e58c0708422e3c5a88ad916320d5460183ef231623046a688bf100e334c5498a8d136e335c1fd81bd187245d43119178a3171084720ca9f151e3f4a1f7c21d032e04644e589071806301c5c78461174a0f5c1f786b123262ddc78b8a93233e39044db918b17d139063348e40a3172c6456c8b51244610841aa918aa33f1ac48f186cf17d1464e1e18b1287df04640cb8461174a112410e89cb180e10845c78b5116320d548e5913116ee334c5498a8d131a22f4402922307de2b6458c918b8c4245e64c38fad846247cc6b84cd388423f4a4e5cb8f16a22c641aa83ed11e623bc5e58451082e0ef47d689e513c627844db89d1131a44147c383fb07f22304158cd4d117e08a40de830519a504660cb8355043a046444e842105622cd457e8f1715262a3454b8f7b136e36e466b898d148e272c90b83fb07f223046a688bf037a0c143588c3902622e340ad86910d2e16c43578189239a05a24e5c35508ca1184231845117062e1c47e8b9322f21ac435e8b8b23c62da407589cb06f545e645e8ec90ffa1ffc5c48b9120b21ec45c590db0ee9444e54789c0856304640cb821d0562485c2108355225e47dc35886c30d821af478b8a93151a2a3c4e1898d117e45e48ba8b311692444c33483ab1a1d45e601f804115f22c441cb91e3160145d61aa8a8d19ae0fe418283fb152626dc7618097127a30e44d3897123ea189c8d481690452479a158c42106aa11942318451056241745648b4116123c5c5498a8d152e3dec4db898d148e44c45b791772446476c90c86b10d7a4772898c3c31c3d0ac623088fd22621ac435e912f22260ac457c8b0123c62c42889cb311672478c5a442b188c21ac435b86bd22e20d542108f17152626dc7618a8d19ae3dec360846308ca488c4a38131226e0394076816907fe444c15891a9122a261c2718634a2270d5478b842108ca03b43608463127a25ec54989b71d862a5c5238451222545c65d48b7b23c62fb28a9cd2f06f544c6230912f22d244c289fd059162144c678b8a8d131a0d542108a93136e3b0c54b8a471b72265c7bd8a4f08c6118423284492262010c003803f001200f40208af916422c04118879b06fe44cc144910701da193419691bea2633c5c54b8a47211e2a344c6835508422a4c4db91e9226144de118837ea2631144231846522ee446c384512f88420d541e191d0a1e32a4c4db8e1e9d53202428e8ea91b3143be3158642a1472a3c6874f39865a1f9441f4ec3805a00bc1bf4de79e2e3bd43824a51816a41f24e7cdb513f509e61df8de68233065c862819706aa087443c8b2916c204645e98451082e0ef46f38b7f1a8a1adc36186c10d7a2fc48988a510cd2455c5d690a31896343c4e88944823323f460a8ae916c22ca408c8aa11ef626dc4ff8ebf04f21ac435e8bf1139e2f8c2fe87a71d862dfc5288bad075643ba761c355078603ac6ff914d06fa140c89f8e32939f23f460a86650caa145429a8a89181d09e65528a47153e2a8413c8b7f1e720f8c6dc89c306aa19c489b89cf181e3b0c5d68f550e6a1454508862118622fc24e7c3550f6244bc413882521e2273c5f850f1a32a364c8788bac939f2d8c5748aeb16c22ca43108643234614541d5877b175a099c4e751379b7211242308bad220e45cc5f8513581ea4572897c7b120b21dd45f890db8a2a3ea631086429e733b245f14279954226dc86d411991fa305424f8ae916c22ca41aa81190d861b0435e8f3916fe29445d684610756312c8988807220a455c13c4f398d7a2fc436086c311fa30545b08b291f5222fc3fe88070ffe248460789f920b22f8c2fe87a71e7227f468390daa0b31ec466e4fa981d60f0c35e8bf10d821b0c35888fd182a)) (q (ReplayFast.packedGroup 6 0x1a6075913100d237ba894c98d22ea22fa141c83d0506210a864c3f923ca22fa515d1cb0c42118445e880522523c5c0728a93219228aa89bd137064d390672088c0a26f227443d512988420d5489b50c5951a27ac340504593aa2a62196c3d522510c9e196832721892bae31c897b99ea26a2492c32909591dc61df8e1e864f0cb41aa821d0ee20c9c43c8b2916c230545e98451082e0ef482249138bb2186a193c6b106aa127c43c8c15124a08c43cd832717e2195428a858916fe0f0c075837d1372280452e8a89181e14d45f185ab809e46ca2c4c8ff03fe0f8c3968731113616dc2b185db0c3514362ae84ef0a190c9e47f849f124a1e6c1188b6315d22bac5b08b290d620d5436886cf0d8e2ff4310897b07862dfc0ff872d0e621a7434c85ef010a0b3419389a10b12107c8f389b91366324c66b898d130a244c8b7873902be46f2193cc3924460c9a2c4c79b1412318c3ef922d0a12292c52989850b561cdc2c4497b8c4223fc5748b6116520d544bd89b3137626344c28cf522de1ce439b8c3912220394739497b8f3608c45748b6116520d541be924501d630e49118b7f03fe492c193492595d22d8459487010cde19843358b7f17e22f8c27186d10d9e2a848b78c39127a25ec4928965937633d471a49258f4e03ac1e191571bd207bc2fc85031bde25948a646d3924a1b4a3b8c32d0ee221e460a8cdf17a5138e027862101d60f0c1aa8f7b12c626dc4c38639026e0df46ff91050a06138c07c91a0a1eb13cc2f0853e9d6f1cb439985dd0c35337e1de90f48ee30cb41aa821d10f208c43b8866f0cc219ac5bf8bf119be2f8a3b8d2270f3608c45748b61165223fc1aa922b15422a7c52789b71b7248b43b888710e6e1ce4917923100ba0e9c1e183ab16fe2eb40ff81571d6e03d43238bf08ee308c45b18a110ea61884311863317e22ff41be83a707860eac44d8b7f0ee22eb2917c23115d22d8459487350e6e1ce460792310f620e9c44d522b96c62bac47f83ed11823fdc45e8449175a1ff43ff83d7181e0e7413492299636135c26881fd088a0b946364cdf878603ac2838cdea44f21e460a432d865a48665ca92139db22e4a838c6e10dba453a3d4c0dd0c710cb619687a924660d549145045a456442a3d4c32d24321ea4909805d043a41c4906904517de489c3e38be10a0e0d543d3904517de2d745928b5f15ce2b94358922f17f61b3431192490d9649344dc89b31926335c4c68985245a31a48b788bf0e721f8461c90e31342107c0b091bca49b08c45ae8b2515ca0d541be924501d630e49118b7d064e07fc331924b8bde1cc2924c23116ba2c9457287fd0bae1ffc4038c0d0eee08fc61c92451372324c4cc8c69248f20dc143524584620d54882915706fa318c072922d1ae249066498982a45f1a6c917868f0e5e16440fe9240a08b1ac431f86c717f61a6c822922fa45e1a3a921c03d008248ee118828aa46b02d40598844a2df118c886c807117d3a461188e90a0e3087402e920d22de2fbc9138be104621e9c5ae8b2515ca141c8388aa1149e26dc916910d1969489e1e183ab16fa3adc5d5507197c21e9c02e8355043a0fb445e90710ffa1ffc75b8c0d16fa48d41e1804f01d614541be8557056626ea8b7d20d17c208c43d38b5d164a2b941aa86210a0e45bc5508a4f1ef626dc4c3922d18d218e48f387370e721f84630516f97c2141c3108b5d164a2b941aa88c1117a119423187fd0ffe201461c8c0d246a1454321892d145235c4672916e8e2348ec05c80bd0e221cca3d4cc1317be0f143d4510d8e6e1ce49184eb783fe198c75b432da21a48641aa821d07da0cb43589227241a30649218bef0cbe48fc5fd86230caa145429a8c0d0e6a4764544524396be2b9c35886c717f61a6c1188621248619b45be83c301d60df44d989850e6a3034348868f0b2e16442cc8cf7116e31443e4819902ea05c43978a790ac241cc00e524396be2b9c70187290c22490667b8c51116d48fe701869b247a1a440fb818101b235aa91dc0b9017a1cc28d5c043007e19224d2c943125e014a196d219244e484c2a48355043a0fb44d2920d16fa07fc336923b15422a7c5518a4f132e26dc8d58f4517de48f45fd8623065a261a91ec69b0daa1cb291dcb5f15ce230445e907108921ff41ea84d309ae110c636830f163546ae10e920d06aa18845be866d0a9229346838a1123562a8455189971e8a0cb291cc07114310cb65be81ff16ba2c945af8ae715ca0d54380879b04621cdc39a8739245a48c41d383ab23ce0cb463189371262262c50b890d00a60394708837f0646105414484d304aa112404a85ff064d0cb6166832d0fc21a9442385ef0e65479e1aa841f23cd48c61aa910522ae0df4630cc61126d48b628487df18d146ae10e81ff16ba2c94572835507da230445e907108921194231880507aa30e426984151f5926961aa83c3134a46ac46049a5a45a0f0c1aa89a5235622f24d2c46108c611945ae8b2515ca0f0c1aa87fd0ffe20146069223128e268448b80eb0f3608c41be89b91366324c4cc8cd7134a48c45f785350efe08fc143883718d21d4428487391ae2438c15a815f083e0ffa918cdb50c42457407c8912a45b0f0c6985229a45248c46988b2516ba2f44228922ca46f198c88a47a98f522202914d233246243d491452358f8e) (ReplayFast.packedGroup 6 0x4b6e41780aaa5b3097423d83a2a5af1f3420752c7956a2ab401488bb06163eec9638708a5ab0b1c3e952d386321f62968c457071d4b3e547889f259b339450887430c694b2e1be874d0c794b264418a78a58f06d463252c588fe346295fc033006e4afa961c1d703a2103a651c6e3194549be37280aaa4db49b49378204a58303d40ed814ea57f0d2c15652bd9042207c05552bb8eea1dec40e826a9e571cd4124908b138227145268999140229743a7828d0ab61d8c3ed83230bde3caa95cc079006a00cc0ac8155022a081295bc231156a2ab4014922d255232d295ac7370e7224328c2c231230a0df2959c07b006600dc15482ad06220d4266ac507196a0df44388cd4a563006400b80150f561ee451d8eeb14714abe1988286a55b1e0400c8017002a23fc47288fb15962bbc01381c30fba311c56f8a930f664aae91f8a38a3fb00d401991fca53f4a7c01352a98e6e1ce462c52a1a5420a0a57ac33115e94a9e3d88adea54b1dd43bd882704d54a8e4d489ed1f654a863d9929f838628ea743c62101d63a1c746529d84621e6c198922b13ca12b294dc15902aa071c10252998c4238a47888ec8a52f1fb43e84c7b807200cc03e857d18f6160294ac1e9124638d2949c50704623e12948c7b10a7d4a3e41480aaa51b11e4945c8e711a54a2677a8ec8a50f1d9c07e9110a50b1f7401352838032005c00a87ab0f721edc51d8a3923a62b3a940c0ed24ff14242808c58a4fb2614546527b8c4249e67468c871c6549de0ed8708a4eb00d401981f30226053a939c1cf092549c641588d0a4df0724469526d83960812935c6bd20a149a63f4842d114d499e32492659eae1d9a6cdcd9b0ab1498e3db8580a4c314842918c3aa4bf49441c8525d8c4638ca92dc9c11a3718840758d1aa4b318840758a23944618e292bc6170afd49562778546a4a7185c399525194222702927ca590ec549361c88c8199022702924c40d05ca104a236c3530f061cd46e08a8b0492292c2158cb718aa1d8c1c9838f037e11b2922c41b155548fe21583bd046248aa7b3c45706a63d9c62352319f8648be5268a6ea457293c4db8751245321cc1bc52238396080290cc489081547de283862323cb49043a74a7b96a6007400d8a7aa3c31a4434b81ab0b6202128e1c73906ae261a62bc22b18ad3d2e1f888bf047e3d2a894c4310fd22282771c73906ae28420e1cee30fba47840e14a57808644a20e1c7ff23ba22f42e991c3008622fc52b81c30f061cd43ee9235107a250c4908a1513f247042e984dd0b4a149435e85fea387470c3ee91e194de475e547889ea253318c89451c38ffe1e0c39a87dd107a152c8e0c74f237b324c54a889e94af1ffc3c187dd060e0bf41f88a57107d462e2108ceb86f633ac31b51758de220b446c513f91da357a89bc1cd024144a62e981c318713f2e1c8830707253eb613083db05513d0606f835906f53ce621583bf136e293c1c0837901ce037c43983570ea21d4c3f387e909f63162761c01d003e011a720c1ff02b1337e3658d9899b703ac8988621137633d48a44a2b816a02bc2ad8b44924f188c341454d869221aa193c6d5247d0a0e10e832700d22e4c1418afd157a2cd42108355231623048b78d4d19a62a4c54689b719ae0fe41fd81bd127a025c61c8971134e48141bf91e701ca05a43118d71130d0a0e21083ed089211842288b83170e4864141866f0cc219ac5b48b8b0a9a2e223aecf170b132a4c7bd8e348a9b18840758f1715263dec8a442b1900a146c7a0428391fe0f5c5c98abf166e227444d839d047e1f744508a931d7e0fc45c882690ede48a2034c327043a44dc03482b1050610841aa85890a9a02d4059879b0fba3f2c42345899d86246c3ee8a9911411536210835504621e6c3ee88a115262a3452789b71b72335c4c68cb30eae1d441bf83fb22de22fc6a685070c6606f43fe8463008600fc58e8b0d0c9244fa231cfad18710a0e03488bb056210841aa87011626334c5498a95151a293c4db8f45131a3b0c118879b0fba479c91a922d1e720a0c6348c63129a141c50b85fe856301a45908b5922ea118c3378b7b07860ac2231cb5916421ac421082b1077a0f0c5e78b7b0b12195478b8bed151a1b4436786c722510ac621083551e2e2a4c54689b719ae263465e9105056101a666f866f0cc219ac23191f706aa10840348f1715262a344db898d22622be45158b7280d302c459880691689138e016802b124e336c8e08ab888c710841aa8b2115c22d645bd8bed17be0f0c89880eb0c42138c02789b9136626ec4c28a93154226646da8cf511823fdc45e86430c72119423184510eba17542a691d699bf10848de8e41237a334c54a8f4519be02d4059879b0fba211a66fd1bd19a62a344c688bd100a0d542108a93136e36e458983c308c2337c44e91c30c464784021803f16122c0457c864d046207fc588837f01ba0cb28f0ca8d06aa26144f5868109d6160c4c688bd0ffa118c2328c39141216142ce8b06a387334c5498db9149e2c4c1e1846119be470c0218af3007e2c2458a8b0115f223fc118879b0fba1d448f088710c99470e6698a8d131a22f4402835508422a4c4db8ec3149e118c2328c3904621e6c3ee8fad0ea146f68fb9175889211842288ba9179e0f5c47f839d23860f0c5bd81ff09ae134c18882eb069d))) (q (q (ReplayFast.packedGroup 6 0x20342158663006a00cc0a881db26db12bc9b5d36713c5431e03e8acb002a005c00c935914fa10ac99c8abb064a2a0c3318ac306a60ea455a8aad006a00cc22b9369072203d40a881db095e27944f089b7131a0dec45f8d4d26520304863536993824d9e5478e20a6cb21e49645363862e1f4a9b0c6630cad41ee48b825298e30b1c3ec4af78642126a192d34510f20c92534c2c718e10c969a2832515de239403e807b00f2006400b801514fa111c534807d15962b0c03c8019002e0054224844b146a234c20686d920f529a603e8acb08564d1400c8017002a4ce455d863f0cde4d0c1f28a3915860d4c1d480350066118c25781db02a2203607a8f6288c710ac4f289b715ed0c961928019002e005499c8abb268a18fc337934307ca28e43108ac306a601f456583a900f601e422b935914fa111c9af8d4d1f72118c406838e88c72ad4556842b0052270468384631421203600c8017002a4ce455d863f26860f9451c8ac304922ad4556807d1596115c9af8d4d1f72025c53488bf08560ea401a8033269205440ed84af13c62a3c624880ca6bf10ac22b835307522a8455389b7138624ac1bc838f26bb09d49a9535b8d8e4854710535990f24d12192c019002e005499c8abb268a18fc337934307ca28e4561835300fa2b2c1d48453064a09141c789c313ca4d5e9a9931aa6ab1b1c7635353885612b29a8c353075211540828390a2ab10a48aa534f8dc64d3647488ce8a371b3c28d8642a697076c0a84e3f8752112c71f528f86364a3a9a4cac30c7e0d4c03e8acb0752006400b801501ea049c0e6839103a6112c9a3c40d14694d1600c8017002a4c7c53c5343806a00cc00a815502b2071c09353419526228a99fc50112294ce600a8017003201f45659339000629e299ec44708194cee1638412a6732b0c1a9807d15960ea400c8017002a21e453e933788564cd6075837b265b26dc97dca931c41392e31080eb24b20dec4d989bb1b6a259c72552c788562596075896506f501f600c8017002a4c7c573807d26353a263118e350d8e3a228c2c0eb2309493e00c8017002a1edc3d8929ea413198432b51b5826e39341c943038492493a03ec017002a006498f8ae725f62bbc5618353093e2ad4556802900fa292c5298a55192629344c68cf5148e246c54a91b514720eac118837d06f203b407584311576473c56785071c822b6c80b8e7d113e0c0c5418467241146d600c8017002a0f849988da3004d01f600b801500324c7c57392fb15de2b0c03e8abb07c6473c5678507236a2afc99880270fba1e643a792a790e23dd2720c66f1c8146d62838353156a2ab401483ab04621e8465a8cd518d21ce439b80ed01ca46d28e7c3e30032005c00a86711c82460c0138c7b03864a9a8c1c8fd239d01f65618017002a006403e931f15ce0d4c97d8aef075a03ac9638adf230628e466a8a670f624cd43ed87dd15c6204499687d299ab08c43d08cd4a66b0d4c1d680eb04624cd41be518381d60eb41a98ab5155a006400b8029002a0f843d992bf004e1f74999843308624cd41be822b113e2a4c7bd91830c6d4cd64db8f70a667454c45052c783862b8c9638abf07c24cc63dc92bea58f070c571873501d60eb41a980390066006400b8015046209243c48dc1197632d41be87e90fce145453389b9136626ec4db87b714ba31544c28a470afa1d8c1c786211bfa2024963532fa24228e2996c2c710224cae1358776a65311a41c881c111814c9e3f3889ea64b030c0b3532388621f92990c46901f60e4298fceb915854c0635b88c10d0611240ad840c9b9f23dc6e7407d9586006400b801500fa4c0298ec517187501f600a8017003201f498dc87914f94c6639a892c9c830f8c72053178032005c00a86610cde19ac5698a49159e4a86283925880fb2b1c97d8ac3254201f2982d03b159d4a8600c8017002a4c14964930508422bbc230835b0032005c00a92a10cc219bc5698a49262b03fc075924ca54323fc9828aef08c20d6c00c8017002a4a841f08a3900d2006400b801507c228e41f18a49260a0d6c4488b03136631541c8838f01ea03fc11f824915062b7c32b8da90eee1b8440e80aaa543108444d928315de006400b80152542009a720c03500663902982c03500660e9c1d683af15762b9c97fc66f1c8101f697d8aef158e2b0c00a8019002e118456d92171466108444e8f1708c20d6c03c807d151a263466b8ff707f61ac40ad86af0d214bee97d930525fe11e424084830156005c83552ff802a005c00c92fb11a2239c47592ff14f14c4e20a8ffca62327241c9530f81fe3cd47465305a5f64c1456152fd8c464bf2986c4bb0e594c2e7148a3a88df1afc2375309820a191a983c7db114d4c1600b80150032233c4739300a5ff3b640134f1f82fa3c7a97dcac325fe4bea981c17d0d214bfe00c8017002a4bfc980ceb914f14bfe2418019002e005447388d30d621bcc0ea81cb15a64bfc93d8a48a5ff00d401983e3029d4bf6075918aa5f720ac94752f98876102a97bc315069d456e227915aa5eb119480a52f38c4618da978c8e11c014bbe35e8708a5db12cc0c984aca5d7237c46752e98b4a39f2973d2e5095e064473952e5832a39ca971c6670cad4b861949019107d0ac636782b0a5bf0c8c2f78846922707fc396872f0cda244a96ec6b31d91) (ReplayFast.packedGroup 6 0xe7c07a80ab022e407456940ab80520e9c23f839d073e239c00b8015003201e452483c3157e0974945829709ae071c091820301561bc482985e911a9463e00b801500320e9c9c28ae70052463c57792bf150211fc473839f24ea29241e18abf27160754469527580520e9c00b8019002a4afc540847f073a239c93a938b11a2005c96d930aa5ef00a493a847f073e239c03d889b0282234426b92bd25ed4e2e01483a7002e006400a92bf150211fc1ce88e704ba234c46885eb01554afe67283a7077a0efc55f8abb271649bc44d8ffb0cd22b3c56985071cf9463e1d3938515ce00a403c8035006600dc8c792bf15960ef41df8abf15764e2c15493918736053c0aa81c926eb19bc10252bfa31e005c00a8019270a2b9c014847326ea2b1a8c7c017002a00649c28ae7257e28e41de83c304622a0455d931b19ca29348e7918f159d4afe014938515ce0e9c00c8017002a3f149c58a3b257e009c0e1931aa57f005c00a8019074e4afc56588791c4229f29c7c597102a1f4201cc621007200cc00c8017002a15443248adb0a2a147c533866b0af94a2e1d38029073e03d49458ad3203a49be471926ea51700a41d3839d04ba0e7c00b80150032045c08f8a4901560efc378928b15014e361d38029073e03d400b801500320ef41e18a811576390408b8adb15a6154457788e7203b40748ae538b8032005400b9387147629343dc87bd004e2b3c9c4ce2f26354e1e0148033006e3eb63d98faca70b0e9c9c1c029006600dc6928adf21222afc1308f2d05514e06014927500f2006400b8015089211fc239847b15de060405588c100ca1adc5418d2314654dfe0148019002e005428a851f1506045c3318658a6fb1884324537b8d1e4de62f587d0a6ef20a437688d8a6e706d40db88c0a6e314549b1c8230efd4d661898350a69309b418f9362a68f236442788d2a68b0f5408b8d88a673122446c52c591d64b1298fc31d04d94c760a081230cc2080a985c31f04d94ae6198842b1f9949be47392b2a4db228471cca8f13c534ee07a864915a52b0e16587d8956b09b41d24aad91d611fc4684899860e0bec256446386be189c5084325922e26ba168c1db1c7101f6371926e805301f45658ac305a22bbc22b802908c60c94553892b263d0c9656192b915a601f456582d115de0c946e18ada88c700a493692b915a60c9456d82d115de1af403e8acb1586115c99c8abb00f200d401989c7138627b44f2915d01ea118c0a84029a5722b4c1928adb05a22bbc35e807d15962b0c22b933915760d4c1d48ab5155a00d40198029113237345738671159e188498589c1138e270c6728d0713da291c4f28aa125ce457428d910f2696230c07a810518c6053c61c81db1a754c2e5618353064a4ce455d807d159622641688aef24da115c1d48079006a00cc1c880f5029e076c10281c526162a9c4959346a61701f41928079113200d499c8abb00662b0c1a992b915a62b2c1d482d115de115c1c880f5029e08140e281db02060e3c9a88adb1b9a2b9c3108671159e49b435e8ab5155a006400b8029002a35444618a35203210349a3841513ca26dc6dc83790a36190c105931c88c7076c2318204a4db4c2c0e49339157600cc01a81d324d94c2e03e832525724ce455d8079006a00cc00a8205024e49b60a8814f1133224c9a242d1a5720c9499c8abb00fa00d40198019002e00541688a35268a49b444c848d024e4d62617c331165717f4422489980fa0c9400a8019002e0b4451a934524da4ce455d803500664d6444c80150032005c1688a35257201f45658ac307522cac0e688d3185e236244cd349138e27b403e8325002a006400b82d1146a4d1493692b915a64ce455d80350066049c0a8814f0ce2226456788d111a6188496d86b126154d2603e8325002a006400b82d1146a4d149369339157600d4019934926b30544449814ea6934d1400a92b915a601f403d8079024e2cac0e9934926e2234a936c07b00f208140e481c526e649b298fcac3064a4ce455d835300fa2b2c1d48079006a00cc1c880f5263e0542881c42722054d2e213837926870b54256494f929e109c15b477d84be1df298fc1db040a0724231c1c5268d0b46561807d1596112c95c933915760d4c1d480350066006400b801505a24d0c98f8ae707ca28e49ac8a7d1ec6118c07a934b1c7d0b4603e8acb0032005c00a8dcd15ce0b444e08a8f26e90b4699c8abb25722b4c03e8acb1b9a2b9c3388acf1586112c1a983a90032005c00a908b0722040c98d8621082e2ad455680291e2e2a4c5468a991ef626dc4c38cd712564b9c73e8f87042e0fe428184f905a231629bac8791e2e29f2617c07b00f2006400b8015081a111c409882311b6009c6178a3aa68f01f45658ac30752006400b8015095e38fc20a9346a5734ce455d807d064a005400c801715860d4c56583a9263e2b9c3348879257229f41f2842b1e1228e29b9c40d26e3236c223536f86a60ea492fc44b24bd30be6178a78a51f194c2bc50c7a2f20142406c5d30ec10c9603d807900fa4d6422390c715de005400c8017064a2a0c36f933915764dbc947880ca5b720b496d528f80fa2b2c5618019002e0054224844b146a102c94788d8a6df198c01a803303ea04540a8480d958601f456583a9002a005c00c935914fa4ce455d83251506)) (q (ReplayFast.packedGroup 6 0x49be40887d0a49f0734091484d909a1cba8fec79b247d40763d78d86957f00cc01c80290032005c00a8abf15020f5c1e9932f14f12afe24f80eb025200cc01c8019002e005455f827304620fac80e8a2512360e04215931aa39f1e842838cf100f1407601c8abf093e00cc094827307d6006400a801727152afe55f8019002e0054014803307b64a2a7b2c42704660e027a5c51f1e2718a435986429dbb1bac32b4e1b8a82197269dc0fd0d92457267ec6d9269931ee195822f050d2bbe3a785a30b0d16ae3c4851f0b552b9e30b926295bf1c743484adb9366188c4c24ad3882e0d5454540ab823e0e9201bc43301ce0e0201ac6cf1b3100ce01a80290032005c00a8033006e2bbc23f80ab1a76005c014847f073a239c56987b104da0c7c4684ad391ce00a423f839f002a4bdc44d8665270902ae0148035006e2bbc23f839f006600549c18ae70f7a49bc7fd8fe5270900de67e80350072006400b8015006e4b2400c8017002a4e1c998929e80f7070c013403799fa00cc01a8039005201ec00c8017002a28e470d80270fba070c56f80ab15ce493c5898a3508e636241ce80f504d20d3c01b88ff15b631ec332889f15a62a4c720cdb90aa102ae00c8017002a28e470d80270f3602aa70dccfd006600d401c8019002e005470d91cf2591386e01980350052006400b80151492386c51a84731b1203d469d91830cd6199456d8ad30aa2321c71a4e1b99fa00cc01a8039203a2b9c8c1866506aa10844b28ad299fb00e400c8017002a4d9453e40ab8072221a019c0390032005c00a80330f0202ac4438a78959f0b2c3e94ac78c522b1a055c033159e00d401c80ab002e005400c87810a0e33f451c8edd1c36141c3c08019002e0054958807918d2009c07680e50fc24ada67ecadb002e005400c9387266228ec01385fd2712141c00b80150032294c67a82b30aa6147c5418f4b14923356075863c8157005c00a8019159e3904524850701d602ac67e8a528157006400a80171c82292407585070f024ac40138079157e4e1c9c48a3a80f308c466a8873196900ce567930515ce00d403c8507002a005c00c887914fa00cc51c82310f4200e476e80ab1f093b7600b8015003221d4310918515063d2c55d40ab8a0e1e8401c887110e64b3c31a899513fa28846498f1280f3005400b8019006a21e453e8033147208c40138f7510e23d9201bc079002a226c26b81c7263900ce01480330032005c00a8037270e4cc41568a3b004e0c8c3c380ab10f229f43ee81c31c5e2bbc526847f14de3b72789c23118d248443ed8adf1022374c3bb8515047e154c14385ef064621a227dc4fb0e6e1d4a69dd1fd14f12b2e43182ac958f1b1c323414183d204d201ac019002a005c01a928a80fb24bc02840358032005c00a931b02822b6c00b801500322b2c01c807d15de00d447d92ad004e4acc563879b147100d601c8acb02822b6c03e8aef0032005c00a803514ce19ac927889a806b00e4565814115b601f45778017002a00642158507006a4c5c3378875149203ac31c8ae39ef64bea01ac507002e005400c842b006a00cc44d8781158e2b8c95892830f56292c5298875147636d467a863901d62aec7a5815526fe34ea563c019002e00540e187dd18922b7c5499387255501f600b8015003210ac472807d158e0d5498b889b2506009c5898c49157e2a4c9c38a4f147638bc985407d80521224468839d11a60c7c03e4141802e005400c8029159600d4019870125822bbc9c08abb1e964dd4338814115a62b3c0a78507022621e453e842b1cfa3dec5498fd31e2e2b8c51a88e3257a3c4a9c0d2c115de005c00a801900522b2c01c80eb03d24e041cf80f5026a2584672938ba5b64c6a9c2cb2f11a54e060148449091209e456352c1802e005400c92c126354dd603c803500664a6a960c017002a006456580391c422a4c54b8f7b1b72291c9608a831e96292496dd33710ea38ca960c03500661af471a85510e124b0455d4d7781ea35da95fc6c711814a2e80e8a78a4eb237446951fd807200a44438d250f3e2b7c7e28abea31f18a43598646828300a403c8141040a07241cf501d8072220a055c019002e005447988e714fa070c5774039a03a2a4c5468db91d7e26349c28ae7015600e495f8e41231d00e61d38019002e005401c938d15de2afc94593870f7a28ec93a8acea31f0e9c96d92be9e9747f401440ab802e005400c83a7203a2a4c9c28ae700522a344c68ebf1b7229241e183bf157e2a049c39331015628ec0138f4b15dd40761d380290032005c00a938515ce463c52c8a9f203a2bbc9ba8a4907860efc55f8a81270e4cc451d80271e971ffc7a55375a03a2bbc8c78a9f14b228a49c28ae7074e00a400c8017002a00e422492bf1c822b6c0328a8323fb19a48fe52dba7022b6a95fc3a7005201e401a803315960ef455f9391257d00e600b801500320e9c014839f073a03d408b823f15a6154456d8e4115960ef455f9387147600e41f887b915c540768c78a29002e005400c83a7270a2b9c80e8acb077a0efc55f8abb270e28ec96d928b24ea4c2e3de8a66a5b700a403c80350066124495f839b029e4dd40aa52bf80f600cc01b82a305521ee49ac52758f0e1cd4014839f073a03d408b823f15a6188428f9266a03b463c51483a7270a2b9c014847f11ce) (q (ReplayFast.packedGroup 6 0xf9459d8b3726be36fa039c0b9016e01cc0ac815701aa03c2513c003110621fc61483cb0f022cec9dd8b368f4b2bcc0568ab30f470ca4982478b8f4623945af88ed168623a45ad800310fe1e043c587a516ae2cdc61493bb16751e8e00187110cde19b45af8b470f463bb45ad47a380061c443378b5f1e5a3c3233cc0bd0176206476f40038cf22d9c7508b330f462d7c0018a2711051e8e33c8b671d421e8c3108b331c4a2d8c05e80b9143a1cbc3588e2714523a3459d85891e3638845a14e2799ca38d233ccea10e2202f405d80b91c962d6c713872f0d6219e445e87fd10da3bec3c087a316662bcc0568ab30cd61ee43d58b47166e2d5c2d5851f23f227ea33cc7a3017a02e47508e270e5e1ac47258b5b0e2218845508f7b1b72191c32185150cf219ac5a38e2916ae243e3d58dd28cf31884599863f017a02dc5af8679110621fc0978781121e18e2713ce2516c63a8459980bb017228745af8f15153e2a3c00188831c4e228a78aca1d1df73a8438887a30c7e19e45af8e4b16b62ccc05d80b90006220c43f8b43074e1e0426b8fcf08923d32725cb331c962d7c43f87812789392e4198e2516c61e8c75087110c422ccc05e80b9143a19ac3978b470d623d0c5ab8f151686188405d80b91df62cec07f8e8d06a60eb45188e4b139210547b08c8e9df722e405d80b91cf20f5c1418efb09ad3c565998621168e1ac47a18b57077e03ac9fb8b3b1cf2473c59b4ea18f462ccc7128b631e2a2d7c47288ff16ce2d0c7508b3b27ef0ecc075842b06a632049f64ea19e2a2d7c47f8b431c4a2d8c59993f716ae39e459b80eb1d4238945b188fb27b13a866238a93136e3a829fcc997051d4fde7128b631e2a2d7c4728b6711f6070c5ad4f159666220c1e683bb16862cec4808b5b1e2a21fa9fac0eb070103f607e86d10c8d4fce1e98fc49e2b02ec05b87810f161e9478a51c98bae47226a4cdb5131a35229e2c88310fe3ca43c58b569d5b2a8445e47a3817a02e404d8099013a2d2c3d18ead16be198439586d5169e188c9e253f18fb61f429e9cd8f25e54f167128b63278a23ec5ad93d316ae3b3c7ba8b46a7df106c45053e3885a12b22e4c5c90bae20f2712ce2511e22d7c47a93e2a7db115c64753eb8b321a3a712c7111c4a21e45af93eb078e2ccc3368b471dda1fb45ad53eb90f22d7c71287ed27d330ac5ad53e787864962712ce2519150a663bf877505321f1a9f2cd87166d4f8e76c8b5aa7c3077c38453df85b212b29eec3a505320e7a9edc17f08214f663ee8b5aa47348e430051c18fba47029ebcebf0ec14f563108f5aa7a723c44728b6303862d9a9e8c17f0d294f3e2fe8507107a48bc3a749299f5e24a2787c0bd01763c3a9e6c50723814f2e1d58a8aa793293451453c786aa0f0c54553c58cc21c429e1ca111382323a9e0c0bb016e08fc1248b3707c21ee415553bf9fe209aa9dec0b9016e02649db53bb817602dc13083d905554ee6233880711854ede0ac815701aa049a9d9d3b3276b40ec5a353b39e5a02f405b8077276315fc2c093af89de14429d6c75310e60df29d5c57f24aa16029d4c99104a14e9e1a58866a74b110c628464190ea190298fc3a1263e0e7a9d1c2c90fad29ae4908a6a98d71f241788c6b1f8d4e86245939f90562362943c2fd221947e665b8db523f2190c325880910e218ac3169286a3f332dc6da91f8a73b10e40bb81ac98b30d6462c539b93de2a929ccc5bf03560212892c62f22494e5e0cc8182a72b27c43408927118217440dd80c3031a0c2c49e8947187225c448a8d7102ce0d845085393949e26dc9148752a7231ebc9c6c25f0eed27663f38e548be31084218846b13b224da0c9d10f0e0a1c242f8819318c94e2e37993898906234a9c3c8e1270b20bc24088d0a7072cec00e801b003e29fa9c0c8f7069621ba9bfcbd317823e845d653758c2e240439953658e8a48a29a6c46118960e3c6d3c7fd1b4d4cc607683ef1ada39ca997cb33003a007c00d8a48a6330d4c98c531d86a60ea41c753178bf64ab2985c5071c554c161978c64a1df137487751e190461dd200ac01523c141c600a90709d8700547615189802a46228a7c015229d41be00a906ea103005484040a1802a02827c7c0151f1d41b600a906c813f005404f4047802a011a051c0150145012600a8048a0cb0054832404b802a012a585c01516151a9600a86a49f8f00547e35023802a408a002c015000933de00a8cf698e700546394085802a0212636c01518d9314600a8c5098df005463752f795e62acc972c0eb03d2472c09d91ad1262015296ac1ab033e103a236c3ab08d94b2636388bca5831f7465952bd85c60b2a959c01525654ade0d084d4a5671ff43ff8b0b14754ac6368845b11854ab635e870498af14242808c5695231cd49568a91231a4ac28d0c6490ba6191a548ccb315224682958d11118720a1c16c8c62a31b091c8c68762836f03f432381b702690b4632382d102694ab611791a0a557188431c8231239614041be838110e60d649728751122a0b7c49d529f87a611cc7e2528b802a0124023835306aa29fc7c18a34a39708ac1ab837c957f11fc55dc3d3074500e607591ce806719ac8c140298f72226a00cd1cb1979005e41392d4802b005400c8017005200cc55f8abb07b228e41ee8a7900724482941c8dd11a1) (ReplayFast.packedGroup 6 0x221e6158f29110d0f3e615809916ce19e45af83cf11d622165a183cd110d0f3e04c8b670cf22d7c40c8c2b017a02ec43687af166e0f3c4424c2b81322d9c3ce879916be2d6c33cc8e30cf127a604c8b67047e27a45a38c2b0f021e6474987769857359459d83ad047e3d343bb8c2b0f5622145af4c2b96b6359459d83ad1856388a535c73904161d42407ca6b101d30ae5ad8c2b14e2000c5a989e9168e17f411f8f4d0efe14543bb87b3166e013c2ac89fd149a3bbc482c9051e4d3bbe11f87770f662cdc0018b53168e17f4423827522d930ae0018b5313d22d1c2fe823f1e9a1dfc28a87771aca2cec1d689ff0ab230ac0278eef16bd3d3604c882316cd3bce012853e9acb02645b3882313d22d1c6b28b5f1cf22cdc02787a101322d9c78d8b4300062d4c11f877f0eee14543d58b5b0bfa3d4c2ac86b113fe3a3c5388b630fba33a2770c355230938c623f8e049acb02645b38883074e0f3c1e68b37168611fc7e249e9847e35945af8e3113d1388e6158b5e9ba3145429a86491695359604c8d6516cd27a604c8b6713d22d7c6b2c7b11fe527a604c8b6727d202e640c8dd0813302e45af8d83166621fc05c8b5f01322d0c03a87810f3e2cdc1ef8f4d13d130b61c98d6505152bce1a9903281f73b0446140b981322d0c0018b5315e602b405c8b5710f22d8c482889f15262a3454b8a4f1ef6263452380fb168e3b3c5a586bd00ca399c739870922ee11bc18591df215503ee05d80b70a0e18d443887550e9e089c3c087a1166e0f8415640b99e4e03ec04c8b4303862d6c47e80b9074e0f5c1f083e316762cdc599835304624f043c48ecd19723a1205cc0bb0172135c26c8a5b88921054494ceff117d03ee39a8099168602f405d87fd0ffe03ec5ad8b6311fa21ac43687db0f021edc9e68b46813302f405d809914b61ff471189291cf22d5c3ff8b5b0f724ecc4364929966e3b845a58e2314b602f405b807712522d5c3ff8b5b185a2d1c33287b724c64ebc2bf4c2d9c46296c4948b5701f62d8c3ff8b5b0e6a02647708b4b185a1ff405e80bb279a1f6c435888910d124a604c83831c463b847798b4b185a296c3fe800316a641645a3804f0a0e24a48a685570bfa14545ad87ab0ee924a6711892913f93d4e3d0804f079207a419885fd0e1a290c522899713fe3d14147914d0e9a396a770c00316a63b845998efb8d7a4a52494ca8f12513b8652d8e230ffa000c5a98efb16ae3b845ad86211ea62d8c4828f071eea14545a387b10ee93d4e43c8e229dc3000c5a980bd01761eac77088690eea2d8c3ed85151e0f1af43108643200e227a77dce2300062d4c35e863f14b602f405b809d0eb21ffc5ad8713168e19c43db8e59a4c649542bf4e2396be388c5af8a5b0ffa026443f87810f3e4f9252dc0991df61e0452d8b5f0f3e1e143cb8b3716ae2d6c4088d86985b1e0403a8c2d16be3c1c5ab8789166e0f6c72c8f4da76a08ea783cc2d16be39e47678b370f422d1a616c7810f3e1e143ce8b3716ae30b45a34efb94b63b9a742c7350ec5296e04c838300062d4c43c892916c62a4c5468f7b131a399c7798a1d877e4b6a494c8791c422d8a482c7dd16b61eac7a943cb87964482477c7e1126d1e9622b87350f1209247d7876281f71ffc5ad88ef1d09026604c887916761e9459b83b122422d7a04ccb3b0f4a2cdc1d8845700062d4c24f88b9017a02ec04d8099013a2d8c7838efb0fba2d6c52d886910d61e044828895143a1eac44b87b716ae2d1c39a82491252202440580fb154241f46e18dbf169e2d2c358868f1ec2195207dc45715e602e405b80ad1566270c75f92d1072a1d9c1ae835f01ea14640ab8915166603ec4a349298f5624a45ab4efb96762d8c3d28efb166d3c1e5b18b3b0f4a2cdc3ed8efb876208c41a9842b1e0e311a52dc7fd102222fc5ab8aa10e6a1e241248a5a8f4b2cec05e80bb0f4a2d6c7a687fd25ee2d7c3dc886d10d223bc3ed8b6308ae3bec9deca93188d4ed605d80b7055a087c15553b3817602dc03a888d260b0ab4155821f04754bde6148b3aa0fb1adc6df4f6189e615027a6cb3b1e9a30a45af4f4d9676115c45f87a516b61ee459d845715423bee4e189b7017602dc1d48353263a08fc15382ab044e0f947668b328f4b2cec3d28b5f076a30aa3d2cefb0f4a2ccc1f2866900e51e9677d8b3b08ae000c5a98af3015a026c04c8ab3013a07a41d987a50d621b0c35b8b4f1e9a279452184af09660b5c194870f085241f27a6cb3b0766000c5a98129143a02644ff8f4d0bfa1e6428385530a2a197409080d90d213d364db89631ef6000c5a9827325ed1e961d9800316a607a422b8dbf15422a9455389c3148e24ac1f7870d096617ec2fa87a506a64c82793c87916c53bee59d800316a62d2c35e86211df62ccc7468f159b722a846e14efb9696188459d845707ca4ef43388b470a0e3bec50d86349df7000c5a986bd131a36d44618e290c861ff45ab85150f661dd2718ce311e513b7e1a9837a9c97060c2064e258c521b1c714471180420602001c0030e2219bc33693b516bd289e46081bf0c8d1e2e3688c388e231e2c5a1871111fe3892217c42f11451e2e0018e4b0cda2d1c3c58b5f144e3c9c43f4ea18a0618d2725c78b1c4b4ecc5af478b8172000c3378e2516c61e2c5b38a1d017a1cac358807307ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc64f8ffb0ec62e5c1d58231248e370298acb6115d228a45188ce513924af422488d10ffa20ac4148e8524d606bc8e68c3ca57b0d4c5b08b2915d23cf457983ab25794c461a9892ca57b4af45cb52fd97c64bde1a986ab16fe3fec9e58b96a5b31bc4726c5310ca904d61d4835301fe03ac0f48c8f1c9a04d295ecffb16fd4a7643c8c0f11ca4a7495e88cf06424b64414926aa5b73fec5f14c7786a6188407583ad191e31dc4e052d991ca4af446787fd089221e48fe8bf110fa120c24881d3039212345e98b5f17823e4c1d4841725b24c545bf4c819902323a96cc6210e6a4b645f1851f0f0e141c3b08ed39da639f296cc7351fda2e5c960cd2715f54af643c91fd17e2188439a8b6115d221f435886e303ae49ac17b8481091e122c5e98b5f17823e4c1d4936f082e21dc50881050206246c5148f8704564abe7938642a53b21e447288d111a61b8c372882b24d7000c00e801f003629f2930c0030d6221e45f88621181e1cd41ce83a507b6224c44883dd172e016459787891eb6008c5f1854724ab15f42bf85b50a2147f647291fd1abd493e378887924aa4454927525590f219a4927c27916fd48b63348b78a4430c4c15551fd8006198436f8657119e19548dbc1d31955462e47288cea30b000c248848f16ae007400f801b20ca3b0c44983a0a29f0fe489bc2af0fb144ae37888d311b2222c2f48654a23713dc2be5119978e2fb45c5842b0fba0ef4545511180ae0ab2881c0570555432e18f8b52a17b047c32b50b7a16e195c08f811521732e747728b6aa16f2e845e3839f022642ae7728b7296a7000c5a9506ba3fa2e4282cc35b269940ce31090b68be310ac2f8406984e601a2039c78700e5403e1e191849e37188c78d4ff3893e49aa141c8b905053a1e1d993ec8d570d4c74346a78d4e02043554f67a11e42f22f8c4330be13d863cc93ce9e9b0ef494e4069917201a2794c799013901e63d0807898af00bc62b4f278086498278dc3552315046645c81189e1f01048884f0d86aa4bf2777c3a91ecd3a1e1d68e869dd302c488d4ee795ba4462569c3bd15a53b961df93369dc30ef48814edb8f3648b2767c4e521713aae27590ca9d4f17ac8354e978f124882749c81d272139e61e992d89cc30c5c8954e238bc23d826eac2212579374606c91369af3178c3ec4d658afa176c2c04d4b8006007400d801f147534a67ba8b9e9917000c00e801b003e2a02615cdd516c52d9e06c924e96c7000c00d801f003a2c2a5afcbad10f22eaa5adcb9504c230325abc0031af12d4e00e914e969730742a88bf0968f25a45124b43889222fa59fc46121152cee2158b3787523ba2599c48907392ace0278d291d9928365498a0d152d295e2109332945f03ac1d6837a8cf3106c57a46778d823662320c421114102f622b931c815b19047464099a6222982039c7352799000e04c8b67015a02f446d8b6311c62d6c52b88e7168619dc0018b3300e6311c1f28a9323fa2cda05ec09916ce02b4559867916ae1cd451780bd0f6e2d1c3dc8ded16c619dc9e64ab3945e2d8c5ad80ad14ae19dc0018b3300e60e9c1f183e516862cdc2158c4704621e6c9158a9294af02b40018b330cd219c45a58f77168d28be43c80ac8cef02b451786771e4d28be056809916ce236c47193d916c5287e20d93ef13d338e457a43f587ea15e2056c0ad1dcd241616487d2815b02b45af8003166602645b387810f0a1e5c3cf8b5716b62cdc9dd88eb167630a45a140ad96be3b9c3c08797015901d66728a4d00e9221e12c839c910b008407840b788963982056c0bd16b5000e00180ad16c619dc8de80b68cef02645b387dd1e1e2d6a236c7dd08d9000e001809916ce19dc46e88db183e3b9a33bc0b719262a540018b5701322d9c5b18d2516be238c4738b5b18922d0a282c68d08190bf625784b505fa0cd21e7c81311d602ee23c88d0816f02dc5ad800316ae1cd404c8b670176238c78780bd0f021edc74b874e817b02647868b668177000c7728b56816f02b45b1800316ae1e0c96082270fba1cd405d80b7279a2d1c05e8edb11260f3c1568dc1166d02f60568b6300062d5c3c187dd0e6a4f345a3874f09ee4b0405e80b70b020f3c6138b5e879f1ef41188b36851b1ef42c040ad9d56322a03bc7dd00eb403c31a400380ea2d1c4f4809916ce208c0018b5f1d9e1ec45a587750c4201dc59b8e7916760eb407f835307263abc6e8407781322d9c03a8b4700062d7c33c8b5b1d9e2d2c48289e9078608c43cd8ea710e60d4c3a88b3b14aa3c6c4ce92af1685000e04c8b67104601d45a3812910fa0f1c00187ad27d1000e00180bd016e01dc3ba8cdd0a5e19dc288858081370d4c1c9407593d21d6450f809916ce01d403b854918560f3c5ad888516be2cfc5a180ad166e1ecc44387fb0135027628391c08137026c03a809d00ee208c3e987d10eee1dd4279825b225614fc517859b02fe352a056c00316a607a42fe80ad15660f2402783311ea60a344cd8999132e259c15989e714e204ec8a68559155e46dc4238845032a141416f830b14ad2cfe4428b5f167e02645b388e71d312cfe4428b5f1aca2cdc04c8b671e362cec1d684791dc22cfa6b2c0bb016e01d43d983e1276a08ec156488799162216615888510fa15241e788870f8e02645b38d651ac62cea6b2c47f27e5) (ReplayFast.packedGroup 6 0x253e5e28c4715263afc73d413590f2303c5748b2916c21cd494e8c07026a238c4458c150f06253c6d88be30a0e17f49308bf10caa14542a989fd149a339403a8f7d196a473431e87e10fbe4b56312822b18b536c643c929d026a238c607894f180e222444588e717a630546d88bfd257a3bac2bb858125b6178427985470cae4b5434881cd01b249ac022934d0102020c0c0844725ed4d360e6926b01b220ac46c934d09161fec03f8180a5ab222c32b887911ce2f4c4718c0710fa16c4357807f0ff64d34464882b0f9e4b549358bc1023e045420b835516be2dfc1d4844b209d4d3646c87d303a60c6493552db97a6301c34b868f209a067c35785bf25b64c462f487d0a5b74b6c32b852d039a0364935818125fb011497bc48b0586102a96dc515181e1e0c39a8bf10a8e136c96d8a1b196e39ea96dc621009a1e0c39a8b6116522ba47198e731cfa47345bf80ed18ae015c5cb8331077a0a3c4c98cb71b6a1d9c3218ccb0d7e3c3a95ed2770d2e1a3c0cf85b70d5d49de2ec85ad0c394986310924f8a3e17f47be4eeb9c2e1a5c347819f0b761aba6d8c8790f0636c432a8bf10d661c4c94a8be316fe493c50d8a2119ca36d46498a41231e1c2438280f503b617bc7f68577172e13dc775524fa52a2dfc9988b61165239f48e684f718ae15f42bb804d00ae17bc5cb870506620ef49fc8a429b63188c3c1873516c22ca428a8db1175a493c5f886b326623d643218a291b7229346728a431cfa47343828c57106a32ca927c6230cae445407a924e9b63145431187830e6a2ca45748353075236c446c844924c249dc35986b917e2195c07a936f07222f044e089c51386122c6838a5d13ca49ac8aa876126964b644018a511efa2f8a93bc73506a6498422483a90c462d845948ae924ee2fc432b80f526de0e445e089c70916291c9358ec925b22f8a93bc6230f061cd47ac8643100228a45188ce5139239f42808f3ca4c3188c0e9865717e21acc4964db18a2a188c3fe85e910561d849358a5914be33944f68e3316fe36c43598bf1022a195a6d8cdb10cae190c5f84db181ea04543268bf0929f21e44718c1511ce2f4c445888d1112301c39a887d0d62232c463894f0de21ba4379926b17fa188c6d8839f16be0d4c4918b7f130a28fc4f089b31d922f8c7238bc115f638fc5cb81db1fd9248e0f489231c6536c631180f51b62493e5bf8e33168e05026d8c6230e6a441c5af936f1c8e2f024a7c6b110f230543c18bd3180e2fc494c8be3129e03d40ea915d145228b45188db919ca26644b48a4302822dfc92792771b61493e1d483bd175a2e5c1ce805704ba42149354db1a49e03748188159172e01346d8524f9ce62fc28a7c25d0739050607583bf0281081e10282070342015c0aa494f90f22ba45948b6117a61ac443e839f129e2d7a723c003058e3f1a502c1a7088d253e1d483530c421cd498c887714223fc42918521123628a4225845308aa45744a380970206327c48a89a70456253c1bc413590f24a746078a05026a31f256dc3db0826088c136413590f2301c39a887d0892391c5af835315b64ecc09a8bd3090249ac2e1881f119e1ac43788bf10c42453a09ad3b30892127c20b8bc1091649ac40f88cf0d621bc42f18bf1026a2dfc3898be3156e1edc7fd834d207d453e43b93190e26272429092bd17c53fc6310892d10ee148c29089c91e792b6e43e88790e6a301c7238b5f1b8a204c0eb8ff124d63e6c2408adb17a53fc63588879266e178c5f887d10fb61c4c97e4adb9b8a075c358881306a61cd424f83a9092602a418c87d30fb62a2c5cb87b91f323e9497b8ffb17e22dfc37480eb17fa2b6c1bd4e47889221e4248847f091e12249358bd31782207c20b924f06aa233c5f885e30c4221dc4ea914e940b21e494e8c07181e30545028bad25b64c44723847f09124e42723c879181e4a746038c15140a2eb496d9311082a491c72388d111a61ff4414926124d609b40ea8ff1073e2f041eb934ca5b70f6c96d88d111a60e741cf8829276b075486552dba48e21e47238bf10892124423f848924d62f4c5e08829119e09e43588b7f25324b6a988c879181e4a746038c15140a2eb45cb9311089211fc2448bd317820ef4885cafb0716442a988c879172e08c4607929d180e30545028bad248e391c3c188d111a61ff4414926124d608fc13681d503a23a14111839f14b2104c1d38d071f0e2f02923c48f24e1391e99b918511a220ac9884a0590f21e0c39a83531c8e2fc49238a05172e09241d5823115160de44dc899914ba0a1c41b8762a48f4cdc43c9247262249ac9d9c483091a4e465e984171781491e415924711a22f04240934d882e2f4a502c8791c8e2fc499b934d1056491c4688bc1090228145e9534d90f24c449358483091a2f4c5028bc0a66f1bc4699531190f2234c89586f324d5491e2459270940b0ea439a844b04f22dfc3348ffb17c6141c2fe8a050a2a195432c86e901ea2ff4311936e940b1e0c39a855313fa27ec5028a4d196e24ac3a78761106e12b2723c7830e6a491c46988cf08921ff4190882924d6120c2468bd3178204d420b8b7f15562e5c7fd8be30a3e141c2fe8e470ec1491e31083530e6a1ac498885230a42491c4c1531587c6134a923c6b125322f8c31087830e6a2d845748c931332297498a8e8d22ba)) (q (ReplayFast.packedGroup 6 0x31ce0018c7280b3000c02c405b8006016a655c00319550216001808498db000c6364c5180063142637c00318dd525e43c8c1516fe2f8c5e98b970ce200a2a4ac6250c4e30f2a49c003081610341608177010952463d6881b291f14cc3bc548d80062d4c00d801f003a012c3bc4eb387b23acaa45c2ef047552261ec91069e830efc7a0520b8006007c9054f8d80061bb43778f8ca90f244463183571dc1521646890cb0749520e60b8457179d04963298124a9032e941248c00a8ff0ed4440547d8e5a1cc42db861aa4731c141f79238a8f7000c3d8857b0aee19c402c5479800631443e9484d8caa197433381209097212c426520f8006007c90751b780060e843bd91b70eed51de43e9448a8eb3f2441e54738bca463634b84a90d1e409e0cf8d548943075c8134435875609243c4873504621d4c5258a55196e31544ce891b1d0a1d9c1c78393231a0a1c1bc837d0baa06fc16b84a1032a250c21a5471804600842888083047551be7608e84a8db1ffc07d83f0a8d7115c46154698fae1f4418d82caa3630cbc8d854678006007400d801f1469519618c82caa8c7297455187ff1ccd518612487950ecd00a61f088fd0051517e2f084f30b3525260018591010a1a740b8869082bf1ecc3bb40e398c62444071815f129133463da8cd0a8bb04741d2545b905e23626aac1cd1aa95166190945786321f4aa2ac1770821514e36e8e4ca2071eec88154518b5a16e43e8544f83ae073c348544d92024e9aa25c34b207d512660f887ea88f10b419784aca5c324dc4a1835325c151160ff8730a887267c49b53258d0a1a040de9324a883207c467543f8f7621baa1ec34909b150ee0eb872ea873046c04f543795263dec73e543583a6036aa19c7db0bde2192a18c6bd0e2618845508a9f154a3dec6dc8a8f148e39f47398643113e228c9568509032a148c3f49238a85f21b443385ef0fb63bd43824e599cb250b6001829f00b150ae1f29030a853219484ec5d92139509e230835b072d4a9e2838799254e4702a12c10d013d508e1ed8fc4a8430f5ca0e541f913e35ec6df541d83aa075c1cf541b85c20d32a0cc0030e3207f4811886aa82f097470254159d9201d452054138cca388aa08cf471af64fbaa07c2690eed5036230940b94222a7c46253d98cca4f62a04c1d70eee1dd4a03c5e716ad501600185990b2205dc0bf808518d60282a01d3ef1af633faa00ca8f27dd38664c689eb118222f4340830b0ba238629ffc5990a7d37661f18dd8a7fb000c3db86170cd6460c39483e307c201649fdd26327f315fc2778df8a7db141c28f87871b5d4fa63108e1ca7cb1edc3358576a7b331142af53cf8d661c129e6c3a91ca14f165e68bcf178e1cd43ee93c18c424eee93e889ea5b72ef45c28bbb167a2e6c582846ca5b308c45c250b796062e0a7f5c3a9077a2e0a7bec1d309253ad634b868f033e06022afc8790caa195c4a788890abe3bac95e8f7d0bc2388c27985811d6a23640e98b57230a39ec18c83131fd6044402b9065044a08f417892d89fd7000c32a84f30bc2195c4a7888d111221e496d80591ba200841528691047616c47b8c07f0d5d3ad600188790caa195c4a7855f1dd6222495e8f7d1c4616042f0888d11ce03d431f813511923ad4052811f022a073402c86910b221f3c357841300fe0d447b8934d1f2642dc78b8a931fd61f745e7534d8fba2ef27b8cf711f2642dc7f58b6f17620eb40758a569fd7270c4db842b07523fac59b4eb5905639ea6aac0d90301253e00188d3236e233a2afc1350caa145443c88e7111a35545498eb50abe4fc42f4894e9d6b3554549865701ea195431f85e109e6166c04080830b66111c96c88c90f9e20ac2058e7b023e045475a52fd8766112c2e552d991b21f4c0e983191cf5355644f87dd1c422f3a4a7c657129e39ec08a87db1aa9157e09a8f7d0cae223444488e70a2a227c5498a4f13fe3afc2af894f25fa39ec2f492d90fb22a1c542934d18024ece6058bdd1c871e642838e42a69b37049a6936f8f0e1e0c5ef534d8e6a1d3c3b3823f054a141c5c452fd8cae03d431f81d3023e04540e688d90f96104c75ac9b71ef63e4c85b8eb5253b2dbc92e8bc89d6b10ac7b183a908960dec0758b6c9cf7000c00d8ec2929f20ac96988d88abf157c09a88e7113e2a4c4448515129e14c4296861d0a22160409a88e7129e26dc75f8d55222a015c73d8bcd174e2e442158231166d39ee75a92fc9aab3afc7bd813511ce4dbc9c887350f0639ea2afc1351efa21e43538657111a239c28a80810106111c94e8d550a5a157c9a680a503a604540e6835111b210343fe87d7113e2a1c7308a9305463dec75f939125fb1cd497e534d800602044738657111a081497b92db269a006a9d0c73518a54e465e68a1d16f14dbe5e78a1d16f54d369cf88c90fa14bf63b087890f062e4a96dc0031d86419496d8120a5ef044407881588abf157c2b285c0a5b746148544d558c3e35542e0529da5b2176c29b850f0b813df600186571112239c43c8eeb257a1a5c34781cd01b2067c82686af030216fc7be929d0b0214c429692fd1d854a764738515026a253e4a78c0b00e62f7a7bec00327e24e8c9d085e9003e41924a7c7dd129e30045e68bdd188e36c62fe87990a0e2a4c4ff8552929f1f7439a8783129e02763c187350139) (ReplayFast.packedGroup 6 0x3b0c5a983a4abbf11845d555dd978211845d655b3978211445e955af803606029afcaa5148e4d7c7648bc4961f56bc58784f10fae516461a84090d2e075cad955db85821f5a790cc171e423072aebc6e92bae32ac46755d997e22eb45798b7eabaf1ba432a4b0f9bf22c3aaead4590582574e3e987d70b2e20c2ae8c4090d2d573e0e98e7aab9b0094ad28ea703ae007aae5c6870fa217ac41855c99cce2ed2ae3c21d28cd411621090451e2d3436686801aab4b008c2cc95a4ab8b08745e155c398122f544918b80ab831a7404255bf8c422fc2adeca8d131a21fc45f8c1aab5b029cad655bb976a03fc5b655b98642233aadbc87f2b3d12ee25d84bd0e6156d611280a0a88b23b4a224c7797de2eac63b8b7cab6717ac00f55af961e56bc343956f03ae37e40128ea7003d56bead78b0e9557105c5555045a08a0fe2ad8c735238156be70b8df900465692a73c32129cd56b6054849c95572f045d68bd3181e30545558b96ab4b569434b55ab86925602ad4ca5319ea569e43f8e7d17dd56960cf81cf03014d7e5d48b9326be2f3aabcd549182d2c3e5878e170fae102434a55698f6e1ec44185039a072006a587d569161d55ae60d8c192af23032587ce172ad655bc5878ea70d1d2c3e70b8b0f0d29568e00d85e327a13dfe1d58f7eaa0f0d54a8355a18cba19543348dd0ab3f2efc60d806917294c3625e930cab3b2f0460e8069172d566e5df835507f500060008ab8ab330d5420b83faab2f02a42495595875e2ebaac9c51f1b5d5646373958f803e006c832558d8a6e012aac5c0d90245562654a887f27de2f42ac3c42b1e99101620288b6ab0b006c013558398422eac1d48bd0961f007c00d8b0f0a21560647b886aaabf06746aa40d781ae557a4eacd9f13aa21daabfc74f23ca324caaa8a9527dd55f606c8dd12abe0562abdcc3727dd55e60e18c12aaef143c2898023161d15b62b685b50a2555a6ab4944f28b20072abac31d05870b0c11255738916123400e557187762202202c4050d290f2e5cc83cb17a955be19087d0aadb2404435556b83ae073c34955698b2e1f44a71868eaacf558cab2c21d1781558e10e8bc3177655860e18bbcaabf066c0c053798bc64de2aaec3551b3d556e0aa8157034203c2aaccbbd179e300c13c8b7aaaaf18845f65481a9022e3aa60c47f298155563108bb4aaa71bb4349555190fe306aaa7cb2916c2303c5cb8bad086b0d4c21a554d983a2fc435e8c06aa97300435e8beaaa932d945968b99182211b45d75547982e2fb435e8c02aa8b302c28f8bdeaa8739f45f9554197de1af4602553f868a0bd2a9ec43f010954ee61e838eaa7302142c8906caa6f074c0e68412aa6b0c7424d55338a3e18842a982b3135154c60408083088954be11883bd0515117e480944488bb117422f8c38aa5b077c38481c1027154ae37086dd29cb0074a7255298b6a16ec3995527867e549623d84d6aa470d2c3d782aaa5ab32d48e6863d25aa18d2a90cc7308821a8434d806708e605f426884d507aa080a056ca29138202b2a8fc815102e39eaa8ece7d0c6a188c5f3551b8a1615ec2d684f49baf185c6eb551986c62612a8bc0dd02b1545608d865caa27195432b853d022a39ea863c1e703d2431aa88c3170fb111c64ee8470a1ab058486a550f863a09aaa86ce170af5542e24886e511b1517613483a528ba194c839550987361dfaa83c4210c82541682283faaa070f541d1528390424a0aa80c25d074553fe37192eaa91f20b4a4754fd8bce2362a7dc5990fa13c6e0758bb11e362f4aa7cc53b0095517605583a528ba530ca7980468157124405554f787b201740a84fab8a7a3eac242848716c553d6865877aa9c314f423e847b29c153ce29d877ea9e30f4c68b54ef88e61032a75c26107a61ebca7554ed99ee22daa75d1b727e553a608f94dca9cf0c4c43554e58036007c53a54e38bd6075c190801c81d3078c07454dfa9be0e82a70c01d29a9537e3bf94dd904e209473d54db90da2194176834ca9b31bcc08f87730cb9535e2cc9468a9ab14ec29e94d38036012aa68c1a30401533e00f801b003a2a0aa66c26923121972a65c943125e0152a64c41b0b9652ac4f154c785560aa41748350a98b176c29f54c3905a20bc73d54c19216233aa5fc05d02ad421e843865c92931b6c4a454bd902e0d04434496d92da1c2aa5dc621125952e6188834ea96f0f546c454b59f36234440f8e7aa95f1a4434781770b2202123afc4570ebe52ba79ec9c3130e1cec79e438b895a0e2c1bc54b387ba0f6c02c5021887a4082a58c8df1abd0eee1dd8b6f076a2daa1ddc3cd07762e72911c73324461ca287ec50721fa4f3aa57c8bf26ce2a7a7e4ce5b1f924fbaa56c48f28b552ae54788a2a9532bec39a8d26a1d31ddc874877a858b0b1400e54a78f6a14faa52c82f11a1528e225931ca943217c396549f887210dc042549d887e10f4042549b88e60e729efc2df27bd4d0e16d9342a9331024a3253a58f0a1e7c5c8400380064e92635c00318d54e660019398a5e3000c978401580060052838c00320e13b0e0018ec2a313000c8c4506f800641ba840c003210141b6001906c803b000c00e401b8006006a00fc003003d421e00190869f57000c7d546a580061a927e3c0031f8d408e0019022800b000c0024e018006380267bc00319ed))) (q (q (ReplayFast.packedGroup 6 0x1be45878fe90ad915c600f817d0d2d15b628684f10b76144c3da87ad0ada1e04adb456d89e215b4b5f8c728adb143427885bb2d82231c3c085130f6a56da286c6f9161e15b42868c670ada143437c84f10b761444b568e170d2e1a8401196c32d71143627886f90ada2c3c61f8e1709e216ec28886f90ada1a5c35080232d86060405396831c2e13c42dd85110df215b434b80230d425b0c0c081c5014a1a6c28685130ade19546aa8c73004a2c3c3c08c3518be214c17296b10ae15b0e70b84f10ada576c6394435964a2d746068435172915b637c8b0f0ada5b0c80f8eea8adb13c42dd85110046144c2b7856d1c2e1be427b87811dd61a5c34e96c32d8206040e2873111d221fcb0356c389e216ec28886f91dd61a7470b86970046144c2b7856d2d82060405381c50e623634b4156c189e216ec37c8eeb0d3a0214b5fce172bb55af62158bd0ad7741748cd56af91465abab5cc181014e5a0a51ec73514795adeab295c52cc635ecae456b58096011c32d56b190fe592a11cd49f05823f8411c8349293e0bd29bcc7b10a251be69bc84f10d0e5ac437c86e90dce5ad43d89682ad6b13c4b59c5bb0a25416ea4f840e8df31be437786ed09e21a1c2dd905b0a211be6b58937909e216ecb5986f90a261ec4ae556b389e21a1c6fc96232d515ac627893790b765ab63db8512ac432ecc5c48bdd173e3e8c5e255a7980e2ee49038bcaaae30c6cb104435886a2eaaaa8d23f15254de6b5684f10d0e13dc3c08c3526f2588c3fe96ab2aa2007a2b8d46900fe1e046c6881109aa144c078856f0ae21eec0a8826d074a55c2aa8c6ef0d62554445e8aa11ef6569ab57c87f18315ab66fc84f0ad571b9c375801ead531b5c36d801ead4f0c5c1ce56a588160c3c26856a38686135214bc3d3052e3812a50d4a10e5514163108bee89e314142789670ad4310ac75e569f81fe026ab4ecbab08ae2f42b4cc6211c515a5e61283b9876a0ee45c356898bba17ac4355671883a4dec82dd623003d3e3e5f68ba924f62dea7b5c8e31f3515768328f8e8a0b141482d8e172d011416b44905b161e21e428296990d1d1416b4e8b0f20b63f8427b87810a0a157437496971ed51416b4e8b0f20b63f84b44850527a259c4b3f569dad121edc2874c7d91c631f2b4dd3a30d1a3c8ab4cc5af29255a06b408694ad2f1bbc0bf8a692b455a560238049074e0ebc1d18a7e999305f420948c78f5a33222aed037161e231c411855d1fbe14fab49c5e70bd61dfab48c2c304ca0072b47c231172d520ea418ba8ad1b2f3422b8ba699931ebc6644f6b9476009c53e8a830e6a1f747b58e7cad17007413182c2ad13416c70b93d10f024e8c43f8a78ad0f05f436d869285870b0c00e5685a746028cb41c7d12c4620c2b40c4070fad592673087d28247592409146f981521be2b3fc0a10146027c03d567d981e30545cb8bd3175a59ee3ff87a4ace759cc60e567984d20e72569cb9915a62f52b3ad67505064b6ab3bd3cd170d59d67c98bc1181e30545cb8bad2bba09243ff8c4b07563b12780d62326f63c02b39cbc31822305c5cc8bd5248a2ebab38c7b10a1d59be5c88afb179959b661b874e943f1f7450f566b8c423e12569c7dd15a5339e5d98bb917762ef46738bb495572aac5e9501f91ca407ab34cce51cf9599e6958d7b1e8d59963ff8f469f4709247d1566391461084b30ce211761597e2109632acbb044c73d516b99fe45ac45e565b90c2135ab2ccbb308a22f12b2bcb531cf60e8ab2ac2831779594e06c8046aca30acc53b519ba3362f0ab27cbbb08a22f32b24c1d52c91593622b8bb0ac97550460d5649839a1a4aaf7d61d11795726af78f472b922ee29bdc59726f5591e15d833d05e959161628224ac87011c0248abaa2d745ac5e756419916519c67f94e4ac27029cb0986eb0d2158feb1e86db2c261a42b1ec5970dae1a3aadac7d3219656d4418563b97d63a345bc43f787ee335c4fd563996f62ea4aa28fb2ac6f211416c883c99cf17f428f8e7d19ce154ab1acf17176958ce2158bb0ac630a840a7502b833a40aa14bc297099d58be5cf8e29174d4ade0d392b6ac5b423c5a8562b89a213541ef8fdcac532f3c2258ba8ac4f0d6c5d5562596c641cc5855571aae22efc60d8bef17562f445be8f3f8c420d6c79f40d581aa011a82dcdf91c2e416c34756238fa20c6c3eb5621862e1dfab0fc3af078e2daab0ed61b0ffe2ea47fb8bbcac372eec7fb8ba680f7006c03d4f21832e3c8203dd26b1a96007403d94e4ac330aecb0c80a0a0b737e42888e170102020c82d508990564222b0cc2570449585e5f88d2d16fd585611a8224ac27029441895ecac230294418560f83e640c2b06cf171779582e415960985761f4a0bdc17b013d581e60c8c0d2b62304a463cfe9206e3a6437788c726c61f4c18b8b62abc35784ac5c25d073a0e941ec958aac0b20bc12f877eac07070c5d4560183862f3aaffc9d107ed57f65d88457173557ee0fb9374abf345141fc43ff88420ffaafbc2c50fa5416e34a905b004251a2af6c17102f657b404255f58f4a4e0aaf9d095110157c67608f46abdf2f545e38e671795035e34780d70d293326664926f0f8957b68af809eabd72fc46078e2917c557a61cf839d008e098c73d55e784622e0a06bc1d101ad57964c68ed6abc709a41d255e18036) (ReplayFast.packedGroup 6 0x1cd45268a8f196a5bf4894901b045624dc49d8a07225a161c5088359122a146427656d793b221c4750566d86da18e2ae8c6152e0556f649b90e31286202cade48599e5a3064606873504721eec5f087810a0e2164ae891290fd259b2ae8cae5164a2d745df83550e6a57445498a4f1ef6261c4ec8cb50c4e18941158915127603b479855d19e2e2efa42ccf2d183208e43dd8be1181a2d745928ae50d621e04b828c052dae215c42c87f12ba2408ab6bd6d72d455c1628387350d821b0cb8e80732e0a1fa454992d5949e3dec96a57058e6a44a480d89371286202cb788a59153e3a1418388beade3141c5268ce525a95b5e42482390f762f842838c0d0e6a2d745928ae50f020b341a396af086e2f447108a93149e3dec4ec92d4ad7b18f431a80ed1c9d5abe16093db057e29e2ae8d5c10e5e06643485521a71e548400e54d7804a535aa90c8172bed50d678b8bb8857f08d415f82f4a80701442ad53e387be07fc26c53c7837a1b4a91ccbbb1a562f3281acbb31a562f126a2c5912745316eb609435003521262cc938f2a0615c2121c1770d2d08e611c87ed1e5a316c5df8c19047221243ed8c0d0f8a1fc481187ef048608745df940317a22e5460695c103fa4dd43368b7d08424f1a121c189172a1ac45df8c190e6a2d745928ae50a921e046a28c050d7a1b04361971d07fa438c1214d458d625c14b788bd098b73cb411c88330fe2408c3f787c5181a2e5460c8d4503121f6c39a8b5d164a2b942a4878118b6301444f971d07fa2a4c5468a9718c63afc4c68a47142e091c6cc96ae98b730345ca87812b825a8c36a96d7046230645e8971b2d7a48cc62d4d4583121f6c39a8b5d164a2b943c086b12d46301436086c3113e5c741fe8a9318c63afc1238c38886b31cc1a4952084731f1443d84f12e1e3cb421a88f719ee22dc9c78c730d36046411c44359e5a1f1443d9035172a2f4421a8d45177d10d63e28f2d10f640d4278970f113a152441983ed24724f8c60284352a7a075c242938f24154f8e36d86d72e4d48e6796887b0f8a13c4b8783ed206a22742a4883327c6301421a95d12a7910d65ca8bd1181a2d745728bab2d3a10d412483530f4a4c7428488091382271c6838a471dc248e281ac6b127c6592c81a84f12e1e5cac47b8cf7116e0874639823984722efab95c6b127c6592c27896c32e5208745df5729adfe10f416093db14f23f848af95d1082205f457b54fba10253ec53c55d1890e12149058597102a57443ea5727aa06482ab92c17f2d82348c20986eb058e006ab57cc390c024dcc3854c5b98321cd45ae8b2515ca2fbc31096af0e6a4bec4db93932386261c1c0850106b2316ab91d3a31fc21644a4f4239ae4208e2b57d6fd186e5aba738c07118c6286473851eb9012148c3b04e719872180473851bd949e291cb864425847e0e72121c7350486202c7d78246848730e44a389f704850ff674b87e92379090e4d08c63031247ac21286af15262a343488ebf19ae056c12182b507f95c8623a8477241540d640a860d0a6240d2b8fc487090a482ab8ec7e7237a5bf2b8dce97186e49a2b78cbbf08361ac439a8b5d164a2b943c0867d1146599c5498a8d0bae202c52789c32dfa3e8c5d596f117de1b443108c39130a28241b183610b0e2444793850112fd5b0e2cc96c2adaf05dcb6b571980a60a3ab8bd49f29255c561b18f26ae2702c405984b2a41f006c90757118b8e1d82b87c7ed0b22184c34f85c0ae1b1c2438293731286285430085090b4e1d3ab85c21d177154f6a4990212a795c2650a86008df3408c37c5707a04231cab81c7ef09e25c0ab78c6170cbe35ac08f951f2e0e1fc442b96f0ae0f195432b85310a5a0474afb96b4848f091c4058e84ae0b185c48096bf0fe21532b5fc08503fa5afab81c7ef0b221a642e05701808601043b356ff98e652ba9f1c7ed0d3623d430b88b72d5a1ca40d1866d0d221a3c0e2859119ee080276ac5910b810cae19593e28a1b1e0427b8ed50a19090e00882430a4a1d9ab7ec5090fce1d3ab7dc1e70e1d5be60ff8dd6adef0714b7ac19904015bce30b865f0e515bc6ae08728a23f202488f56ef823a14b402556ed8c2a0212b75c5fd17c95ba60878046adbf1cec3b055d3a6925b7c13195d28acf19742b38656adcf067c34b56e58fb64322b71c3af173d5b860ba86908c07248450c8602a193274c55090c8adbf088c9a456dd88420d541fc46038aae15642d28602997332e41bd56db8842384ab6cd49f29dd5b5ea4f86950f9a1042b6ac8c1117a520c3ff968cada710dc173840aad3b5a7460d56d1a00e3882ad1d5a3192d5b3e3769440ad9b2f8c28f8bf0ad97121c242801cad9351640eb920aad8f166427a87d10bd25a0ab62d3a3059208942cb87d3063e20c26cbcd97117d5b0e29684f4ad8305fc64b9249081a1a5cae081ab0b621abab58d2492d615afeae096acad731ca4265872aad63005420656ad8e5e15cc396520b8036482ab51d5c1295d3ff6a2c8ffcab831a64ae055b78cc6117aa81d4591ee14de6711865c9ee3205c7234e1b803e39ec70d4c6788e6540a61ac4752d450cde4a189ab066d2c3e2c9801e9567020c7b849a3922a268a463c3ab06a6092455946f98a9a02122b6c2ef088d0af634b817f057a0ae402585370ae113c6286856d09e216ec9bc456d8a1a)) (q (ReplayFast.packedGroup 6 0x49dc74f91bf977e43ae86990ea9d3f4f449d196c714f10fd65f7954118261ffc602869f18e618847ac85150af217bc93b861d255a177c52087d521a60b045df419b801a1f043df962b14f648f41ef80570cce066c00687bf0cce3cb46098c0d0f8258ac53d923d07be015c27891bf2d5a0fd45258f01196e49dc74f8a8887eb00343e087bf2c5629ec91e8f2d181a13c48df96c30cce304c3ff83df00ae3c049bd92770b220fd4b098a5d24162a8c7fe9459177e441cb9b51bfad86199c60987ff07be015c34f8c7319ee0d1415f96af14f22efc088815502ae3fe40f98d230036187473c8579175614548df8c4aa51f03d40ab419b8fe6314435081f902b2055c0cd928ead5b10ec67b84430b221a5406b8d5502a92b3e11d82a3067e12fc418953d159d4a3e691861d0d2a1a4470b928eaa4f17043029682a47b0f7c02b869b11f207fc3368ddb2d5a48f436b86db276e549c73d573987de315a53dd62b001a1f0413987bf1e5a30346098bd114f610542738c6f21c1139e3ff8735164a2b945df845106aa3d1c5508a9f136e3afc4c389d107e22a24273959b07f203441098301123a26444d38251240a2cda870c4f1293a1a7c2c88d451daa4f442b184f514f129ee0068f2d182630343ff873517a22d74592962b0f025d04484833b0fb631440c486a1205e2efc1aa8f471542293c4c38cb314f61d3a19dc00d182630343ff873517a22c94572962b0f8213c445b8c730d425cec166833b2d8e2efc15f8451082e0d547a3973914f22a7c75f8987017e27441f88a8909ce0fe4109830121c15d060068c13181a1ffc3df87c100ae58ac3c0869b0cda5d143ed8c510fea5d245df8f4715422a8c5278ebf1e8a5d02ba4c177295e1b5c36d920b2e8f0b1c2085745ac561a6c6068735001a304c3df84f1116e5cd4b63963d2c7e482c7fe8bbf06aa5ce45278ebf130e2a241fa86210a2a1c5cad58beeae875ce45de502f82ee40bca2a5741907a17bc1fac7810e6a1ffc28683f4ae7f1cd43ff8cb31496293465b8a6f0ec23f5441e573d87822f3219dc7f5150a0ceca3c87d70bca20c2b9dcc730fea1a7caea953cae73114420b835521915cde6258baaae6b184476a5519aa321caab99c1c318055cc632a852d07a65cb658f88872cfd5ca654382a2accb0bbc7fe562b801a3cb4ab555d1982a2f4cb328bc0ab57197c32a55198ac61952a7dc7db2ba953b634c86110e5150665f681c317e1471e21d84752c5610328bfc7db2a05457e49b912d2a322432006c00d22a33cb460d51398582104283bc75319862cda593c1d722a129ee3138c5694c70d54a05485fa8aa05dc18c840c90b30d544c247f98686205ca0c42b98572102a37cc9c1071d12c63f6938f096222dc34a841d2d02588c22195ae89631fb42c894ec88cb1fe422088b6880b007c53d4239a93e11d426a40c7949a341c89c8a10801b119444e82390f7620cc3c0800d1e5a30345f08735018e10145df885909622a845528a47149e141c65a874f05ba2c9457283550456261c896862114c62fbc3f586d5221e3012258c405177e1fb467f8ff711821be45e88bab089223dc1a583d3283a22dcb4484d70dfa441c2219076880b1fb427884b1164e164476a93d110be214420294fa964f1fb4a4e9493271e5b22063c2390f763cb45f08c0d001a11943c0915f177e21645938aa1153e36e44e8969917de1a44347815b1c46031c47b8bd108a25662593d3eb177e1fb467f8ff7117a23045e88bab0ffa112447b834b07a6221c26b839d271e1f4c3488a79038a2c9a42cc50716ba2b9444e883318e61a8434d8713059a30145f7885915422a7c5528f7b00ea291c31e910f0e12064488e485999fe21645e8515fae5a5bfa258cc730d0e576a1bad49d116d003623287ed0d623cb46068735001a55045f7869b11ea574431093eb116e105467b8bd12e522efc1aa8451130e4322006cf2d181a119435887ed04721eec00693eb0d221a3c2c88e23018e213caf6952114f2036432e40c78d1e164434893eb0fda22dc67b819d0cba5ca46aa400d8f762f843588507164a2b943c0867d0d3e31cc34d8c050d865cb45df800d018e1124228846117a2457c5d540c78e6a22fc5508a9f149e3dec75f89d10ea618f431a8e85018e21d4312820b12320dd4076897122fd00363588c730f762f8434d8c050d861b0416687350a0e2d745928ae504e620cc3c087fd1176202c49e8097187225c44d389b1066a56ac5e8800d13a6293c7bd8753238e18d2006d72d177e0b343dd8be10a0e2c9457287810cfa0d5420b972f07f2278c15a800d096156ae34d8c730d3e1fb4ad544b1882e566425881e702d15cbe5268a11238e1d4ab96c3470fda212421e96aeae57056cacc55abab564e3c30c572786aa2ee2b87cbd70d7a2f6aadec0b501621c3a8afccf707a6373a42cc7f1117a23047fb87fd08922eac8af83d3163e29e42cc906c8df322f44608cff1fee1ff42248bd10df22eaa2acc0b5015e2d2428f855888cb216411c87bb0f0219f47968ae5164a2d746068be118321cd42838ea92e0628a454f88bd11821ff4b878bbf08ca5c740398f170fd22a4cade8f7b01da18f237cc3d306961eecae8890109ae13440fe81f703fe021437c805b05de183c151825d16a55c3e2248c1917c201ccb4c87db17de5c94a7d57038a0e) (q (ReplayFast.packedGroup 6 0x285cb738c4eae8740bc796884f091612349058857271d213e796902f109e5d0c79792831f195d0e796902f109e5d0c7c697458fda5162ba1cf2f205d33f624184812e85213e796902f109e23ac67e8f3b1f1a40bc47596ad904223429e5c35b08424f2a67ecf2d109e40bc2418481241623acb674a17a0464e3a427d02f19fa3cb46028bbf18322f4420d8c0d0e6a2c945728833205e1e044518a93151a2a5c5278f7b1b723afc52396fd109e5ab45f78e7d0c4239cc2838501130a332c062836106b624445d58a172e8a5d32427c78118321cd45df8bd1083630144518a93149e5bf454b8a471d7e36e47bd8a8d164a2b94419884f2e963f7c5f78e7d0c4239cc2838501130a332c06283611222285cba6c601268e1ac4382574b909e215c3c08c19177e2f4420d88a31526270c5ae8b2515ca11248af8be10f762e547d18bab0922123c821920aa2bf1cd44518a93149e5bf45468cd71ef6141c65a80730c6a18f43f488750c4a0fec1fc818d041a457aba4cfa317555d16248848f2e875b3c90549d788362a3c4e893ef13ae0fe2ba0c48f24155cee1ad8a108ab32d542ac8b44a96b1224a5a9484ad5b1ba4b5694990ace5b3c9a388212b9d5cd65eb862110b15b265dd8bb51766555471456ad8dd25264b679347104258ac70d567186b60feab23c48f11a158fe248926aac571ba40e981cf0d2e159c9bc55f387be135aac5c48b21020282aa0c5992ce154f63c095f2aa3340d45f154998dd2233a9bdcbf1178e34ac5da52d78222011a8dfcbcb1a562ee28a8c8cb29321a5a870c6e90cce5ad4088856699fb204c67e505794ba3d144018e8505f620fa817c00d22a13d9e3ef8f67126d15ce2b981589ecf472c1be912d0e9a18e274fcf6722b92b3e0728c56864f1f7cb5e429d836607b214bcf4121c1066e1df8a4d19ca341c03a8cb31c66473462b80d390ea4552006d057181a0034609819b16fa58ac3e082730f020c9c602829718a21fd4350829d000606243ed87ff0e6a2d7459280d3177e12f431286271c4e292c4c688bd0d624fac5674e278e6a3a7a567cb5d164a2b9435886c10d861a3c348859702e205d49058a7905ee082461d44bd86aa0cee4c28a1b1c65034e07581890fb61cd45ae8b2515ca19f40bb94af29de1ac45d5833b17de18847158e8d01a628a219dcd230d2a5c8496b429d98262f4414e953d177d0a7662886a12a310a5e19d84f1064e415c606800d18261ffc39a962b0f82389c25e8bbf2a82415c00687c12c560c9c278833b1c4e12f45df8c0d18261ffc39a8b5d164a066c3df87812d862b3c14e80810312110cb0982970d6243ac45e86271542293c74fccb318ae1d3a25ece9f0b3212f2567c00d20ae304c3f087df1c4e0cec24f84f1064e30343ff873516ba2b940cd962b0f7e15243e082730f0218fcb6184bd177e0a7404081890886584c038893f052e27e44d8937b0d62482c87588bd05ee18945508aa306663afc7a28a89108a171c292429dac56003414e8acf19ed0a7600687bf09e25b0c3e08f0126f61644b09808504060a5c90583452d92591c14e84ce897b3a7c2c884bc9c4f066c82b8b7d064e0cec2788c0d001a304c3ff87352c561efc3e0869f18e61a8471396ad19ee0d140798bbf057e55041aa8b5d164a1e04b61902f14f22eac05f83ad18962a8454f89b7018e01d4870cdff18ad0cee193800d20ae304c606962b0f8209cc3df890917a20cec20a90e109cd389e0cd905716fa0c9c2788c0d001a304c3ff87352c561efc3e0869f18e61a840798e2719ee0d14b5682bf177e46fc5d5902f2a8355045f792cb8c4243aa817d6c3205e29e28dfc35501d60eb46258aa11ef626dc965502f823a159c34480da9c4f0c9c006905718263034b1587c104e624245e8833b2e7610542734327a0ae30340068c13033658ac3e082730f7e0c9c62887f52b162fbc62881890fea1fcc3ed869b0ffe1cd45be8b5d164a2b943c086211c4e2f4447c84432d7e40bc35891be9c4f03ac39a86211c5614243ff8e271452296453780fd07e220fc17d832f126e47ac4a1558b8daa197cb7f8e03177e2f44a9ec41709cd0c9eb15869b20ae30340068c130ffe1cd40cd87c10f7e13c4b9a832717de1884b63937b2c7e482ca2c953d177e434c8758a9f0d62312c348958b1755415e3c08d250336415aa8ccc6f205d415e82b8b78864f13c41939518897b4dec67b949308ee12f2b9bd743179d2b3e2c88f00852f4dec34885671fba374473d9459052d12f667b88b729263ff425e8b572baa0074ad18045159d0c9e47c97350cbe22dca4e8326aa3313c4b6197350daa197cb1f86912dea5462b6cd2770c3a177c3e8539d90ea3b3291ec5971cf529ee16093da923f360c5bd43f5862e088c138419b9e5a30340068c130ffe1cd45ae8b2515ca1f043df962b14f648f460287810cfa066caa08bef07ea1f6c3f98c5103121a840fc86211eb243ac2908523177e05dc9ce96d901ba2eac71580d3145229648ae8c9f07e1034e28483530e6a18848758a4d196608cc62b891f0206034c4b8855102d636e40dd96af9542230a1facbef001a1f043df962b247a55046068c130ffe015c3c084f107ea15cc31090eb177e10ecb568ed51d3e524c2cb9720ad5b10ec63983452d8e5aba1facbef2a82303460987ff07ea18847ac85150af2) (ReplayFast.packedGroup 6 0x2eec3dc87b72b524b8410e55a9977610841aa80d10f6e2f7428387b917222fac10e93e716f24364996cbbb179a4cb4b3745ab81a237142d587b717ca141c39a8c1d17861ee45cc878106aa1084118900f1d7a59ac5c083ab17e6478c5d745ab8b56034439a87b717c62f043dc87812b524b845f886212d1e0d54bc255a98b5603445e08dc50f72087286cd7832cb516ae06887b72b524b843dc87810e6a16ac86c955517664b64951c5071f09436639a87b90f6e4a8c5c48bc52e6a4362951c7b908421cd4951970397162f1c1de83551d794a8e21087812193188428f85070e6a0d5486994bb23ca261c52c87db147a22ec864516986b64a8a795c9ed135116ae39a80d10f6e4b843dc805d0f0219f47958ac5167a2ed45c29555160a2ecc28f91c52e0627f45148a590b561924a308b6d01ea45a40ff866f02ad3cae39a80d10f6e4b847959735151a3c5a795c8fb0f721e04bc58f932cb65e1c5c58ba11e562dcabc3c7350f721e0428386212f125e1ab2dc8fb0f6e1ee402e83e303fe19bc0ab8731276e074cb2d578b8e6a1ee4bc1978b17162dcc1aa84212f1b0f0c75e578b8e6a1ee43c085070c425e1c1aa978992f634b2bc3cb6906aa08c4bc2c985149632d2bc1c3d70f6e1ee402e81ff0cde055c0ac94a1021e1a740784f2b8a0e3caabc0c21f009156a60688dc50f721edcad4977f843a5d02b87cbc52e1e481a6ded773083611446de977d95a22d24588915e9b7b147c6de5773a8e62f1aba0cbb5176651cc5dc56078c422e2aad4c0d11b8a1ee43db87812b5244fc334821d158a2cf45828bb317624b645b696631e722a4a89fd13f0cad56a60688dc50f721edc3c0849f296308745628b3d170a2c145dc92d9176606d61fe87352e3a141cb8296f1196a3e147548a4114b22a7c52788750e12091c4608fbb201e06d47744f2b809e11841db8f2aa8e71af43894425884a499a970c6611ad644fe32a8e23187d162e34c858b0d1d409e41494c081c70d6c39a8621130621dc8f28a5d0a1214043b0876313b6148c1278c9f01c630e261fc68f204e1a5a3e0c0ff076e0e4a068c7c101a23cb481788291056482c2418c3f1b5f23844694c3f9e5a213c60c8bbf01a240bc414882b24161f043fe87bf0f02213c60987dd113e2a547a28c0d1526293c6a7883d13863dec8178483035e2d745928ae506aa08ac61f913f0ace045460280f5023e2df42fa8bab075a46b422e8390987f1f7444f8a931d7e2a54606873516ba2b945f793bb20ae1d843168f268f8356a443d8f2d01a240bc4158829241606bc5e88c0d0e6a213c3e08bbf18262d745928ae50f020d54a398bef1b5e31cc166862122b226a443b8a1123ca29c461f89ed1236272452c85091756560c8ab8ccb25c136be5e8841706aa20ac414920b035e1ff439a8b5d164a2b943c086910d1e513cb038171039a164410493dd010a2eacac182cd089652c48708f271b5e1d84280850914b2245468391571275581e9f5817b0d2156a643d8f2d01a240bc415882924162f446068735109e1f045df835528e656a4348944f02b607349ee8bab22b2112c4e99598ab533cb45e880d1205e20ac414920b10f651cc606884f18262fbc5df841706aa1f843fe87350f0219f461f8bab2b06456431092cd089646644e989e514b256641fc90e101da276c17c54b18652093c2568e85196e278261fc82b1052482c2488c3ea8e7034442787bf1e5a2efc81794730ace0454a58811f16fa30145d59505889609e2926c637041b03b456740d1a05e0344bb7820ca1c3040c072924c841b3cb48179505189e03443488bd1177e213c975820d1756112c1ad815b27d6301460687350f7e2d745929583082e09e45be95a90e6a1e04bb9856721c257dc07a8d550fb60e440c489c1149a341c3a78cb3159e0deaad4d1592a17274c1fd43f3ab52389a106c3f3041954160688c83205d0346796884f182630643ee8bbf205e1e0446c80d1189e1a44270815b039e2eac4d1920b09022f42068c8d9182630643ee8bbf181a1cd4642889f2c0e5d7c5498a95151a13845278cd71a9e415c0688bd129831204241920a81a3106c06849a386b6106c9f7844b2a091386a60950b041b5d0446c40d1964a2b945d5835b08960fec1fc8987041a481427080d1134545668ac8beeaef70ca44018f02aef33b345b75777979e2ea47d18b92ab2f029cacb5775891e2362bb9d62b1fbd0fce24888d88303029c011859303021a5a17cc4ad095e0be40d883f2998333040b457719c662daabb7c8e1119d5db620b8bceaed717a42f284f501455da64768ddca71323b49c45767aec6570434750439052410abb2d5c112921a3abb1c597156d5306a6088d8aec30c8424194671a96533c9c1835b0c421cd44c2563f91a60c84b1f575f8b2e2c1aa39c3212c56159c65594731cf55d760e481d302ad5d6e44f88a3269a1f7420d8bcea50b006c00e9284aeb3368c6055757aaae5cec5d44c858b223212baac481090649aaba9c345099d5d460e3839eae9f2f045f88bad0c420d6c4c2574d8b7e1a3aba5ce3517e15d26ba48c0cae871234b60809eab5f07140cc95aeace32f345dd8ba7083659c29a3c6892491213e4278f2d205e4d1c7c69503204605dc5345347a05e5d0c9a353d7a7ae2a4aba1cf2d205e213c245848d24165d0cb6756e78b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e3a79fcff3175a2fc4aa68b7f1e7e2f4a7f9d05d1fe65f2c9038d2b0d7a2a645b9892b0766172abe5cbc715922d04a188d509fe72b0459c8ba1173a50c47f957c3a33a2f94bdfc7350a0e50dabbed70f0e6a141cbb98787286e106c310977caf5f2b1459e97af17695ec65dd8c0f1822552c9038bccaf5f2f0c5e08b9b17625e86a188dc2af1f34ac39a835b24f951ce5d78b9f28e62e82bc3d7870356069426c5787a0461abc2db886eaeff108475e537f9bd64dfabbbcf93043a555496c8ced16d957aeaa695eaacf72e4c5de8c0b179e344cbbb40d1823a4c7a03bc0d110f201daa41d4832ab159deb3d97c2ac7f2f945cc900f170158ae5f28bd518122e0428385fd01d607a46ba5593843a2eeaa1bc97b0c694dfe39a821d170a2ecc96c8b6d0a0e403c43a8f84a3172f945cc919d2525339ebbf95c48b572f947b08c0886070cc41c54077860601dc6078bbb0b56302c0688f17152626dc8b887bd17ba339c8548beaa2e32e44b378b132f060eac5d350a99eee303a03bc077060630441818c0f177616ac60580d105061ef45ee92e11eee2faa555c0e5255101de1818bbb181e16ac60580d11e2e2a4c5278f7b0f0208743de8bdd0a0e01da54ec3ab07862daa2b3ca9d2639143673d801b2ab5113e11582f8860716ac068850d089e0c0c67387bd0ace199407a8655129e239c8548aab178142a67c992db2f421f743208a93149e270c6e096771705339eb1580d08607113c7c9850d0b56034467387bd06062f045cb8bad07560924bc58bd31a264dfa181c0d10f7a4b6c7c9878106061f7439a87bd27822e2c9e58ba086071cd45de90a90606239c73a4ce78a1a03442d5878119ce2f8c5f8978f11ca39d4bcc4ce78a1a03442d587812c7e50dc3ee9171176a2ecc2838ce72316564aa1bd43717d9462e3fe918aac7f16ac286978701a13a2e72f8e2e912f1cd431089871d15113e28680d10b561e04bc18897089e407c4728449119e26943de9587105258faac3d0a90fba4b045c2958717614b0688c92418c421f7439a86412f5e2a4a854c735177a555c5c98bcf06aa4b024d2c7fd2f7e1ff44d287dd22e22ed4557d3ed1765269639a8bbd17da555c5ef8a3d06aa476244bc0d1134a159c332811d023e1954298852d129e39ecb5a8897091e42a24d2c0d1227e22544699247266e124470d444f8f0249042a487bd2f622f045948b61182a2e5c6038bf12d1e2f4c39a862106aa2bec1de8331082e26e44d98d070716266452e8db513c6113c226828f19962abc4d257b18f7a1e04bd087dd2f622e145d897c5a47e4ef2bd8c7dd0f7a190454997b122330d5488c57b18e6a1884bd7c355130d5e865de8b93179e5cd611883bd00314906bc79789286e1f748b88073176545c63ee87350c822a4c5468a4f1c5e5cd2286c0d10a1a1ef42d5878122e24b84bda9791219310841aa97c917da305c8648bdea2e3034428687bd0b565ec4447913e9e531cd40e18f2917c93dfe5ef91712c1a3b0e28380eb15263dec31e450d8b5603443c087c315a65e8433588ff0a1a3e4c76190530a2a158c39881ff24825afc5cb8c1d175a5774be087351efd5afebe29790a4831cd4bd74ec38a1a3e4cbd080d10b562b4c47f87c30cd653b4b5f82cd0f025e8cbc89241182e555c5c98ba90e6a0eac12484610df3434c37c450d81a216ac3e197a10cd62b4c1eb850d2b5639346b5852d023a047c761847b2bd1143606885ab0f862b4cbd088ff0cd653b4b5f82cd0f021434bd1cbc115d22ca45b08c15172e30745f8968f2f820d5439a862121a621dc4c28a59153e246c525824723d6479c76d90e3126e231436889428a1b03442d58ad307ae5e84bc8842106aa4904aab87351306324c28697a2a4830d5439a81c30fba2e648ce92411b815e8e47f87c30cd653b4b5f955717261cd443b898712362a4c89888a516f61f6c0ff96c70e62182cbd157c98e6a070c3ee8be5233a141c8f257c78d221a3c71195a09ac35e44abd9791182e2f3c39a84511ac15f16b3a8b99175e0eac5894ad3af865674bc881c315a55f0eb2a8c16af8330543ff8c1cac23029cb0857bf97c65e645f857bd91fe1342bddcbc1183a301cbdccb7f17a65edead98278af6b30545f18c1d17e21ffcbcc4d61af22598c5498a8d131a0d544c395571ac24672ba5d74b16fd5ece2df87faaf635e3cad48c1717ca3ddc5f957af97262ea45bd97ad84625eae0758cbaaf531f749e557a78e6a18844bd57a597e625945c0519facea30748cf8bc2ae7f3074b47973eaf4723fcbd1833d28b2135abd1c8ff0f8655a458d807b0fa607dc17284d8af4316acab3579f869e135aac2c01d2b09366e6cd8760af3b16b430d562ba27e225446988cf2c564cdc1908e1aaf37141c5f257998a0e3b4c51e5757865e3c0aaa2cbbd17da555caa28b7b17523eccbab8a28af2f4e24bb0801f003a006c52580271c5e299aabdc7dd03862f94abd8bd4af2b164434c868eaf2751d444f5791aac22f0abc7cc0717e2188460a924f17c55e2e47388d3119e20a4baa430397262ea4bab8302af132fb404e8bd6aaf755ec717543797be141ca1b975aaf0f239c46988cf0902120c414801b003a533c00f928527d2299abc2c8e711a6233c24084831052519abc1c8e71bb956a645c941903862f7caa387128b5716ac60780d11b8a) (ReplayFast.packedGroup 6 0xeb4878523980ee19a40cc913e9eff00d431f9567070633047948f7e9983199432b86552e62047c298852d08f601ea369d7910da6305c9208bf28da756a40cc97912832070c35e8b7b2c1a464c8ef8a92833319c402b8eeb257a160201ac6d3006a06642e58cc1180e2ee45e5841b2e4e08742e283e516ed172e1d38c0f1822593c91c85cb151e478c3348f931a1e2e9a79fc27907ca2dfa660c199006a1b4c7ee865701ea33020ccc0350da620ccbd88199180e2f2c5f487350c425c9c673c98725f5066667383db07ca3cfa01ac6d30332301c5dc8bcb083600d4b9385c516ee478c3348ba50cae03d48dfd2fb1b3f270c9e645c5877e4cd201ac1991802302439a86d31796301c5dc8b5116322b645f486212e4e434c4c38a9f1526572401a8cff113e10bc934880b0da217121ffc35b1422270474341998da60ffc0cc8bbb181e30445e6964f24720d547728a8f16f2478c3348ba7036b0ea4687419987fe1b4c0da8199178230745e995b306aa09e45bf91e30cd22eb41d48d0f0d222744b95419987fe1b4c0da80772cc62a4c5278f7b1fba226c32b86550d223bac347913f1ff203646aa81cd09e61784b5a8189033254846cf87db10ba2ec46e08581143a2e1402b8b6c9fbb1994334970487ff1b4cbd886d307fe2f0460e8bf12a9a2f4c39a8efb8c423b0e67f8dbda1a62a7a1ffc6d3036a20cc03b8efb1d86226cb318dbd151a263466b95c90d223bac3478ff30ffa4fac0ad859706aa0ffc2a382af0aee21743e94efb97862f548ce83551c421cd493e4ec39b7a19c439a8ec31fe536f6ba08efb10ea36f2369c1b50da60e9c1f083d707c6564cbbb8fdd0cae37443484fdd8cca4dfa369c1b51fba1b4c60397cd18013fc631087351306324c2838787147a54cc3a787fd28651b4e0da8fdd00ee23f43698bbb181e3044ac98beb2a960d54310834b259e50bc54f87fd1ccd3f7603b88fd11361994348868f2f8e388c32e811f1aaa40ac23d923c90c70eb47f846d380ee06d4348868f11fa226c369886317822fc4ba583552f4d218e7ee886317862fcc8ce8b8106aa1cd47b1c97b1c69218e0ad88fd1066218c5628b3d176a1af4a1888c1117a11243fe84d720560d24a9c486391fa08741aa84211e2e0d2c54684d719ae11241fd46d391fa19c4bb986d3178646745f283552f7d1b4eba0815b043a0d542108f1706962a346f08cd707f63f04224947320aa57820dac1b511fa19f47b18863180e2c645a88bb918122f2cad391bf0e6a106c22896670bae2a4c546880b19ae5c9c1fd8987037a18843694f63981e30445e6964f2f6248e45498f7b11164e4432b91e301ea3d8c5d34863836a23f403b88631116223489f86550cae39342968c3f0b621abc0c481a9034a367c5e08bb12cc610ac5498f7b136e28745b691e320622e6c96c8b369b3f08741aa90311b3e30744a2c94517a9367e39a97ab20ba5e3c82e873506aa19f4b31904515262a341578987131a335c31392f51f7e367c0b487fd101625c43e98cbf0fb64814b8757ab8cae047408f96b52bd212645ab952108920d0415287db044e5e3cb87c3552cc610849dd8a93149e26dc3aa863306fd50d620d915f8f0e457a431c1b511fa2acc4198077111622347758ff310c650d27f9cac5167a2ed45e18bc12aaa2ec435e94312cc622f40328a931016116c7bd8db923864734957486391fa08741aa88631df53cfebd78f3f1fe5218e02b92630afa18344318547055a009411d56b79baa1f5aa1ac7351d8548b65c091bd86aa3b92761c3552f8536f6b8787871b7925167728b80836b5eac4198077036a226c1d389452b260f942e5494580ee226c1d3867d1d86195c07a8c3f0b621abc0c48cc1180e2c645a88bb918122f2ca1a95a708421144b338a93151a175c4db8cd7128933061d3867d19822f045d8966308562a4c7bd89b7143a2db48f183e51f264b641bc4cc1874e08741f283db0e6a330460e8bd5175e466c7b14ec3af9e5f2c673d565043a5714b5b873519ce598c5628b3d176a2c145c28809101615245498a970d7a50c43c491bc836b06d45dd8c1118022f34b2797b104f248b20dac1b50c7e19943349705180e37f4a1a8ec316ed5c16b828bc117622db4bead6632f73363c50e5705ae0a5ee460e570586aa598c5498f7b1a3e5f4c7728af916e22cc43c38b812e0a481abe9cbc516de5f460758f30836b06d4be597cf980e5f365f49727286a1cd4310927caf975f345da8bc317625d0435e8ffb2f955f361aa8efb1ff61cd4be1d0ab2efb2fc4aa68bd3252a2dfa855d6631526261c31090ab178d3beebe18efb2ee72fc4aa6871317c53beeb87977d08a25dca0dac1b5043a57146738bb5177219c477d57cba52a2db2bd5c0772f960e9c1f083d707c6224cac997770caa145410e92d9170a2db45cd87350f125eaabd6c7350f125eb2be5c49f11365e1c1a59593036b06d4332866926fd06d65598833043a2b1459e8bb517862f045828bb925b22e1435e97410e6a1e241fe81b5286219c4b8e8e67006a2db43fe880b1c6a54e46728189148239c22e5cbbb181e30446008bcd2c9e2de491c8e390b95330682e8cc12f1f2dfc13c8bd2998341747c9966308422a4c54689b7130e263466b862725ea22fc1fc83fb197a202c902915719813bee77d8b6c9fe730745ea8baf233a)) (q (ReplayFast.packedGroup 6 0x302c5f58f7717b9269614b845d006a4dbc4d288e52191269622e8d61134a233a14bc45d006a01dc335829719b6302c5e687dd08364fbc5498a8d136e335c81a917111ca3044b3783552c9e015c1fd924118f140d63ee93ef153224ac3358ba7134619e40ad8b9107ca015c44d92410d21336e01a866b08ba1cd48b48735006a117466d9034a4831c7c9fc8580a06b0a5c01a866b08ba01dc44d83e5258259ea14bc297206945c644d83db2cdd394e1ad83b31ca50a5e01a866b08ba1cd414b916995ce336e4728cdb216f555c0e1919c9fe30f6c5694cdb86aa261c54986410fb61f74b9b8c1695cf117401a807711360f6c569901f0892561a14bc73508ba2b9c5f68b4916222f1c6f98ba116e61f7420d835b07662284abf8a93136e0a5c9154ae78e6a2b9c1d3873508ba18842108f93130e261454989b306f603ac7e98b7a95cf00d4335845d00ee226c47286211f26261c54986410fba305c5e78b7b27ee2ea22e2c5150bde15da22ec03500ee23ec66d83a70b8a0f5c9fe83e107c64b847c98ae708ba55546f4cb8516da00e45d9445d8e6a11745eb977f1715117639a8ded0c4226145089171149626cc4fd8a2914b24904b7e827b216e15648d58ccb1fe211746f48b8895cf2fac5c88b7921e22f722e2ccdb006a23ec03b85c50cc2195c97086170b9747643988729034a071c10045c5806a336c03b85c507b60f742e59555170a2db401c92688b97336c2e294b307ba0f6c01a84210b962fac5c88b790c420d5401c93e717ba13dc3358ae68b97336c2e283dd006a0e9c47d807722d239642e5516999b6171401a866b07ba0e9c47d80770b95171601a8cdb074e01dc2e28bbb2aaa2ec45cd873522d219bc1f291d91f262e14b508bb2a2d32ed45dd807716da45a4934cbb30cd639628b4c5070a3e3ecc68d8a288b8b336c1d385c5179a2e9c5f5844b06b645a46478b7907ca4cb28b4c41b1382270c5478dc518225b9445045c5806a336c03b873524d245a45e3841b0b8a0f948ec970317ad17165d0835b178e106c2e28b72a2d31cd447d80770c4245a41f28f931422270452c91d91fe258828ecc8fb0c2e375c394814b27f545a639a83a711f601dc9508e5922d2476272cc8fb0c2e1cc439481a52b8208040538e590fe221ba950c8fb203e32a4410849308423e4c0e487310c2e25948ec5269806a336c47d80770cd619bc8ec9269178e2e8420d835b0b8949a647d866b0cde476439a83a71b8a45a68b4905d1f26490631087351422270452c8c8f1fe22e7a66dc03511f601dc44d866b0cc219bc02d8cdb16da55545d9924117621c9401c8b84a48323ec44d866b1766141c3308bb50cde2db45718d2ca1e3188401cc3c30071336e01a807711f6226c33090f10cde19ac02d870106aa1084392924117222de45f58cdb17b9490621083550e6a45c491c8dfd247b5e345c5523981d610841aa8621130a286c54689b31a5a19043a6837e8e4b0d2c15582ad043e522c11d84d905e21c928eccb6b06b645c2878d0f1006945a68ce8be517e62e045d7851f22d143c603b88fb113619bc330866b08420d548788bcd0b8a2de2878c3550e6a172c8b883bf178e43c45e251718e6a2dc45b990f18c423b568ec8ff08b970d5421085cb178e2dbc9508bc48b970d5499a835516e2172c5b94e1f87520eb45b745cba5f63afc7f84035806a3b54bc580351daa239c46984492f06172c91c83a707c20f8c96d8f9321e2368c54989b7138645c485b908b04922da42108e1ea47300d476a9785006a3b542109239151a228a91cc8e700ee226c46984810892233cbc18cd72aba056c34b85e50da65d8276aced5026a00d279fcf930e6a108478b90f115261f743c18987266618cc8e04ed58b9600d476a93d9227e19a479f9119977640d65e68fdda37a2de279fced5006a172c9ec913f0cd23cfc549960d013a40d279fca4f1ef65f4c50e8b7b1c5e2dc276ac5cb00ee3b545dd8c0b179a5d645f58a9306aa3b9485489b716f22f740cc966e9dab1cd42e580772cc62a4c7bd8a4f1daa21d41aa8bbd1a9e0db431b4ed5acc62a4c4c395550c424464bc48199215533061ad92511f451b4e3328e1b039e074c9bc86968b97371401ac0350da63ca466085cb2f61330679491ad19822f0460e8bd32b663cfc5694cc19e522b4c1ed83e51f26520c0e189448da700d48d68ed500ee00d48d68cc1120e226c3698bc1183a2f4cad997c10e6a09e47bf866916fd1b4e03b8035235a3304483889b1fba00d48d68cc115a601dc36951ad980e3004b998c089e530f84ab34cc199823b5601a8c0f18161f74bac8a931ef636e4546898d152e291c5dd83551c9e10844db8c1116aa2c7456e959325ea45bc91c8b7901d645dc1bf8c39045646b2727cc1115ba2facaa586212782190c8bb9032998300d4ab38f2917822ba45948b61183a3054be087350f060d547bf923916fe03ac6608bad075a312c5508a9f154626dc4c380c71e8a472c6ff82332296393a660c03517823dfc60a8c1d16c22ca45748cc117c63d8477592bd0fb61f843ef923d27d61a3c76a972d0b2e584c23d926aa47b2accb7894d7153e2d0cb964f7f983a2fc4aa692ca9e5300d4ab380772f221b4c91c8f7f1702305c07587dd1e520d5452b8cc1075a2eba7bfc0352f223dfc0e190f19f262ea45bd960d0842) (ReplayFast.packedGroup 6 0x4b929cac02d27294aae69c92aa9ce3423c7384acf81622b3a0c9d08f0325504e3cc97988e4b24043924c5b82fe316aa02c8b92b9143f631090fca09f0efc82745678752159a8e3c33f238d41161aa9044a38b148c8e253fd8f065dea82bc78320ad4feeb2d8ae6866f02cc19b53f988ea5a929f3c1cd2af901ee00f807aa18f00ac86353e5905e51723e6c7cd28094a1647e93fc8abf47f42af4c6b859231aa125c73d04951fe600f92848e371c6c3fc53d98dda5b9a123c789048d4f36a7b8152a78f47f49ec518d8dd2463252bc35514ad4e661a993cc896323dc25853979056562a9c4c6e527114dfead293eaa6f3185c9f2518984d2462299ac3ed2d75225e36a889688cb23dc23252eb8db24baa996c6df2a554c360e29396a5c30bcc9cc52af98c624dc61c824b1219493e54f8a290d7e4bd48ae8c1b020a3c945d55241980a2fbc310911118320d545ae8b251826434c5148a4114b22a7c4c18ccb192645ec60d964b117a202cb86517b91ee5b3ca609274859b23dc1668c73096144461aa9039a4fa3c5a65dc3df2221320e2fa870494f302c405984b492e7493c920803500ee19f46068c0517de2f448688355082e32ec5be8a7919061cd44b94c8381da466253cc3a72466560c5ca805722f629e4087839f074212442478b57207220a46414a7994f24fac2cc86a118e61a5c61f8c5101e20604b0595af1fe945ee4438259091e531a567c1e10e064aba503c6bf12ff0784384424b9006092c3b149738cfa0fce609841706aa2fbc3108c0d16ba2c945728c1f07e603941bd89b9136626ec6838c9314ba36d467a89e3199618e48ad897f19661f844b9917a92ff08cc3a6905722f50fce20b862107e626e44d989bb1a0e324c52e8db519ea278c7138ccb215a456c3f08937128625ce40188990ec50fce20b83550c420dec7c3823304562b3c4b987df07e525ce20b893718c6281c486852112fe27948ad897314be1d9c3b0889925b7200461c497393da25cc32186bb0b0d25fe2908db91d7e25fc6658586a48300d49508035248237345e68c27179d493e01a924f25414b2e22c880b1185493e01a924f1e5e19f486892c19b9a49a2868cae5164a30346028bef17a2306cb25862106aa105c2288cff15422a7c5528db9130e274452385510e761cf4acd83ef03723f8c868524f806a493c950cbbf1b9a2ec2927c035249e2f44934cd251799493e6e6924186aa303460c8f1715261cd48ac522da4fa598a01ac879006939a60f4870e99c71ffc39a8f610fbe1f842838783117e338c5508a9f13fe28ac73496f0a3b359645ed8bc504f22dc28b4d169177945162288f47228a56628dfc65728261972873d55717da2decaa390e6a33f58ec5d351718cca195cb7786549fe33fc460b5169979e1144aac50c9ac56305a81acb8104f22f527f8cbf3182230248ce924f17c93f76437903d0c313cfe46788d32d9e20843694ed597aa30749168bc29d17432c1554e598eba2de2640c0eb075a3202700c671285537f64e08af29b3f19bc6b0c3e51135336e4e28999050d32ee20b8355155f03ac1df91988b97588cb5b4297ab2e2362131c1a503b100d603b803504c6303c39a829720a6198428a85cb11fe2b9c44d8b7f07ae0f840758bad172e5a3c4d2c7891975172e44b90530a2a198432b8c0f178201dc2e5845d25c1172e5e98c1d182a5f04af88a8888bb23ec30b85cb11350a5e1318c0f178200d403b8bf1052e23fcbc5845d17c61e1c4d297b488bb23fc39a8bc127fa19ac60a889b0f060e9c1eb83e12e9e5e8c5cb89b322090a5e1318bf10c42303c39a8bc1006a01dc14b8c1d08ba36f4ae8445d97e2303c47d845d17c626961aa89658c421cd476a445d91f619ac44d91d91cb10a5e09a8263806a01dc22e82970cc2225c13188ff11360e9c1eb83e1233d098e01a829708ba414c330865704c6259244bc6610cae225c829496597765e4444bc8e5129d098e14b803525c20a5c01a86610cae03d431f845d0e0201dc33e826318162f343ee93ef15262a344db89c3131a335c44b88e512ca478c7ee49659822593c6058b55163a5b54b38916f1a9a4f1a44bcbcd0cc245c45d38f932799098e14b803520a614b429886610cae03d422e8077112e23944b291e31fe2047408f96b500f657a4131831306322b4c15596150aca570439596f50d2125964b281c30fba2ebc5ea93ef06b6367c5494965979e2ea41ad91be912f0a5c01a866108ba01dc44d91fd074e3fc45698ffb1e7d0a5e01a829711fe117403b889717764d34bc88bb5119e25943fe8aae912f01dc01a829715ce117444b8c0b17d626945bc87dd17ba141c2108e631a592b9e47f866f07c6226a4d2c8ff00ee19ac4b2889b18220f5c1f09674912f00d414b88ff08ba01dc44b83d7113619acbc1936f2191225e39a8035052e23fc22e8077134a4dbc44b889b07c63e4caa297c9203e233c24084bb0bbe5e5a44bc7350e0219bcaa287dd1f26225c2108e8b1bf9269639a8035052e23fc22e80770cd6226c1d383e11f26259485b88772d7e246c5818b9292cb23fc335889b07c60f8402c901f1c024e24240930d097615f4305801f1bf10a5e22e803500ee0a5c5dd934d2f222ed45d888e5119e1ff49f68bb30cd62b9c5dd979111ca226c1d392db1f2610ac4b283e516d90a5e22e8297134a))) (q (q (ReplayFast.packedGroup 6 0xbdc59e8ac5160a42ac5d9851f2d3252ec8e28a291b720d5c1ac8ce515423a84460845b124230e450789110b0e13e427650ab978255843358bb117820bdc59e8ac5160a23ec6e587b70fb6226c6238a93151a261c4c683571f260d6446083dd07b6116c5b68b851e4e1e248fc485990f221624b2c66b24a521661aa84e70a961b6436b86db0d62216447f896517e2307431089a9130a28444f68a4b153e5a645f1866b20723054be088c52bba0f5c44d87810f7a32ccbd150399cb21edc85549658db61b5c36c86b112ca0d5485b903892cb216472c8964a15719ac30b80291f9f01649d54e5991fe2b9c0ff83e30cde55143dc805d276e05640ab810f1cf603c41a1847b256d2596210835512ca1ee43db8e5916e62e2cbc68bd69cb30d54310892d2472147c5b8496588420d544b294cf16e639645eb805b0e4a48f272cc66b1b9600a48c187db1cb22e2a392c3e10e4a00a277dc8171f9d216642c8bf3178e481c5f84e59874e2a2a6decd270ee1216631083551df626a44c28a1113da2a3454f96990c8259043ed88591b9636f43ee8c169b9723ec3db86171b9521665e28cff17c9152e273885910f2152a501ca030ab5152e39a8beb18022eec43886b1181e42ac85a95931cb2379c78b952b15262f747bd8db91cfa152c32150b58dda1bbc4738f631a9542ae6078c0117762b744388bcd1c422a4c6f38f7b1b72190c2e39032a11f23f41f0834b207e1bf40eb900a9f4b21b47d2886690c7322c9978ee524d5216627386b110b22c746008add17d62eec310835510c6304486989871352290454f8a9319ea493c43c908f181d218e37686ef1a96218c4738f6290c72fac3108bbb0d622f344318ec31821218e5f590ab1775216627386b110b2218ca25957f17e62fb43ff88bd153e2a3cb1a90b4aaff512c431957f2b1721e4ac3d791178155fea25886310f22594be08f7ea897239c37786ed28963d8ca33544b8dda1bbc47390ab1ec6533a855c96502693d8e240927090c71ac44318bb52aaa2ee47b18bc321562db4aa29740a15738cc93d8a1b173626346da83d700ca35dc8ae4f638dda1bbca9d946690c721e447e86b106aa218c7b1954528960d544b290ab17c555161f1867123053d8e1f186b10dda1bbca9d801b1cf6007ca67801d008a1884aad892d0ce2147ca09486390f223f4358954510c63d8ca25cbf317d22fc4b1a8de7043a2a342f7834b0f72263476b886c9ec70d54310944b1ec62ddaa25c62106aa23f4358896516c22ca45bf94bb21a621dc4c2851f1452246c50d8be31696585c92787b701f2315c766942107861bf4a258b96aafb38d45c0486390c62fcc5f88ba12c6a35ec7fb486386aa25945748b61165230745bf95dd10c62eb2aaccb811d1a2ebaaa2c6b10dda1bbca9d94cf265e49ec9c183d708fe595aa9dc4812a67238cb56552b8ce2015c3de90850dfa07540e58fec9b7b36f48b554138036007c00e8a669cef39dc3214ff3a696431a42cc4e710b23fcc920c879178142ae28f94ba9fe7139c42c86b11fe621e477dcbd317e23bec60e4ff389ce216409a4aafae8a4a0a4b9c2eb10d52166358885912e62ed45dc8bb1266210ac5de8b3d160a4d3445187831526293c7bd8a65a39a389a4b9c8590d620d549e291112aae18843138b492c6a2c445f48df3152e1f74b87957f148e5ce242cc89d106621645da8bb917623fcc5dc86b1252a2db421586ed0dde238ca33882111a20c4c2478f9317360ea43898bb30f6e3fec4338b850fb62a2a42cc6b110b225945f99207178d2596310911090b3238c40988d110b2112421091110c422d24b1a8ad116222f1c549915f136e2f5c57d8ffb2c0d21661aa90aa8fd718ac290892c89cf00d4606873509ce1fac01a8bbf17de188403b896511f21a6c42c8a1b14ca1a3cbca891312e5299634d84b092cb0d545f78621181a30642108985151a25947e98c1292cb2fbc3108985143624044b28be12df225ce71a8b7c89cf00d460687350fd625cc34d8035177e2f4420b835517de303403b8a651826139c60d92eb11be1ff441588292826482c5f0917b155e2df28bdc66d03ea1cb2273cc13177e105c03484e694cb1a6c20b83550c4223d44b2898517c226cc30b87710e5219b45be4973806a303439a803517a200d460c8035177e2fbc3108355130a2a3469547eb806a303439a8035177e01dc8bd89728713184c1c442cd913a304c5928b5d15ca0b348718c6300e22314532880b0fd630e40808e26a2f730145f78621181a2d745729111183221645258a1b22f620cc8698a59183e498492054f79836592ca6bc7ff21d549868568cb318c6493e0768636a48318845928b5d14522a7c9278ccb248230e2659c7e1046632ca920d16f1006306c3b18f25049e2eaa8bdcbef0c42444460c8355182645ec47b8c1b2c96259487594bb0eb649024b9c03517de18845df9111006a30345f78bbf12e62f846028c1929ae498460954d78cfa00d45df8f2f21a14e563119394a23f1e2488f4c8186a63202068c02101a151763759590a18f02c486353e5891e4f9251ec78714791a163118684a857208ca4c8e991b02233c379942aa867208c47288cf0db21b8c46881d728572d5c3bf8b6306321f64a2c85b328bd48761c88105020654ea548c7891521423e847921c9ecf1f847b352e5877e) (ReplayFast.packedGroup 6 0x261a080c7830d7a1cd43108f590a42148c5278f7b1b723afc6598edb24c2493c2a8824720f224ec61c8101122907960f28708a49b290c538884524621b0c36096fb0f4548c65508a7114861c3446184a7108948765268ce524c1066e1df8783107e0ca40cd51b1a4623702431c35308ae0ea490e41c190f2218a0cdc1e901d6066c3848961028204ec0e094caa3573dec4b189b725c9410e24690a894d3410c0bf8a68a15305f479180a50dde15c4ba1506b8916123464545718b3215c2821c82b058e4e5c62cc5990fb12b3e37693770b2e20a4626869715665ecc20487d490c7218c5678bf1180e303c5e98ae916522d8409a97c1182a188439a8c1d2a9a1e0c9988f590a423162790c7350c421e0c7ac8523148629c4550931725964ac44a191b1126d31663c18735117a2a845278f7b2386261c65990ad18b12b3e431887d001a0fb482191ad120e3c845678beb2a962f3460592951c421f748548b7915262f747fd906a959f070c56794189e4330445968b65233a2f5460b842b0fba1e0c4538a93149e3dec790924d1a9d410e431904310c646ac5f58bc717da5e2471087350fba1e0c5498a95238248fc5278f7b1e8a13dc5c58d4f143a1ef41138b730ce2015c1f282ad25be16028d5c8630c4246ac56e8b1d16aa30045e68c0b085638847bb87dd1cca2a4c54b80e501d63dec4db8db92386291c73e8a070a0208340098919166e27e44ad81070c92468429351ab8c42218c43e800d23562c245a093c5179e0d643ee8783113e2a4c5278f7b249e389a8d5d4d7091210ac39a86211c422a4c54c8a4f1ef636e48e18987125639f450e8d1f249e39cc8e690ad235614041b3836d122a29e46a7893b16f63a5c1ee8b9316660e7c12e9252a4fb0d4c93e54d78e6a18847108a93149e3dec4c38e7306a60db46a78ba8a087313c821944b95665eca95bc48b1056391a929ce7b0dde430a720cebf13860d4c9a889870c5618b479389150ec220044a34acf959e494c5648b412862019423781bf1c82290a938c4a12492281406d4adb873e2b6c1d252538c422b3c8e28ac916122d04a1880651cce0c2c3ad8d3ca473230445e84490ffa4202673c35319cd1d6e03286bd0e2618848e2873506a64c644c389850eb6119c5218a4b2e192b3e35e86211c422a4c5468a971ef636e48e1898d148e347c8e692cb0e0a2b3c38451f997e646645b28b2d1ef626dcaa18dad841a0de2431c87d001a21e44318dad015247e435885dd0bce17ac929923917d62f1c5f88e2115262a347bd898d143a36fc4608b73174211241ee839d21024e3c13687db2a5601cc5eb523990f2218c8fc8dad0bba179c92985e30d6221f40068a17271e05dc3ed8695209a10342249215180e303cbbe93e90e6a2f8c3db86712a5615dc5cb968f09ee48e290ad215113d494e3588c1117e6467439a87132b862f9433887b72a5615dc5cc84f7046248e63c4966aa3f336b443e800d0487165c1218a169b5b218c43c887d001a36b437e84a103a207540eb904d0826492434a8447034e036c8304dad90f2218c419887d001a430c8fc9239247a49ac00d8d4b16a639ec00f801d080a533c1d289df142650c46d65239a18648f4a7251f990fa003443c90c3106647e491c923daa061fc481194af209a217a91cd26b0036352c00f801d19161014a67938313be284cbd051f990f2218c43e800d18222fcca728bd5183a2ebc215835307524664bd280dd21a208147008be522ff45fc0394205840a068c42f50d197aa2ebc1d48353085630445cc917f1515430e052817d0d221a5c2d8904d0d5e10440d48c5b20c31664164809e90c721e443e800d1ed6238cb678dc50d621bbc00d8d4b003e0074a6780452516218c830871328261edc3389254a16f580c5d650b58cde4eda844c8450fbe17fa813c35b21853bee4699027119d33f64758cfd2d9e3e34a6096ac99fb23ac67e88d29d870ab4154831104e13a863438c73115e422268acf7b0c6d1c6e7468eaf1ca5139e1ad8f2b1d190fce3ed8866859b123ca99400d89ce10946068bbf059a0fcc39a86d9183600345f78c0d0db2306c36d86d724161884358871b29ae304a38dc62121a628a4b4c8be106863bea1f9c42509ce0b3436c8bbf17de188460686b10e6a306c7618bd0859b10946068735084a30145df835517de188460684e70d620fcc7508c1b21a626a44c294bb14522a7c67a8a4b0aa21c6c16694f718250b3607a8621249e148c41990ad059a1d6c3c488c5172a11242308d1517553a863768f8d29823a8447092709d432fbc310871ba22230622a5c3d92a010fce2128c0517de2efc5e884e70cfa434431091111832152c35893311f1a0fcc1d383bd2b062e54247914e8a972abc7c6442589ce152c212871b0e6a2eea38dc6d90dae1b6c3588ea110f21cd45f58d4b1822303c210871b18160a0c7e98a93151a36e44c6915d2c3603d473c471b9a962fac47f86b11cb20d0c5bc86ab174e0f5c23d871b09ad42ae1f08fd09d4321e436c86b10e6a30445e69207181d216666c9698884b109442c8879181d21665f5862122222eea2c3c7b91ac11096273854b0db21b5c36d86b110b22ed4aaa8bc328ce161c43c94672aaa2ed47508bb30a3e52ec7c983d708f60e7c1ce80f504ba10943ca8b849d432f0481c95608b0f2f0c33e88791762)) (q (ReplayFast.packedGroup 6 0x2accbe35029a8961a44347817d0b2e1f3470d4f578592574c9d187d3073a165c19088309cc704040cd8d751d8a070444e91ad07da5c940bf8d23112615047ab95791cc61ac47f896d508564d7a731c10102fe348cbe3865d2a2a40a26bac1c10336227408091a71cc635d43ed944b0536493496ac6e70dd65a2c930c2f10479493632a8e230d1d0a6e1f6957905365f1a8d3c19b1d8a040214dc6b11b9107060cd889d120e04040e086651ff63f941ed8ec51a8a4194164905f0dce1bac00e82572c2a089486487fb0b7216f414d50c9a8b25a6a82fc6571c9a430c0904d45ae4a05fc691905f0dd6351400d505f82fe348c32b8c97218640a6826944b1ffa39ea7f8ceff2da907060cd889d0202070402d8ec51fe240a4449888f20be469c3ed944b2f8e1ac46e490c8a34f0b2401096c527461f4cbc08597106242a618a82aaa0bf5cb412c8485298d40a601081011aea512c81497c70dce1bac2a0905ea0530b241ed972d04b25b2cb0a86e7295d3fc6b3f8e632e4a05fc6918893111e3d5c7618a8729164f6a7abc11d090a121c5a983a09d8b22742cc959128964fac34a96ab02ee0b1c3ec832108163ab617984469cc759fcb92817f1a46150432a86590dd639ec6a2c2c728b24f6c102c2f3194d07060cd889d020219a41f28205038235146ba87db28965f1c3588dc9182201cc5f24dc9913e2a344c696d49aeb0b249d187d30b2e388c41883212d3619526a2c1171b9108162cc959128964fac34a841d2d563fe410281530ca62b5c2de851283830704b3f419b8202066c43c91ad17a6303c60a95a9172e5f048d887db1a8a2dfc07581e91aea2f8c727c1012b22393c16496c527461f4c11e85972cca20c2727c6652cfe45c4a2e84852e4935168f1811707ba441c37396cb263d066e080887d04e6351443c91ad120e2f4c6078ae9183a2d845948c1516fe1e0cbe080eb077e07a46ba8be323563f944f28a4314e22a841ed914b2daa2d7c36186c106a6115ca7b8c390336413c9ef954a9aeb141c2fe8d749c6f2d5c1d04e2b808e01241d04d4587ca21e44838bd3181e2ba460e8b61165230547f287350f065f045f191ad159f141c2fe8f610fbe1f8496a924c838304440bf86591a461502080c87d001a07040808acf08f221e4abf420389ae13440d18202959f04045f48bf303822b3c43c8bf110662fac39a8b11093e21f40068d4517420d4c7568b8b04621e241fe83ab0492031c4ca8a59153e0a1c7428247202e202419b4acf82022fcc5f5887928311d6e76288be87e7454c45141018382040447e883310fa00341f984792a765b3c46992611a961ac47c1871324f6504caa293c487e721f400681c1020220cc43c8d451cc63ab424f862107e62c646048c07174a2e3ca40873506a608c43c483ab1422260c4ca89c114b2324c72743f38c4221f400681c1020220cc43c8d451cc63ab41f683f30e6a38dc39a862111fa20cc35e87130eb655143db8acf0ffa50bc1a49539010210e471594929d5b21e447e834b0f720f848479787048652bc348808300fe1fc421b817d2a0621bc26c8b530c32440c1014e63963a2d546008c11181e2e9c3108353259e27045148a41153e15448bb8e67202e01941c290289c9f091c74b8287071e47ac23483369c6f2e645d782310f120eac1a9918b19da55145c04e2b8892469c032802d01d62cc4a184acf9cce2a847bd898706a65dc23add473161a2f945a28acd0eb50fce31088fd2a9a1cd4567954517c657ac28387871452553c9ea8a4d06961ee43fe83f30e9d35160e0887d001a11cc1eb839d073e5c5c04080830fde3514a9c93492a3e1ee48478f1e959f2eb493d8b7e8203070443e800d10f20404473847911a62b3c53492612ac21ac4854801f1cf63e0c00d871324f60114a09932f07c619c4aad4101838221e443e800d07da46b431081011c9e30445768b2d16ca305c7f887350f061f7471b9579175e0d4c7568e2a9c6f305c3ee8c11038221e443e800d08e60f5c6c4839d2e2e03d404185912b4a38dc5cc95d31b825ecc525868f1b6a1ac48ae4e4f90f246b4727838308e60f5c6c4971701ea16747ab4e2b970203ac1d6927b1c6a38ac8cc86bb0d7e288428484330862415c6324e4f8c42398c6058ba706a61f74967889f1452290454f8a931ef6393a731d60303862d645908ae10eb750c43ad8e669c6f362423988872c86043c71b8b81082a398c71a4f578d7a15445148db919ca2a3c5218aa11a72228cb1687091cce01949b9830b0be104068d681c110fa00346078ae9183a55345b08b29182a5f0494c8be31eae42dc93d8b7f02022e5c756c7bd2a560662080c1011d593d5e60e847307ae36241ce80f5047e2d2c7ab83f0a67f3dec4c3863506be0d7499f4ea58c423a92ae4c17f0936006cad1840d25c24e3aae1c4151dfd42a6534801d2ae642a2ad4d67d1839569e6428084994f1fecbd98ca6ab4b1664ac887fb2f6616f49f5841d20ce1bf2ac8c5991e025b1cb1195cb1dd555fe53493772152533a595c78d1655558653493772152352a7c1cb531cf63e0c9c15151a2a21f62aa5c42918c554067108c1ca9ef114c19484b2a9af17f43d18844a9971484b6f422d925e24dc029822d051d4f165bd8f6b11c65b3c930932ea72f114c79352cb82ee104a930c6ef24a71234469507986a6) (q (ReplayFast.packedGroup 6 0x2f045e98bad20a21cd420b83a9204e2a8454f8aa70c4e26dc4e8892b22ae3e1c9a58ed5ab32113c1fc4d7590f2040408d80350dd61b9c76a95651c6e35d48644e37822e0f7471b4ed590f2040408d80350dd61b9c35883db27aa09741ce844927aa4d0c76a97bb242a51629eac4992cad4f161a0825d05554d0e08b8e379c6e441a7d1cbb917962e947d18b8ea5ab2f045e98b971f462eb291ecbc3233630445ea8aed165a2d945f294351839469e60787352685434676a97bb1dc3414454f8ec5951e598a6bac21d206a2db208dc19b0202046c43c8ec51aea1b9c3758feb0dd61b9c3588c711dc13fae8688c1c9dc30fb441992d51dc2469c9e28b9d170e2a041a9823107561cd43c49239018e2a7a770cbd31fd63b826bac879020235d4332923d03353b1643c819b1aea040433293991d8a48f2638c5992d56205c63853c5ae4a006c22482c71182570c9ed517f9dd6195cb6192d69dc3303c5748bd3172e2d845d6954f06a6092428492d1138229346838dc122aa3b8488e4d758236066c0808879278a0fb42be8d750d621b9c375917f21a34344a72517f87da15f48bf92d4a78b066c43c81011aea1b9c37593991d8a5aac00e801b112638aa9ccc4851ee1413e4378865062a0d327a9c353201d2b3e43a80388afb2f8c283954e8237046c080819b0afa21e412c9399128b251460e411b8202066c3dc857d0cca1524139887904b24e64567923d0d621b9c375811b1ea6322c7b895030892485208dcb7f17a62eb408d845706a60b24a90904f20461054a2a523da47a393432b90c31cf54e6643c866507ca015c9cc923d1c9a430c286539980ae1b9c375850d1ee20d045ab910284b319941ed865104b23914726938f823e39ea7a9d1ab1b7e2a7c5528a8f148e3d4a8d5d03516d5046e5748b7f17a62eb4594835308ae46ac8278a43082a046c3588c888237195c6a296b502365c94ae4831927b515f60cd88790afa30746088be500e61f6c0808d752a064e3c37594e4928b25145d7535fab421a5a9a1c78719693d4e44f87050e121f6c2f781e9297a4cba2becf530afa066a83bc3530856115c1d494ab1a1d15f63dc8879020235d435886e70dd64b5483b83e5159e45fc2be52d5979a469c6075077a2fe41da90ac7db242945fe8d38bc522fe322a8d3ce21151a26346df88c1270611247b8507797a62eb45f1926b0e6a1e1c2838f71058e0d04a818b5720460a94a2a8227082a41da6bad23d1ae915f65e98bad0afa36fa81ad7b91c413d4e0cd810107b6391443c86511ae9096632883db137a19748df839f04b21a5c2438b5702fe5632328c3db1c8a19447624d758486430c70d465187b63914328457d954a291c54f8a8f0afa1c22569c227054d0a6e32a86571c460a6a567cbcb180e2e945bb861d86a63b922bec1e91c422dfa2b5c57f0afa16d430e419b959e15ac0cd8ad3159e15ac0cd90c9043a564c5c2967717352b4e43c9672959f15ac0cd80350d62040456786651f264464a419035234e2a844b189b713863afc8ec8d75074e2b4c7f24d759f263d4c54485150cb203d46ba92318722487cb2650359786466c81a8c08a3b32ee45e58b77082e1dc28d3d61d1f7a57f446151199ff62b4e43c8906959f066c43c911910f219f4080819b006a1ac42b58acf235a09ccb6a8a9f151e2b4ca8c5169aeb2303a569d4831ea61e645694acf920e09cc33483e5113646b43c08acf22332f0c6088c172af6307282fd1d917653d4e82f8bcc95a73d4c5698bb09ea73d4c8ec845119c53d4e3ff8bb31736141c2fe873528d648c47b08aa513fe1f7c3f08a471ea6156a7f9c41713ca290c8ad84ad221e0fbc3d14acf959e2ec45e68bcf15a72f1482e8ce2959f3e4c567961b2c9e302c5d38bdd15422a9455383a90a0e17f44db89ff148e24ac386855b221e3fca567cf93159e2ef4b14976d16b22c845708ba917be3ef439a83a90a0e3aa45508a9f154e5cbc4e1892b263a456c44c8c38959f3e4c3ff8ad31f7a2a8454f8aa3154e26dc4e18ebf13a23d144959235159d3d4e863870c959f11443ff8417228a0fe45678e3f27322cdc4ed83a903ce03249a182f8959f1ffc5808ac1159e2e7a569c7ff158a2c1459e8bb3159f1cd4567456b8336040443c8907234e3d4cab2856b15a644622b5c665022e0f748b486590ad6226a7a9c10125aa19a48d3819b006a1ac47a952d5a34e01740cd80350d6204048b48f52a34f21e44838101033600d437586e707b63d5c03d825d0742045c02d839d06320c4c19094590fb20a8c178868d194d45a608b83dd01a30344aad514f96a6531a864c21d17613d4e7a98bc306aa58fa7a9d169043a2ee45d88bb3170a3d4c5b6505fac9e2de413c8bba928b0d4c4a24f5787b63f92328c6e70dd619445a989bc9d8b1b9c375801d28b93916242914e9b930ea47224d75973a2e940a08b6a9a8b195432b84f30537374434b41c1890a121c03d419b8382066c44e83ed02020a6c3328d45234e59fc6ba95791d8a1ac437386eb1b9200743ed90c89d8b351432b8e4d20be045473d8e6328961a3c3e686909cc75b147fe8e4f85de08f26bac1010cca393ca2592d50cae39343478691023e1f3473d429b8382066c44e81011aea3b14731967f11263d5c37386eb003a43243ed944b05365b2caf44f57820240a4b628f57047a) (ReplayFast.packedGroup 6 0x2704672974aa36346c45cc5419917e2a7c54788a1085629229fdcc0f182a2f4c8d88b96a7bf0d4c86053d5981e3054ba58c538e6a33bc62941018db604029e4cbc7173a2dbc9afc6211d194d26b6080a919c60284161c2c3259708dc965856ca6871b6c091523da65e533ca098d4b2706483c8dac0ff01d60eb40278353049246d28b4d3fb0db63b12392c8fb0f721c946cf805aa1e310546bdc8c11af62282868cc1117ca2f545d78b9908560ea41a991d2a1931ac436b86db299e504c3898d4aa16f2fc45f18b9721e22dfa85ad32f241e533c8789412a0eb0d3417082eb081541869078c8b2bea352a814c2f104753ec6189886c9ecf2fcc5d786ab17013cfe645926b299e53949c193f7265d0cf619e82389e5323fc57383e303fe19bc9db82a18f860a8426b4ec587c607fc85a4e8b98222fcc8ce8be5182e38a49e48e2e9cc71b4cb6a8a7d15422a7c3108a8f06a6261c39a8bcd1892302a6ffc3db137a2d5c1cf4deb93662cda6bac8ff03fe19bc3964d4587c607fc337815298d718845d04c5984061a64ae0949f150211dc23a807b15071124aea975f0fb61ff46cb8c589503570453d8fe118e129f6a0c8bea94eb325c9f5967f0592005410197172e463f1c7f085b90fb61ff420a96b918b219bc5338e81136e28be1a98a2e94cf2de40e18b7a9477325c347963d295e31c400e8c6b1ffa0bbcb62475f94fa29fc533802714762a0c5408a750f1a1ffc28f862108ae339c3af8fb099c716649f595c125c2576a638d67f0b324fac34c8513160e2b5cbb5854498b330445f993ed17c92926b008bcc914f0f745b34831abaa0b0497084108407303c9b782028da72ebc85b8ba68ae30d4c1d483f284075ed46074123823605f4b608f23013d046e05280a70ae104060be80a5090e2b6c20992492d82044cae090610245005608080150dd200d494688790236080c4718f3f2bae234a2afc47911a5046e37488790abe20c4445949911a6122c2448cab02361b4a418c0a72085080e05390c2823717949af40158202046c00a80350d621b9c37588791062199410188fd0f6e00a4ae3956506865c2c40b942e8407199443c86b11e5201ec10195670f7a0cfc4538c1122d235ecb0d48a7aace3164af788a7153e2a3c5248783182931667c98bc3182e30745d784211b462a4c52789b71a9e28bc1138cbb1701229eab38f932bde42dc5508a9f149e3dec4db8ebf151e292460a88a71512015c28a856a9493368cb0648a795d22f045b08b29182a2dfc39a80eb075a37fc2318f671c4d080e3328e3708f60e7c1ce865304ba0c4402c856b1112080a418c8790202005401a86eb0dce046c24f88311092564c6f595932aca52c4ae2484991fa0f84014834b0f7219a47d2805b1d1520c643c8101002a00d437586e70d62046c794807b106211ec58f839d2bd20c5c18f8c58906346b4418884922d23c5cbc84849951a2a5c4c68a472bde1c14b758c169063303c60e8c1517c65774671465181d60dfa2d5c3ad0eb5132e1a1847b0405066e040807f0ff5066618f87d881ab012c023865c802b21e40cd811b0202005433281992a8a035437386eb18e216ac328906481ab195c7268d451ba20354b58802108ee04820ccc101002a199443c81990236132c37386eb0b5601ec23a82c71c8e5c5c86580830b2208f43eb82c30b7a5b0c2ae44cb8cca195432b85310a5a0354164953700f611d47318e472da608f483a40d5ad6a0354b92847518b5005643c81990336046c08084cb002a1b9c3758c710b5609fc328c01d08ea3dc213fc55d0cd209fa2d5c6eb0dce5c9423a801a84ff28e45338a7f1ea6292200ac1012f8e2acc6ba827f004a0b24121823d0a820894ad0826f002a5d1a13fc10104fe16443f7935f1092012a265c879023604042d58879106109fe08086512f8d066608081990dd61b9c358811b10f20f840cd8ec50cca1ef47f2918300f611d419f82c71c8e102cb8b84130ffa432c20a84cb0b223fe41528e012d06089c6e887db0cb2145413f88a71526293c8148efd182140a677e8d4f182d09fe6078c1d182a09fc90a4ec58202066437586e7023621e41f085ab00520d2c3dc8c710cd2016c15582ad16ae5c94bc045ab8dd61b9c35891ad00f6434423a8e470b565a6a0cccec50202046c43c83e1033619943de8e4d2306195c0cc8dd12d6211dc23a807a9d8b040408d887907c2066cbe390c91063046c0808ec520520b249d197230fa6165c23a8830a42b2eb41a98bad16fe46fe1d68ecca1a346b403d8475058e5c94b3f859918be1f642d5c7db0ffa16ac6088efd181d16ae8688efd182e1cd42d550d1982a2f8c39a8f60a19323f41a587b92f0d3b160808eeb0336046cbe3944b2d8e59fc6bad72502fe11dc23a8d231c35194635781770d2e46fc2cc80468337046c239810107ae362408f839d03361b9cb2b8593a196391a0cdc11b08e6066c1eb839d2e2e020c2c894af0b7e4e8c9a4419b8202046c1eb8d89023e11cc58f839d0ca239144438b532c86164c29b86970d1e05dc43c86af0b762b5a08dc101023600d435888791aea4344334819b2aca0874ae28bb120ee2e6a0cdc101023600d435888791aea434437586e703360f947c9867d1d8a43246074ec5a1a23b144e08a9f20a259048cd8bd5175e48f41a0931d047e440a864cc1d2b66))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1794ad08e6b01a912ee43c869102ee05f43478c9727d6164406a94930ada5a4215ec2bd020212ec81b9707289512ee15e84bb020115f605480a7161e1a3a2a1cbe5173200e45c044bb992e20949f5833da102028a15ec10110f20cf43d882bd2896117219ec879067a0af643c82bc88bb5b040918017003e109600e804b053d0cf6a2596c10202048c00b801f05350af6b60810102464fac14d87b1053e012c150d081104e007214fd4f52c490a6e29f9625104e0074a0994cf24d63ddc01342658eee09941118cc9291909663bd90cb0ee908de4128c2a840717942f0877483831ddc2f4877a8203005408086d91b8a00d60808879002a1b6401a901f11ca233c9468897046e19ac414848d091639ec00d81c10a86080a11bc10110f2005436c88e5119e1ff401a901f112e20a4246848b282655cc00f801b1a9649aca6780270fba4fb2101c48d091611248358f8324d6533ca2e932e8383123424584492ae641ac7c1801f0036352c935920f28e6009a080c01510fa040421286d50069040600a81010daa1984829865704b2070447f82031c9a39ec23a857c84071b5432b8259249a388c34c95c1293e0af4205847308ea0a6c70d81ff0bb61cc20e0c01502021b543308657040607043db845c8383040400a86610daa080c726865704b239ec11b887903822bdc2a296a32baa2c1c03f8ead0ebd09660be81d32d6108de43c917104b2047cb65968b046e4b2c2054203802a040436a90531c461a5c0be8661249a570415e869d0cae52c400a81010daa414c711869702fa198492695c1040632ac55b420390f2070636a8722820321e400a810111fe070414f86b10dae1b6c101866b20721b4c03d833d1f9e22449fc8415293e1a6439981ff1ecd080e1018475299e352c9c194130c42147c98c420390f2080c3928e591ee242d2101c2030da63a2c03d8f2914fa299c98986aa853f04040e0801511fe0fb443c829f0cd642ac942857d08ee11d403d860b09761ca4398889b2b8207fc9e8429f8202070400a829f00ba0a848b482432d461fc42be950308ee48f22bec5452e2d0a8608081c110f200543698c59054211dc53a429f820221e400a8725053e11dc150cc5914750a7e00a810107c25ac40bb8545293e02141a297bc8383005447f847307ae36241ce829f03821b5c36d965683830f5c239801511fe229c0e081ff0cda53b4a4f84d2853f0c5c188841309ae07fc5b341c187ae11cc00a88ff2d62229c7fc8ae703fe19bc86c82a102b1040643c8015038223ec08086d70db62a042be866b0f6e185c44d93ab1f620a7c1f3814b12ca4d1cae0457d9502005408086db0dae1ac40e083ed10f22a0c864857d1fd63dc4a8184490fb6408c6bd841510bd2a0e540801502021b6c36b86b1038221e44188f3f1ee2540c16384490fb6408ca1a946b21e25152540c01502021b5c0e088fb150219ac3db8617113652cc9d54a81802a04040e093992191296e34487cc914f5ac45b3839e8f9b39ec6ff410183820fb443c80150486151408096a305821fc4aed8c5f2a061f4c70b85470ffa4de43e688310afa4344830817d0246296c208483191f61ee46cf47cd84863cfc0be81232eca112416087f1286a10443e9946b082a144e3fe8928820321e400a93990202007c73d8b530a8e14446ff83a126f20f7485a41c1802a144c0e0468987b63912289c6db10f21b5c03d8513058e1a24969948115ee1f32344c40b082605dc344868d1d5a4c0a0e0c879002a07042a287231062520419087cd8ff60bcc583875f8f9a5d1a391c5452d625b040bb949319c63ab42b696c52cfd15160418699295d150e02b82c387ca556a0e0c015058619ac43c81010a8a150c22481c10c1658f42cb86992b822c1caea87fd19561f6c39194191822305c8d88bd48e471ef42bb857f09ee015ca418c11182e1e0cad84543802a21e408082c32d6205dc7fc85430e4658f42cb86992b82524c75695da8e4701ec1638e470816432c9a44545802a21e408082c30cd6303cbe085450382182cb1e85970d32570458395d519561f6c9fd87bd0aee15fc27b805727a9151643c8c0f2f82005408082c32d623fe42a193fb0fb6574c1d288a70739150e33587bd07b6578444d839f2c7a1c8c7008b66858721e400a820305861ac436b86db1d1601ec7318513890a391c16390cb1b3a0e941ce83dd165d0b0e00a887904062a0416185430a8a2a0c9f542c3a97a0b0c96988312902144c16387fb05e20bcc56b957527b61d7a161d6c1268631c451d8fe121022a0c86582c2a97b52f496988312902144c16387fb05e20bcc56b93db2c3152f6b60934318e228ec16490812b822a0c86596149503005443c8203020228ec34e95c105822a0c0e08a812d823ab42b68ce32b692a0eae082c10d3a1a64541859715023ab43eb54b1aa3e408c3ea53d18f0253ec9e84fcf91fe19ac8558ae71f9d0cf63088719293e0cf442f80849ecf3d9c53e86ab2933299c5bf53d180b24f44abc948394fa299c2c4c589113d4f466078c152a9e13dcb9f4fb195ee3ec424d429f8f6e3fec14f8f3f102e21b2969c6990b225a1c57b92d309354c0e9e895412d0920c624d86db02fa4c0c4189764a9035164aea849b2b821b6ca57547388560cc41248566a8d72fcc5ea8baf170251762158c80a86b2fc45d68b7f15e6) (ReplayFast.packedGroup 6 0x15740bf8d0c8abb122ca2d42a1905a14e43ba423981aa0816a1981008237270c6e440d581aa08e436d8101040a1eac08d86eb211e075c0be80a528422044791932a8473040406a82050f5629ec11c827f9c12007211cc11b020208143d588fd01aa29ec12c82390dfa193c44d83d70a6a212429d833d14ea2a0c13f423994f608e400e855c847320741a18df7201a1c6411c420581aa08140eb817d0202046c0e580a505421ecc924888911225e7a150c0d5040a1bac43c86db014e1ac4150897b0a2a14fc279841d15665ecc3e887fd0d5525ee06a82050db61bac15081d702fa3c8c080887903aa1ac43ba87fd12f6027c06d84a101ba1054620892917e6302460b8a8117c9310660a8bf117c6301c540ce731ada3b224bdc59909ea5acc20e42a181aa0814375811b03ae05f4791810110f21b6c0ea86b10542027c06d84a12e2e492406e81a7082a164465380f3083a1f44a958df90b6e1ff4a3d851512f624a47528bf292f73a945f849299dfe22f2355c6ab125230545f18c071c8634847644929917a2a8454f8db9151e368c27846ab9812305c60e91e917c90a862cc80d5040a040408d81d7083a14bc27a85bb2e2d081643c80d502020814150868d8ebe0072150c10101aa046c43c82a10d1a08143d887810d5610145b1926b003e006ca0987fd0ff2009c2fe97928d5721e410287b32d26178c2f590372ec609ac3ec8b1b194e11cc1eb84070d551a3653d833d04b21bf429d864f2e4a1a3483242a1820221e436a86d705421ecc3d8820500ba2d4c73d90b518ce3b12150c6d7067a096415086d712f51db68ce854282370354080811b0f5629ec4948e090eda0072494c10101aa046c3d58a7b10f220446e982432a7205dc49486db15012d9e5e9845717592c2e5d08c6b0c8524a619e892929192a0e15e8d9c94f7179c2f58774823721e408d4a3b982e1e645f244f197da555c321411b8202035408d84f10d1a1db60be81d71e451a36102801c89e3040408d80d514761e043d9868d040a2a0c0be8a7b013e166420e944b0fa213c43b68ad69507006c00f8a828d1b040451d87b30f02046c06a8b0b040b005c41382c70fb21a34102974696171b6cb54801b1507322c5b1926b241e009c3fe87f9257128ee51d811b01aa040454186fd04b20cf4b9294f8950728ec08080d502fa2a060eb8a7b0976166420e904d081929ee0ea81d724e129d637e94d504b128ee080811b01aa1b6c12c833d12f71574494c827058e1f646ce85990095157636d96a9003612ea18ac31506221dda15ec31706361dda08dc87902021d7c08080d50bce17ac3ba85e30dae02a4053888f206e2c1ca2585bd2b4617a42ae40d58202035415e811a914f052c02c489796f62e4c01c8bde8e4714f4829454595ce23fc335857f215601621b6ca4f0eaa0db44c3445daafa2fca15ec597104a5d9a08dc0d502020af408d430386a625ea15ec8112d46090e16087f10fa5046e06a81010236090c3d88879057a5a8c444888f28fa072400e969105e2005a15ec1230541090e08d82c901aa21e4080887d2d4601fc1218449067a121c23b817d0822105463682ef0ffa089412d83028487048c22e82f12d21046e08082430f621ecc3c080d510f21514b51861b00fe046c44b80f1057a1c8c413876d29ba414c6a290b4912f325c53d801b25c2005a391c2bd0ffa209c9358c8b003e483c3fc92b9004d0af65858599160d046eb51807f10f2029408d9343013e316c0e480f3111219bc398424381aa21e408085452d4601fc15e80a502364d0c04f8c5b03a611dc07982430cd235aa15ec33d2d8212ec2cc801f104e2c1a121c10101aa21e42a296a300fe090c160887d014a046c9a1809f18b611240e981c914f60374079841518da1ff415e877b0a7e3fb4181c3031252305c5ea8b990fba3d32181cc1516be2e5c5e9968f06a60ea418142bd90fa08fc15e8929182e2f545d787dd263a444c62342bd97e22d7c5e9835307524662121c243067a117475694928487121c9a141218102412a06ac24301aa21e408087ab024220443af8777067a096c23b872284870354090887902021eac1218101067a11dc15e475f8b2e209465840d581aa21e4080829ba06e165ca25868e81ab048406a829b08ee11d400e429b82020a6c3d980d510f21c8e08090c3003a5a4493080168537048443c8101067a11dc86140d58242040414d847701aa0cf214dc72301ab04043d8887902420a6c0be817f081203549f5944b18bd0a6e08087b110f2048434b86910b621664a2586af28b206a462d809f01ab035414d472390f20484080833d057b05f415e433d84b22d5c6558776857b04043488697209a16c42cc86af097606a4ba38c5a8243048443c96c102021eac15e881b0eea14e419e45e1aa9a301c5f88bd3175a3c5432142bd82021eac15e881104c90af643c81010f560af225dc04900961dea15ed6c108ba20448118b0b02ee263a090c101097621e4b6082bd0bc2029c29e86550cba19a409083d7073a223c1338eeb2ed61dd22f0c879057a5b0408085e128961a3c9f587c921020352355c88909a117a629c8c408adb55345f88bad0d562dfa25dc101057a12ec2b6944b206e040415e856d0976512c2f0d6c10246005c2bec01f003a03522b6c101057a5c1c25dcc970d1e1a4425d853d0afa)) (q (ReplayFast.packedGroup 6 0x2e524bdc6bb0d7e0bdc5928b5d128e24cc61c80a90c7e20bc18e848f17562b9418c8449014a028419e897b0f0215248218b9506620ec455789e314de12cc976870323721062557c3b106622c94572862119ca42b455789e5132e270c1128e53044e5c62557d2e708335c4c3d18c63083212b2522c0a9014a3cb419e43b980460ee43bf49e98fca068ca2d848f063a3d744f4937128b6123c5d5855d177e3d7460986210c8628b45188a01125648848f48b9493d330a476c8ba88fcb068ca2d848f180a30a45d246ed8fa61ba6a3c88af2dc10ee62798eb483471bb437781a31a1a2d4c00d801d00960ee49b1810087731bbc37681a31f1a0ee4327cd251a950ee60d186ed0dde0074686801b0c9d068e0d186e902020ee474c882b04d222243bb46e98346040442783b91d32236c473953314d20bdc37786ed0dd21ac455787e5148a2f1c9bd8ba117da2e2c20d89e8948b2abc35886e90dda1bbc17b8a69034604041dc95331d32239c46d87e50c4229145e78b9d06b6320c28a8fa9259e28a2641c2590f622bd67bb8bc4948b0404427882b148a2ea45c996291a560d6c1d88da11525291620d8101109e20ac5228d2b15262a5c54c8f7b1b72291c4958e7d1d921c1427b8af50bde436ca3d4c25807e3e22522cba5171e0d6c2258a450cf11f965dc8b05167a2ef45d88bb5184a14547d48a291b7233945478a4319061f92612cbbd04b24d343c087b11766141ca0a4aaf8346040442783b91d32236c4738a6917a62f045d68b9708960ec41dc953302023a6446d8c15109e239c5348d44948b275c4f1484f8f6631021dcc10110561bbc37686e9063a0c6419e93630fb21ec49ff41a394d21ba4557800d07722914240882b289223ac1a1884f201a219c72b81a2955f0ee4522849f0dd220ac17b86b11c9a2abc5928b5d180a2fbc6098c19184a0e0c86785151b462a4c54b8f7b1b72291c73991690e0a1c2406081b3025617d47c44c258dd22fbc3108b2505ee1ac45d58c25145229048ae8e8d0e0a1c2408285f51dd23eec0c88d14984b29a45df8bab06b61ba45f78621259d2abe4158aaf04d23cb43bb4aaf90fe220c3c08c41212529164708f6287731ba453483b9001a49a437483b914d237340064a07978e30a45d049fba4d234946148ba68fcb34e45dc8bbd17820fbc73e8a070e0a412c52891990fc90ee6374882b14d21bbc37686b113f62abc1dc8bef17a22efc60c86211a562a3487990d904d23b443bb43b99d2620ac43f88830f020ee43bb8269184927ee3748a690dde1bb435889fb12163a6418e833d28b24d8c3c087db0a2a21fc5f78bd1177e306431086430836401c45049fba12e1ba45f78621182629a45df8bd1180a20ac358924d248e09a43bf8ea10a2a27ec5ca8e7715f527ee134882b0efe14543bb8a69177e1ba45f78c050dda1ac491087b513fa27ec500867317c214fc20b83551a0e36d452285fd0b321dc48b4870d01ae2df407a81db279949363748bef0c4229a45df86b1175643cc4f089fb249a2e54b0285152441493653491e9177d488662087b51c862f828f4c44b1acd43ce6da8c5517de2eac321844b0a2a4d8cb02823f21e62e5284bc87f0f02310484b51b191521f4a0d1c4d109ae527c17981a3088946661f78a07128610b449b51718f0a1e745ee492d86b624b26d0c9c31b720e3c6d08fa8a2d31884322515386622e5a3bec7b50ef9453e5ef8f9f09e1444e7398be8a2170294054833d1fd143c6130948ea1b309a405c50d19d222cd2864c0572755430e3cf8b92a15348445cb50738fba1cd49eb889e9e173c2c6c25065814e165c75a4e599cb22362830cc271a9541261ef9048a0a730542108bbc9e533ca45dd504d83be2942825c5a50e09410e3da938c91ab120441588d4a0730eac5d5501fa086482a7f5d3eb0d1e1a442c88171204657b27b3cfdf119e120c4854f4da7d61a442a081cd09511fae39d87ea9c7308fc6c24423884638e4a234f3f868e0ab417888689e5310846074eff89062d8a768c8231da2166429f936316ae0c5c74c88570fa53b463468d8d06323a6217ac3bb11050a461a284cf05220bd2745cc15172e3a0c5e94e63905e516c72cc8cf0902242a726c8eb27092bd65e28b9f15ea2e22722c6411771386e5e0959917a538265d6931d17a537fe0f98ed09b3f1e743cf8b88895f079c2574297905a0a5a6cec819195135ee24794a49ab30984a634d4597a62e5c8858bc09a430ef45b44d0d8dda1bbc00f4ce3885615c2664c42b188e0d4c1d491529957293c6a7445588aa3c9c9334ca78f36470264bd14f219642a2638d59709262d5c9104c67872235646ab4c5facde2eea62dc6ed1a1517a63d585e88537040453d829a98b329ec10186969883209c9c64a83904a5d7a540c26107b646dc7e24a7597622e6c9fb8b6c9093166475a468d904e1f620c0c6970d1e067c0c042658202035413286ef091a3fa22f4c8192919099606a81010bd21ba437682650f6225ec346884892f7009400e853f105e41ca424c0d50bd204043768a69003e193e5a9804b26c5099606a85e90dda0404132864f0d1b29a400d4265803a55cc41782648c9f03542f486ed020229a400f84ba8bd30354080855d0d1a08e4327810101aa15742f486ab90462d8a2f4c0d5020220b405185e91d1e3baa327c10101aa) (ReplayFast.packedGroup 6 0x30a45d4429783e657ca0d1c6ef1f29048e41096468173048c0d181011046233c4738fe91b3a0fdc13280b90c9e49cc7be82970d22195c3af88950eed0a5e09182650172068c0808fe91046233c47383f71b3a193c93982970f621ddc348875f9566512cb24464f9d6a165c81b974d15050a5e09181a30202208c46782651fd24dfc14b853f11121dd214bc2650202316c47382968c6713cc29f43f7824604040d18f6e82eb27b432441238ebe068c1fb80b90c9e048c0ba920b10ae12a40e98fdf1026304c08f8fe9181a2efc5d5835b022a2df460c8c1f0e6a1f748e093bb0c6610841d683f282eb20a40ba48578c9e215c05c920b0ebe12447ef8813115d215e05c864f2416215c60283f71832048c5df875f03462eac4578cfd10263fac5e88b632b9a34ac2a08a99189a24ac97e8b7c915f215c28a864f07ee30643af81a31ece1ff46098c0d183e41ca42bc64f07ee30640918bbf0ebe02e40d18fe9104650ac29e844929823ad45e8890b175634ac20d835b15262a344e18cd707f20abc3e988570ecb1ddc11f931c87ef193c0918bbf180a1d7c0d18f2f18261d949bb88290b2e4cdc6918c4f08925dbc8c6815b115e2f4428a85310faa105c1aa8be1055e0fdc72147658246193c602875f0172068c9058a451d6a12447ef87fd023e12a428a8c0d1e4a2f447978bbf183e1cd46108c4d16fa02ac1cf823f074e105c075835519721d92610c491184129169058bbf17562914254811503a62df46d7950517a129165d58bbf25e22f442258515148a30349058f2f1826307c39a8dad0ffa1d8452f82b31c862f846268c829b5b482c7268fde948b29149054d67a9b202aa0bacd23189e41940ba8f8c984330844694c4d822a4b8a610c8ab1e992abe7d18c00948b3fa4626942a93af2f2c5228bce909b21345de457d803615f23afc1a30246193c602800d1fd2208c467875f0b2e40dcbb18c210fb25d346098e610efe14542998be10ff6165c3ec82af08922efcbb788af17a2390caa989fd06aa105c0ad95fe8ebf048c0d1864f001a3fa49bf84491046233c5df8bef0172482c75a875f03a607245d58bd106b6359c60c890b13ae3b444e08d2b0eee1dd47298a93047e14fc5be8f7b1f4239cc1d383b101ba2aba6b3c75f1d6a3fa49bf844910462efc7978c1317560d6c5e88bef0c42560c6b384171a0e0dec5ae8b251b19359e1ad89c113c63e846b3823f172a1ddca53877e9b1b33946838dad0c6930862cb8cad2ec6363473087768c9f068c091864f10524ddc2cb97630fb25194010906493f703747fa475f9fd2208c77f464f8172068c4fd8eb50c9e11fc610464f834602e44fd8eb50ebe2d8c248864e96c7236478e88d293f702e45b189fb1e3e120c3274f1f96c627ec0d18c21984251226aac8031aa930864758f3a96c702e40d18fe910462d8c2418c2111053b4641187ad0f5e215c29f87d326c639be111826a8ebf1d7c41481a30b2e42c4467475f8ebe068c05c8e6f1d6b3fa4411849116c51d7e3af8823034639be79794488ebf1d7c0d1976f0172048c2498e4d919e3136455944e8ebf068c46c41238172068c091875f189a407a3afceb52416123478f8e4c824702e40d18ed102461d7a626c8290b2e313434b8ab302ee569a091c38309124ddc0918f828ebf3b440d1875f10524f64737475f8ebe123423c80b9270630a48354f8d990a1aba3afced103465b0409180b90ebe55849bb88d9003e00744098c27004d3ad64148eb5119d3b460d18f2f01721d7ca244eb58b2e3134b7f88af05821f523afcfe9104612344678b630b2e1d7cbb191509d4332ec10f82709cef0ebc5d44d0d927624dc48a8d0d02063f2a731c01b1c55396621384ac8d77148c35d4e57a46a34e441f883d25d21e8a726c48d11b135561278e849a8b010c01f937d162134364a1890d0206468235dc6bb1f51308e863855a90bb21748618c1290bb1e6c3cb8b9490931ba4609879d8f3a2f7a374c7970f322f821dcc50717c102e60d180b902020994a2d882f063232a474788cf0772442ca2c87d9112a512c2d987fb0cae1a4403f8d548773068c05280b9020220bc132945b063a0ee4054910b25224d8a05cc1a3017212049cf40b99846068c686848f0dd22f446118c051832068c05c8d0d09162efc6958a9912562a3466b8a931386106c1908e5917de233c2248b5d164a2b940528bab06b60fec97e815b16fa1a449bf88491bf201dc6069749172a457c5f0866700ae45fc2c0885d2a41343646988d91042242a641c27916f9308e37481a301722fbc4158c231fbd281e45494588abb008c2ae48d78a2a390a374c6e9105602e40d1977511ae281c7ef88cf13f62126885885728b11ba60d1882b1cb2068c534882b119e1ba405280a9115257da374c8491056236446783190dd25162424c0a510920282611c8cf063246c2522ce43178921365dc8e4317651576296884c817318fc05c855d14d200322aec0b90346157441088d72eea27ea2aec55d034620ac72c46bf8d7e4c2205cc55d0c7e068c731945b063a0294054910b01723b424f4c3b51845157631f855d14d200340d19449104232824bdd2772a191f9641597748abb068c7ae93870aba2f44376ced9179d157641781a328b60c74052855d07720c644678f5d0fca27a45228bbf18261bb44bd4aaf9fea))) (q (q (ReplayFast.packedGroup 6 0x2e0262ecf7b0a925e6c62e89b7149e32d43c08df1173218d443a919d0c462ffc132829b178619a45c0865108420bea62ec8710c6928ee2a4979b1ef6293c5b28b2d15da305c51d8879183a5b5c3ee874f0eae21c439c87370466317431c4d018fba0bea67ecf4b17fd09f613e8ef0997708c43cd87dd245532e63d88c110462353a652c9b71ef61dc41aa8bc301aa49745ff4c838a32147461d4c7186a6292c52a8c55133a246c04d828b025a0df262dd11507420e7c37086dd16ad313e6838a111dc60e041ac890d085224da540c6b318161c4c5ef87bd0ce2015c5408ba90e262f7c39a862906a64c64a1b8c338a2a446a540c6b307ca30cc43c839f182a03d45404c3387ba1acc3808879182a230c605871315022f7c07a8ffb0ce23fb40e484c1040d2a06314873522ba28a46728a8f14224bcc481c36b1145230e3d98a80833339840cc469383aa1bda171c92113f218848ae86431f12003c293404980ae0f7c12f82e30cce19b402442e38afe5d7429794d280930b8c02b83df04be04345a981f300920d1465d82ef09b1012602b83df04be04345a984770596074c0f9814f01ba073c0eb848305c63fec1308291120601240d4852f0eea25ec3fe8693211a1124461490381ba073c0eb844901e2008c481947910f5240e3fe877312f615ec6fc8693211a230e4618ce514d1043615582a9068a08ea024cb53021a0122461ca9f1186306caca888285c70a4402b83df04be12fc26082ab19762d4cbae81d308ee120c338866d029e3754481823b00fe03c4a38857b0ee651e2148c05707be097c1a5952319762d4c0f98c3305e20b8c17782912eba374c3b985611e7d30ce02b834b07be548c65d825b047504361ef80ef02192d8e470848309a52c5e1ef80571d420aaa37bc6f701721bf256fc1f920612a0e05c902e94d318dc522c6230c422f9a12fc25f067e0aaa4d1c5330c0a15ea42bc0a9014a0cfc1558b57099d1f9653e8bf28ecb16f4a34410d821a07cc7fa471d9f8a09848db46d98bbe17ac39846799e22191a327c34d061e0c4c205458b876209246528eca8afb188c5ff44e1944233945008a410ab6431c38744a984623e148e780e501da4aa214dc325113619f408080d5178621e45408c1d175e108414d88ff11f62f548cd8c170752108c62487dd14ae2a4c5468a991346039407689b719ae24ac59b844f2db90a6e192810101aa2f0c43c8c1d08422a045d7889b1e2e2a4c7bd89b7145e2e042548029182e1f742708bf32a863994427829b2f360374b0794e489c30c9444d810101aa2f0c43c8a81175e12a40148c17183a10846048f17152626dc5178b8113fe13842be8115109e39ea2becd930cb2235c5f244e190f20a6a254cc1d08423c5c54989b7145e2e0454c892b06aa2f5448383a90ae238fc74991f901ba076c6d48153022a5392192c3db175e0f945c080eb07c22f5443c8ce318390bee43c8c1c85ab082c17d82d504a60c9419943f788560cc49b584ac842310ac22b8e2125f62a644db89c312560de49ae92d0840b127cb3141a3877e4b1a0a2d3691d0d038e97688450b8e1bba05cc0b9040a02e436c80e310524bac2c58c4f119d038e0d1814501721b6479984a917de3bec46788d317a220ac409920b091a124462d8bbf1756038c60c4145834602e446f83f7177e306447688e90db205142708a830fca2d8c3fe920b035e2fbc6068bd10836304c5ae8ae5183e1cd43ee93fd2b1222846498a5d1526353c3b09159041e5c520a2c1a30172237c60c83f7177e23b45e88bab06b6051490582110afa1c748e880f5022a270472883b316f915f605c81a311be0fdc108800c81c706bc20d8c130ffa307cbab8c0d18262d745928ae5183e1f740714211828a02e446f83f711da1b647f492731efa084456f8d6a8423068c05c88df07ee2efc4768bd1183223a46098bab0896208c8e889e30cf22e544e0876503462fbc05c88df183223a460987b51eee2f820a2c1a30172237c1fb8bbf17560d6c4768bd1183223a460986d9014a20ac46c91d11382278c33c8b95042201dc006871d01ea39441d383b318e22df402b8145227d08460d180b911be0fdc5df88ed17a230644748c1306b6112c41591d113c619e45ca86d911b20bdc20d8b2515ca442ca2c87810f6a0ee43ed89a311422a4c5468a4f1ef6335c3ab874f07f208444388737240a18ec4d380c312390fde0d18a69203d068e05c86d907ee34cc1fb857d01721b640d18d0101721b6446a93891841068e1fb857d0c9e02e436c92470346233c4098c208c9f02e436c8f331a02193a3f8c7f1162e219a327cc0b18662ea22bec3f701721b647998c830afa29147b1938920c115f69238856895302e436c8d5f0c9e15f40e981cf0951320e24f80b90db23ccc522924703464182254cd6b09521a5c32f8e2298b702e434d944e87ef0fdc05c86d91052162c46f8c4f91d25d7a1fbc0b911da23a41fb8dcd179d308600f958496c702e436c87e515061c7408f857c87ef02e41fb88ed184e02e436c8a832e7a220a541cfe9091e3ad238ec0b90db235ac254865f0e3a4fac2a04a45948a309c5d34a459852309c5e643f7817223a44768ed907ed242e7768bc4915f17bc674485781721b64bb481a319150eee1dd8e6c8ebf122446946ef8662091488484b28c9f56e46af43f7979e) (ReplayFast.packedGroup 6 0x18a421794130e021bdc73d801f003a006c39a87f90ce2225499789bd1916157c51a8d0909ce4e0a3fcc42f28261cd43c088af0eb2039c14f8135003e007400d8027009601143fc97931fae4702457c0e7085e504c21287010dee007400d801f053e009c02580450ffa3a3c93588cf11ce322c4de856b0f021ef43fc920f0e6a227c8e08a9509ee3d144578578937b039c05c8425299e2d3c3598629085e504c3388923265d039e2179413003a006c00f829f004e53944de8d4b0ffe006c00e801f053e10bca0989bd1a96009c3c180e6937b1ec425d40e7884a533ca7286bd117a2a844de8ebf01cd26f62128621299d039e21294cf29961af400e801b003e0a7c0138a1313be00ec73d8b53117a47145508a9f1546293c6dc8f450c8e1cd43b18c9f14fe452c7718cb321a6284451a80cb137a0e941d0890d241e11cc1d383dd126e08c46458c4f01ce4cba217c01d0036007c14f80270bfa1094a6790fd146602e4a7286bd256643e2212c42f111e10bc3329413003a007c00d829f004e10940808b4f0c4621e47ba926a9a070f5c23f83a2885f0074ac7429f9cc6340c9c194cf003a007c00d804b008a10bca098c27053e322c20286211d7619c49978e9b29ca02e46828b4e9d77007400f801b0096011421794130f6e4952731c42f28261edc00e801f0036012c0228e629d3703fc78a85509a0b1acc74d47a59f660d4c795442f9a064e0c00f801d0036277c01d85071a0a1e043d587b91a9604049078735169e188c21787a51c3a3e1431a97bf0fce083c50d835f196e27ac6e294610d62147428c90a10d011e9600f801d00364c6a217c01d003e006c68287ab02022d3c6a58d0327061ee4907829f263653943118c8b07621cd4283801f003a006c50989df00761e9470e86352f7e20243f38a1b14423dec1af898d196e324c4cc8a931b7e518421786cd0a322a42715c6231d7641f2682c5071a064e0c6828b4f0c4610946a5873506a650da682c01d003e006c0258dd302010a7e6819383003a007c00d804b008a0a7c05c85e9169e352c68283531c56533c3118e632f7e504a731c66524a938ae14f80b9169e340c9c1801d003e006c02580451c56504c6139545080a4cbc359927a9c5718fc14f8d03270617a46a580b9169e2d4c00f801d0036011465e920f0a9246d49978ec5080a1acc7314d05853e17a46a5801f003a006c39a87b7282602e45a786230a0e4a2ca1b429f96a6007c00e801b008a0a7c65ec7b91a090a7ea72829f01aa2d3c65e8e2b299e1b1c731d4cf2826007400f801b00961c4c4878d4a9c5732f4a09801d003e006c14f80d5169e188c90780451cf600e499783e30cd2556a65ec29f29ca03545a7801d003e006c68193830096011461395450df64cbc74494cf0cca5ad214fcd032706539400f801b003a28d4230920f0756012c43c926b046232f44d98c552116092414f8d4a9a07007c00e801b1a060f5c7154d03803a007c00d90651a060f6c731932f01d6322c1df804b008a41aca6790730202425c61386650df6195284bcb4f0c46483c8e79412a0e7007400f801b00962d4c3d5877aa0d7007400f801b20ca398c9978c8b009641ac14fc7ab053d41aea728d4b02022d3c363862101d6007400f801b00960114752851f2826309c4918404984f19ac61350659916398c99783bf003e007400d80b90bd2238ca5a8b4f146a3c3409a4e63803e007400d83dd1c55340e00f801d1cc5309e3db9256884b007c00d84249843220c3c98dcd19151e4e43f8781074e007c00e801b008a2d4c8328d4b184e1e4c6108d03147141961d3801f003a006c0228b53212228e4a918797004d3d2636387ff1e9222f2830c07f058251e2383c707180d417e28f94631511357632f8d5c939706ac356427f950e2a1415141119da2272c5fe4047822a044413f8046a00f2f145b890070172236c5ec8be320872b8c92e502f8ca6075412c501f8cca403629a87b10caa29ec12c81d50cb131861de83310462115c6df83531d8e2a841c58241149e26dc4c3842708523b6c1be873718c1401e5f28bc50e022dc482f80d517b2188c35b89229fbf4e5445e4fbfa54e2ff2100c7290e6206941004fa391fe19ac855468581722e8c5e48bf910262ab21b5cb4d01722d92062ca8f19ca188c451889f0c6a0b7c0ca85a9126e03141b592b51421031606292ce8b9f003c0618685124e173c2c24fa18d7a1acc5d780b917453e5644f8c3718d13e369158e8094eb2dac5ce91bd01d629d4979826517453e2620a89289efb2a344c690509edf307435b8bfc9ecf517c3e84f4da92239ea79dc98d20f93cbe27792ba8e0f2dfc5e98bad183a2ff40f486b70e0e41f26becd7d1ba53c7e3108be89e3b1af40328cd91f5134ae6c78d2a9e23467405c8a449dff20444334efb8822102c0e78af69de311242058eec9ccb14fca6280a91cc93bb68cd93352bf92c8e5918be69da3141c5f14eb58c2a413a750cba308ae2f22732c81b29b539465b98be919122f1a726d335211537de18a8df69c631b849044daf968e04ea6d6cc1d2f8222f26c9c25d1c61357e52b9633266528169248a050819046e6df845702362a82699cba50d6e2e8a62ecfbf2bfa22fa51dca3b2076306a477c7df11dd28ee2a4979b1ef628ec62e823117321ee431a919d0c462ffc14d86692fa2)) (q (ReplayFast.packedGroup 6 0x483e73f8bdea413104420581cf093547e63ff92c8a3d32f1c5ce927b16dd4746311892294cb29346728a64a38b2fa493c8b76a37f2f245fa892316e946e6246848b003d36066c088d3294a1bcc00f51b59052007a734c5fd1cd146c61a9833aa33b1adc77e519b86a646fa725c8fb0202230445e923908921ff41cf8e47021e044c00f809f0b2a2c1c04081211c9536b66d68c0e940b3fe450251999ef629a28c6d3d3113d45fe1648410a2d3431444f515f974a3fdc5dc51518906120400f44b98972534264bd4c7014a325a071c23501c6585289fc53b2237195436e902f8cb240bc32a5117a9ba1f4400b858d003d442e53d8258969f208c5a79362958702a44128ac2a12f16cca2f9096a213188c87ccbf91f7e2f62879c1d5276d43c623b840aa1b72094413801ea1b3519418c90d588ee007a861cf7b0221028e051887ea16b197432b85350cf542c63cb8bf89f17075c7c54c8b91f207dca1d84d2814318a4645409f813e02823cecaa11aa1028e374879c8143028c050801ea12f1f243ba5073af36550a838c8110fde21a42d687d0a0d71fbc30a8864a0cb527c23b84d49faf07fc33690489f6709843d78cc49f332e645c0854307864e727c1c3e30cd2226a7c0c669022e196488b86569eb71eac3ed95451022374c3e8886509e65312643cf1117e611746439558903b207440d801e9e8741c432e4f158d8e2ff2691c8f919ee134a275cd230b2e1b9c347819f104a40dc55b8a1718a25eca10dc9d3146e2a4c1fd83f90d02229410d84eb0b460b4c86a4f018e6a50cc5bc4ef997762f345d38e5316f13aee5b98b8b00722f5a759cc191252306a74dc79b1719398e3cd8b969bb72fe45f68b7b1806305435981e91df136ee30b8f989a970b841a74765804a020c3b24d43976a0d6c5d04d37847e1d6a68dc6b7202e342618581929a07188c9dd4c9fa57e33645634c8b8d8e36ec95f4c7197aa02e45e44c21922246a426e863896a7123c24890f1003d2d3e73087d89687015c88a81171d66072c1034abf8de61bc400f4a7f807e010404d8b00861722f418588c094731eac3d98282946b0f7c6a14a339a6e007a509c6230d8e3d6a4efc8ff113526f65d48783174d22be5ef8b7b1ff62e4a44acb31166a2d747fd8b448ff31dc45178b9c8f9b124400f47c397922bec5c647938e6a261a3b4d59711a217ac469473d8152126a38dc50716e11aae9808c168b1717f487e44bb9ce62f9a22ac4051d910a3602b828c884b26344f59300880b35b473f439597662f5c5b8871b173d0b0e4738f63266e0a9e9c5801a853f1adc67f42399b3220242e9876883c721cc1ab8359122a3c3c4a3880b0ec50516176835081cf26ac0f182fc81c70b84153407b8036482c3c9801b1106482a025c5910fe61a7c2588f00808b45dc01dcee90e11009e3118cec803f006c610920a803701eca72804b1916007400d801f053e009c73d8b53008a483c01d8a7f2566038c5a183a481c729fc1de802706622a9c49583a508924d5a01dc04b1916011490783bd003a006c00f829f004e0cc421294cf00f653940738a130076115c1a992b3028a12ec3c08239169e18a436392bf26aa139c5508aa3154e04146dc8f451256038c32142398036007400f829f01ce1014022807b29ca08e41418a34808b1f349c180e7080a007400d801f008a39ec0a2932f07ca19bcaad414586a601eca72804b19161094a67801f003a006c0a2931a80f7012c64580e7080a007c00e801b00f619bc997928b072901ee025801f003a006c03d8a39003e007400d80451cf61154161932e88ab007c00e801b2516322c1cac425299e21e40d1926a80f71094a6780b9169e18a40258c8b003a006c00f86ab1a9601ec7c18a3504530d54a54407b803a006c00f829f004e1aac6a5878f084a533c0258c8b066202e45a7862901ce10144728a1313be0ec4124807b020604141ca931d0892114c46888d30ffa1ac42178f270e7a08a42c5442f9f021da21cac249003a006c00f829f004e1e3c4e2899906bb08c4143407b8d56352c124804b19160ec400e801b003e0a7c013878f084a533c19880b9169e18a4073840511ca284c4ef807b13da192432386b10d920d744e289c31e8a279446988cf08921ff4259884503b6492a1aec393072a0d7c1ae939680f709241d8899b138e0a1c1c98395041e21cc1af845308a9012e0738405085e01ec35584251a96012c3c0801d0036007c14f8027008a39ec3e18fa3241e342411893831d8a0eac124932f18e2353c09a47c3803e007400d8d4b00961094a6780b9169e18a414f80451cf62d4ca0987c30a3e376c55f932f27063ecc286ca290a0e346a025c8ff084a007400f801b00960114573889b07c2495485a407b803a006c00f829f00f612ee43c84bb2cfd01ee217889100f5139e56386c721ed01ee212829f003e007400d804510f201ec28687b10f6642d2217c88f01ce1014335866f1cf62d4c2738d03085d139e00f801d0036539425d8425299e007400f801b01ce1014310866b28260a7c0138d4b02022d3c3638f42885f109400f801d003601145a986ab247a0f8408640e781ce10bc3558d4a885f1094a6780e701722d3c359842f28261c0414f801d003e006c02580451cf6139c2b58671137a4cbc645927b1a1229fa273c425299e039c05c8b4f0d66) (q (ReplayFast.packedGroup 6 0xefc5c3533380722e5a997c6f128814cae7198b7ea63738cc5b7530397a62dfc5d68c072a0a2f0278dcb6f1e362f22055c0ab250720a4415801ea4eb0d4c01348c796ea2fdc5ec8ba3118e2e326b6cd6d1cd149967198b7899a3096c6685225976e49745b652138632433c319868c8ed33a644118f3303ae1bdc3b48ea70bce39aa8ddc3551351445e28f92651c51437e5c686c71731419e5b485072449367e6cf8bdc965f0e7c1ce8b2f004209b27d3c6a319ed3cde7d3801e9ccf112c37c4d9f972200e45bc4ca38c462dd2232c08300fe1aa42324c9f974218a45d14c5f898e07cc95995808a9f271452e89991382293439a824928c208c4a97854f24212af65e18bd5173208a460849dd976a2f1c5c5822917d526d65d98b89178a08a45ee497d97062dac01c8b9e92bb1e4c5d1482186923f723c9cbd9171a3d4c5ba479199461e4409187cc81b7036c04f4791a5064ae493a46fd91a2075c46746f5803e1bdc4108ca88bdb2dbc5c380391789164e5dd8e1d176514ae1aa8bc28a272fac3638bf689973e4c4db879318bd11ae18f831110cd111633287b10a6a3e5c21ac5eb205d02ee47380ba881f07fc48084d88747029426540cd888a0f1c5b483af0782425484983a7242603345c683a3170a087423f91bb08fe2e3c31f840f172e4c0c792440f8c521acc8c98f1715262a346dc89eb231e26d434143a3819a2e342228b8f078e2da484a9093074e11cc8838b8b0d6618a41d192f9172e101c5148512880f2a3c4f888a30d0610540ad840e8747424c84a8473074e0f1c5b492130b260e8cb3c9055073a007c40e82672d2a14e4796877487470e9c84983c716d242542398593058e0b2484a909308e603349098445078e2da41d3969517222e348838b8b04da0e8c59980f502262e6437a8791003e2e24306852b09ce1ff42ca85ec819b11141e38b69212a424c1d380b9043a2e142398593088a02e48499095043a2e142399213086a0334a77817720462af2066c435088a2e3c05c8b992126425410e8b8508e60e9c1e38b69220e2e2c35e9213082a527c21d8b97019a101c4508a8d152e2634523887f1cce1c343c087fd0bde11ac2d9868f083a4e9437b8d9f0bce41a2235c86909922192203c5910fb602e43478695083a1bf42f584070fa903361e383af088a2e3c05c8b992126425410e8b8508e60e9c5b49107171610ec5cb949f086a0f0459a8afd019a2a7c547841511421f6c2c89680819b1af4733806506164dcc23589dd12ba25f404b81eb0baa3eec6dc80cc886b425422280b9043a2e148499213086a21f443d443591ee10d255ecfe12a825a523fbd2bb11a1164e087839e8a27437c8c74445a12a0e9c84983c7075e111448088ed17320a0c5c2851316d207fc3718437293e10e482a94b7073a043c3fb81832b8258f41ce8593003d1fde2098223062e09b4b4a801f29ba14e42c68607222e17b42de90668dc7133c37182e108151b8ea5c839c888b2da40ff84450a26135c26982eb29720e74289c47f08e62e641418b84888b2da40ff86e31e6e2e5c9898abd003e183c3fb80f5022e2e2c222808300fe0d2435684d909ae02e420a92e108922e64289854c888b3cdc5cb95c1171a327c26984150356228c2228a931b722b1c8ae8b990d62207c99c4c9f889211fc64f8b989e6f4cbc35247f796d207fc9898abd003e183c3718b970fee134c26c844908fe11cc1a48b99170a570478b8b8d151a263495f88c117161ac4adb47f7972e2da40ff9313157a007c30786e3082a4b843fb844908fe12dc5cc85132ad91fde0d58b6903fe1fdc26b4abd96d21b8c0ff847d02264c6c26984d703561fde1758f368dc707fc98987f70dc6007c23e811309a6135c1758abd0cda01740a781a71e6f52dc2224abd83fe4dd4a5f46e3972e07fc55e8b350c1e4bc4399872f1712198c35886d70dc62e2cb038b8d17323cdc51b8a9315421a0c34088a3113e4afc18585a3037617c279bcf7b1b7218d479b90128fef07fc989931b003e183c39785e30bd64cac69187f70fa14cbe220943ca6571fb445b84b72d114c6e0ff847d1a461a8c30a941d0e5d4c4e1a19524a6130dcc31c52d39bba4e249695303955a207c349839ea5fb32d45d952f183fe4bae3368732a09b1c248268704a5d3019c5d552e391f222da969c6e3003d3e4699b92471f22007a965d39b0d054b1e0eb86f6a5731b8c95c4c2f8f4e30ba95dc5eb0ded0d3e26984d906260d3a95cc6e5003d05d60ba89a8a1d3009487452b3902a205c00f494992921072954cf6506fa472c1c08359085249fa627c3bd04621e2439a8a4d1a0e37043a98f6506fa16a42808875189d4a460e481c7074920063c188012e2220f2946c73525171ce4129473d814e1cf293ccc11175e2e644dfc3ab137d13fe48884ff18c526fe1a98dc1137e323237cc35b0df149ce3e985e50fad411e4129046a4e31f4c3ec85b30b3549ae9ef8dbea4d3233c4688f9b24cf075c00f526188564fd292bc48526754936198879b050d492e05380a90931081e33880570f7a556c7f68023040e029c2a3856aa1431cd4280850900623afc31183f10ffe2a244c39701117a085454f89f1124e1a0406785cd214132ce3c18cb2a47b3dec73f50f98d6e43e291acbdf17c6070c5ee4fbf9f7e2fe2915ca4f1ef6261c910d66d1969) (ReplayFast.packedGroup 6 0xc2c6a48e210e1206fc774410f81aa3dec08788ff11e2217c60a40d5821e1c9c4798c151556006447f954718060f8c60b8bed1cfa39cc27b80dd0a0e2f7c33887b104b228a4547919101aa583212cc5511f5203d428a81530eea15dc0f985df04b11c9e5e7810f0032305c5558bed0eb204a45ac8b211a5613dc2838bdf0ce221e460a89071c222fe406a965507ca230c146805717521c9ca8b8ce29c2310ac31086c726b6228c22b845b08b22a4c5468db91a920b8a695caab1cfa2fb2087caab1a560f748ea955717be141c31a8879182a3dec087885fa5f62f3a087cd2b07ba2b845ac8aab17da006460b838323aa2f7c2838879182a11bc60188c3172608c4337889b0f0228846498cb510e6289448d8a1b1b6a017482a81ff25fe055c06e80f5021e53741bf8e11158e03c420a90531636217c5fc446f8d7a39f450d8ce51ef626345208a9311820c2c88788a308de17c2695cba91a562f3c73d83a707ca2e4c1a9902c9cf7489c5558ba91a5647545ef8507179e006460b8bed1cf619bc6018dc318ea39f273dcba91a562f3c44d87b306a60ea45c982311f5934ae00c8c1715562fb4094849f07c6555c43c91d517be141c6958ae70f662e4c02e83ab1bd74bfc06e91ce9a5730545908c031cfa00ee35e8a1b19ca3dec4c68d4914823eec7dc830b0075006600c92269a370d4c11889851bd51dbe1a98231230d0066a198018885b19bc1f18ae703fe1ec43d993852712017496993b680331dbc2168bcf003211fc74c401998062aac5f6842d179e1dbc1f180b917f21acc44e8ba9232228a452084f10e1214540ed801917261ecc8f0401986a60eac11880191b2a2ef420a847909a510b668d8ba9085a0e9c1f2859f172510b668d876f017247545fc889d241e34ac2164d1b81722fe473d86711a3539ee3b783dd01722fe444d87b11a351dbe05c8aab11ce236c4728bcf182a44648a783dd1666122473d876f04c20e7c3c088d917261a4c2f18e2127e255428a7c3ed0859167e21583531e1110b65d48aab17f230546018bed0d6618a45ac8ae1232228a4520918f09e21afc1f787090e0a03d4081851503b617bc2168e7d09ee453c7f6947a885b286c7bd89eb15261a0434188a30b3e059c21691eca3232fe460a8b5916422b8467280c514d139ee599848904d20e7c08994c31cf653f43ba511981722fe446d8c1511ce2f3c4728c03177a388454989b71ef60d545558bed0c522bec5c98e7f1cfa4b943a1922c955721e480f8aab2856305480f8aab01722fe44738bcf1a3738845498f7b241d2aae6848ba9223246445c983ab10f2305cb2a8aab0892346a6cacd9506f1346e60a8c1717522e4c1d5805d07c60d4c5ef80d517f2346c60188ff03fe4bfc26980dd082a0fca68dc6230a0e346c39c9436a3231ecc0ef8ae718052aae3348879182a34245d4835317be305c68794ab0866414c547912919ca2d645908ae101aa141c5fc8623113e18ec50887e7155544666848ba9182e19a45e7887920ee3052816c231244e3eb697d842b205934de3d8853519ba1dec3fe8d369a130f74334911518623eb458f8d089f5b19a4618853d222a075c71b439ba9c211f43bd910b07365332684d4f90ca6125a13ec1d70679077e60b827d16f634243d987bd02022f7c5fc887903be305213ecc170e020f947518bf90d6e188c7d687bd22323f9402b827d088a2ea460583530e6a284481389a9153e2ef44f792392602522c7614fad9d462fe43118c170cd21c049078a1b19ea3eb46058735130a46ec1a98bbd175252246189115090e46427d6c98d0c461adc5ac8b210eb2230c5d490171c313a8e0808edd09d6213c00f4d09982e2dec0758879182a3a8c5ef805b03be2fe408080d5177a414cb06835515260fcc4db83ad0ca22ea41138fac83bf2c8457086b724ba286c6728f7b131a290454987091146077c2188d089d4721e460a8b7b182e111460581010e6a2fe492e862314363dec888898d13d62a4cbc88ea326014e563809398a5cb02e45fc8bdf113e2a4c7bd9397136e258c3de8b2115c21c0413993951136239c5e792e508562dec02b8a85044e2cdc5d4939991862d0c540ca8117d92a1615682a9150a0c441a8814501061f5ca2f897aa72b02e45fc889f15263dec1f29394a72f19c49cad25d16f532e63de8c1719722e6272fce5f0ead423e874810c847740a411d80831fb9387e70f8b6b077e2e727d0cba51f422e8276ec669022a3b72222c44519b9378608087b315ce0f9405c80d511fa0d2cbc3908f0d1e1a447498de12b5e007c0e78a348ceb00a43928674a71b14ec3ba51f3891a007a137c31d04dd346e87c91f3182a2b845908ba91726483c1a983ab143628946728f7b0462263448d8a4115260de48948d1aa3e73b245218a41147e3dec54789f1131a333c31a924f239a04448f993230d0222f427c880515e14e2e60b8c1d1eea2f927cac7a70a0e3e529c1c6df119d4dfe1a98211877a08421c5c35308ae0e2a9bec3bd189210ac65d8a929f2b1f747ca537ba7a638829bbcf7b25e54dd65c08bd52a02363c719537386a633b29b8cbff170249d45d7536b80722e3a90bc461242d4d76719871b0c694d5e1a482e5164d4cce5bf933317c54d2605381f70dc251f29a3ca4917a54d0e0e4947ca67752645c04d21a66a34845b753358786))))) (q (q (q (ReplayFast.packedGroup 6 0x1eacaa2883117762ecc96c87352545048e5cd8123214a2efc0c08aa1153e3dec5478205176209645da8e351cfa2db42838bb32a8a0e6a12cc5f10df62db491280eb02023cc480f8bb28303048c8528bbf1736060405c85f1176a0964895c8e72f062c3e23f88d128424aea12ccbb9176e1acc3118ac5167a2c145d88e21252a4cc49bd8a93151a2a5c5b680e5149e3dec6dc91c313d6291c73e8e7f1f521a0438284f718ae2ecc28a8ecf0bde353c12c87b70ce215da2f8c0b90be211fc8c28bb10de238845498f7b23c648922f8d12b0be20e7c449888d0cae1bcca4245f18172045c08f922528ce3dec1668a930737368c5de4181824642945df8bb917362b1459e8bc322e62ed437d8b6d01d640d45d883d707360e7c1ce8181176e489435b918d19ca3dec460830b0fce290454988a325ca17c20c0c11f020209a41339467023a1b9c58781808737112446086b10d6e2edc080839b29c2223c32a46fb87ba34243348117220e040432c91150bce075c37d517397862b1459e8b050c421af4032844922e62db41ee839f01ea15445148db919ca2a3c77191cd1cfa44a47dd927ea2e71af481a8e351762286c1eb8db522e54c3615b8952a5cb1b0c9f050a5973642946c18b6d07b221fc69287810e3a2eea062cce5018a4bca940c2230fa5377607a918e82472e6c5e08879177e4a0497290a480f7048c55683d308fe377440f839f03aa01ea972cbbd178221e45df92e507822ec4a758d2517754b965e08879255f220c5df4b4387b2199c5a15281978221e476c8bbea4c30d64072837c9ab3015c1ec8c418f6a31046ac524590e221d4063523b91be28cc92392b911a548365e08879241a2efa913c99104a513fe6b887510e9e08ac27f521d8cbe446a8f6c8db11a1445e39a9116a3b336bc31b46ef980e17f460a43b187621bba8c8d701255d461e3c1921c81a3342406845e1917217827f8c8b91fe1371e24f8dc698cf0d4c633517d838650c2819cd392065384631f8e1087170ea41c548018e6a2002025c0b90095153e3d0854e814721f405143f7877a0fda726c3831c993cbe0128f2ea29f5c9c8ec50e186a6438242fc82310bd435e1ad917c9aab0efc930429b81720a6a0c3c7831aa905fe41187d082e702e486b409f82e6027a0b6c16d013d05e60bc809e823b047404f40ef81de027a078c17f013d02fe05f809e8047008c07841838046060a010c021030d44660108182824f0084093511389222d5a85fc8a316fd427e29886670cb5414e60e97c116ce22fa53aca75174140b65f38b7301d646327d6cbfd180e1acc5f84ddb806a376a6d6cf6f1b593dce1418bb69d6f00d45bd4aab96e22ddc555909e9d3b29145fe8bad2bb22dfc5f889c701fe1b1c74e4e9783fa3ada5b3cb671839187660a803516f62ea430e8bce80372afc929801a9d17239c7b188cf11a620a4241801a9cf7037407a81549c97301c5e981e916fd376e6ed8bce9c23467cb1786471c5203fc5b84a33a48e12445194dc797da2e845f88beb176a2e2c9228bc69a93301c7b991129a572394632848d091628ca632c8e511a6234462dc82b25712d3e3638ba108ae2f1a58fcb1f0ffe22fc54f8aa3151e3d145a7878f113e3a2a5a7c89f172d2c7e6078ba7179a144ca0f4aab96ee1adc5ba4a81917a2a8454f8f7b151e227cba549af988208da4a4d5dd2bb1221e58f8887013d23ceae08948858b195c32e865f0a81007600e82c50d1922beba3801e846f08dc00f42e18cbe371a06cc47325f2019c21d93f909a2134c8158d4b05c202146c4888701b2027c98687f32e0e550217ec63f0e021acc17e954690bf2adc5a740d585be42fa01ac879003200d45fc8c150c4603545ef8c0b0f0e1cd428397bf24563e14549836911451c9e1a997be81a3045c1ee805d01a11b8e08b83e318b51aae08b8c5a866f03d404d42fd81722fe206ac01901aa096400c8c0b02520bf43558ba884731e2412489951382296454f82872652091c11c83368d570d4c2a48b5915c221e460a87350c4628444c393bb132a2a7c51b8a930fce1fa4451901b2c1a105449d893300a6177c5c988af1f46239c3558c028bbf09241d5878924750bf612c82fd0ae30f8c473847f073a234c46890550bd6432a17ec01905fa19c412c83e310f2305433e8c170ae2177cab18d8901ea300c5f68551232228a22efc0190ce2096417e857117da305c5c983e310f230546058b5916422b8447f81ff0bbe5e4423986e3073a135c21b94b88bbf1b1c31482310f121cd41aa90d3237621dc4c28a5913de246c525824723d61a0c8f38e972dfa058c632457187c621e408b8d8918b6559a17ec25900323fec7d188e71806077c54042598ce200646058bcf244e227412c83e51ff60bf45d4803508561cd45fc93950c46228c6018a93151a23944c3898d182e0d54bc88e4b0d621b1c88a8bec85fb00646058735244e177c5fc825904e62f3c5908ae108560d4c1d48e210ae236545498a9901ba08cc11589871256380489281db135e0bf22efc0190069167e1d8859e84b32e4c9138bcf0032302c5ac8b2115c21e2421583bd04625c6c01a8bf90c46228c5498d95136e470c9c98359021f4a041c040d5806a2fe200ccaab0032043caa38c0301aa33945208a1b1ef6305c5f681291642555c9138db50aa22a4c4c68fbb00ca) (ReplayFast.packedGroup 6 0xa9a852c3531a4e28ba79dcf3b151940164748f9b20034ae446747798f5e09843bc4fd1885624a27a5c6292da2190a6f4c1a90d5d35ee37586e7003d17a63d588e31af620646ce8d1910ca12442ee85e89b330f5c6c44cdd87b233726c9c6590caa045488540478a7614f40234d63903a21a266ec1171a2d289e3688a26991f11ec23e801e8307060c0e691188307594c0e6818298ff24dc47782330ead20366cc880910192ece8db839c958b198c562412383022efc091903b17653116115875286ef20241bb48eb91d6204c46888cf0fa2178c8a84bbd90222eee66287f11cc12ee63d7834b274e21a4480909c8247048c3c0818110fe2efa5dac6cd08b623025c2c8ed1b264b4a5b6c735149a2a3c5088b059a9e0da44504a3583fe240451a412382462eec0c08d25177d2b161ea86aa8ceb454455f88d284171fa449d41238416048c21accdd0a6a10d4622412384160e6c0918181177e199c6b18b6c873714d490e420b84160e6c0c092ae873706041d78bbe84172ed433a8b9b04160e6c5c2484d8c2e24046fb881d18550e6e0c090cc841709849f983d3236d0816a158e9908fe1da20c0c20b173606045de820507362ee44618b85109a1ec4335887917824df45d889df87ae277a426c20504162e6c4618b8503022ef45d988791f2a2f021cdc20b0e02048a13bc5e3258d082e1058277040a1ec45d985070f0206045de88712382490213bc20504161ec45d987b3170a06045de8f752419082e4268b6d07362ed4add83832aaa08143ac8b3d160a3e4c07583ad1c6a286c5128c551b6a25a448d809b1f96468409b81b72336082c4a3827720f50e6e102901f109a2db40c08bb301d63cc47bd8a9310f20e6c5e0484da4820d4c0c08bbd167a2c1444e934d158a2ec4b2f83a918924df46648d9515262a3c5c2820d1ef6213473e8bb4909b2ec41d4835307060814334901f109a2ee4a198bc31dda343a562c181269a2ef41028ae7158a407c9538bb2958b06045de8bb9113e2a5c5238a931b723dec1f1849f06a604a41028ac5160a2ed4aaa8f7727821afc92791cd17664ad48ea897511ce07ac9778bc28303060410287ab191e2db46f48bb110f22f0459e8b0508560d4c1d4859f1c42338c6ca8b85152608347bd8e7d18fe11145da4de9840a2e6c6848de8991f06047a58bb08303060410287ab11fa00a444d8b8525b20f8c1eb8b6d1736466c7a989bb176633d480f8e35176906067e8866b0ce219945dc8b6d176a55547a58bb111fa38cc50d8c55030249ec1a983ad191e1ac435e844911a62f0a7e8cbb31fa219bc3348bb52aaa2ee40948879178208143d58b050a0e39f47bd8a932002127c47e818106a600eca1b8bc321763464a048d9ca00321e4b318bc09fa32db45d98f4b17623edc54982050f5603ac47e88791782227c3ed8f311442324c40893a7170a0f0c03c4fb781d63dec7984f4b90f22f0424f97d49d2b1eac6624d75847e3312682c6291a092d1e07c80e1085b18e45a3813681af19bc47f8d7503fe0f8c21681570e66035c0ea85dd0dfd351e3678d469c3b14d48004de983022ed2068c66901a12ede07a864c946728cc63245938d663a547a54205840a164c09143038d6e188c3c191f915423dec8508634840b164c5cd8303040a04045db8bbb1f6e38743118879178237a439297909f6f0c0c0808bb716da21e45e096631526396e07593769c3b0f5c43c80332b0d164e0808bb706062db41c18bbb0c461cd47c9833a860704041028bb70c462eec72d859317622eec39a88790605164e2c9866917360f745cd86ab0245164e1028bbb0202396c5d88bb70c461cd45da887903020c0e6738bc0840b04045db862317761cd459e8b050b2604d41818b6d040a23948fe8ffb176a2e140c0846d06a62ef44c3954515265982102c12306a6261c5498da3040a2ef4aa28bb086070c0c5da91fd2362048a181c181060638d2506c6b3141a368a2c9c101176e387409a8623269a164a70ec101176e238c5d985070c462eec70e86350fb6286c6da89eb1b8a204c35888d10d025b242c1956f1f6d396e5db86230e6a2f0c7e88bb30f0e141c72d8bb50cd221e45e0979100524b647c24fd1aa8a562a72dc6c70e2521365d98bc1188e2a4c81d8bbf13fe10ac38087b318fe2ef42fe8799200a1ff43ba8515109931fe5d98a9320762efc4e18e5b18fe2eda72dc7b301722f0c7d98cc517363e4c11f83a925a131fe91e8a928f2308ac9228ee28baf07fc1ea84d689271e4440987ed18fe516437e849285ff175c17f89428b9f1e6428387e1065e01d45378e5a845f1e643f0822f22d9024e31186830d02173c0b380930b093ede37886f328cd19d60c092a08be3116c7db4259900e116445f418182462e6c43c818111ca09642f882cd2572234c6548491103e519a2f8cbb117822ef49be8f77170a2ecc1ed866b1fa1096647283d725a611fcb23831f0739035e47f81010cde35d48ea81ff0dae01740ac87332f3a035a0c0c63f2aaa21e45e08123173606045b68e351ef62a4c710839b17620f5c01986751bd1060643c8bc10c7e55540918b9b07ba19bc0c08bb12cbe38845498a4f136e096447d883111362e1496c87810f6e0ef491492fc84b321e45e08bbd2f224df45dd88c31709060647f8181177a5e447bb8bbb23aa2eca0c0cae70f02)) (q (ReplayFast.packedGroup 6 0x1f6c0a5860b0c2219ac44d83a70286038443c83e70ff60b9c1798211267603ac10d81812b3a0d546af421b8816121c242801e842321e40a5860b028603840cc840b090e0cf20ccd1b70fc5052e335814b033216fc1088059276108460a581990b7e19ac44d814301c20f7443c97b300fe15dc35641998cd6226c39988a70b0216f4265414b8cd6226c0cc814b0e62229c9d8414b833219ac44d814301c2132c02c814b0e6652cc1088879043615de132851183020a0c3e1421b94f6272c11e421190f2050c070866b11360e9cad4821b0dae1b7436983530fc60844524421b843604044e586ad0942067c45744cb8cd64ec20ccc66b1136050c07081990b0215dc02c94b3029600d439987310d461a6435885e7024208f410d95a907da55247f8842b268d08f607081430cd610d43f186ff050612840c04199810219ac44d85bb0b5e54a43949223029607d48428147ac46007a0a1c7b711f6185c0a38143010616f48274143828e144433587b711f6226c0a1896502964ebc6134143828e19ac3db88fb113614441ee861710f203846fc8f2f09de040461389cb0286052c32c8731099602a436c94da828f1edc47d8617028e37dc40894da828f1edc47d86170cd6226c288926302961ccc88c93790e62179c0a1814707ba21e4070810128be272c356807f033e08f4265852d0dc2036c00f8fb11e460664b2244cb8d62291437f80a50942536c55e87fd0995446604185bf209d132e77684cb2d5d144630b88fb0f6e19ac02c8c270b0213bc88c85108423115c108924126b62fda108c2111715490622b924126b62e32920c45726d2323291ec353130948967d48ecf0d01487651d8be4a3fb1bec83c8baea3f31364269834f0626020c03f86ad0e5a1ccc99681d70c161bfa5a9cb53284547b67f5940f18562234248941d11b145ce7d4966914513a3e747827d23d9428e5eb8f7517e1427e4738feb91a250244674f018bce3a3a3e0cbf30f822eba77cc7750a7a195c46c81d306793b06075930a9d031ac43854e3f943636d45634cd98be2336407e4d5788b607746ab4e11af82303a705cbcd0b3e2e9a6f3c117220e4c7c16496cb213e538c6bc4dbb913a2a4c7bd91090c6d35ee1328d2b843a0602666c7b3109e36a46bd801f10223faa665c8110fa531c628087529853205c3e943cb893e21fc6928c2907961e5c6088baf1f66305a632c7b51c15316e35986bd18e11da68fc8ec107e11bb605c8bc90e6a2f34439887107da18fc5e786ed17a203845e587690d66236c5e9842111464b3c6f38a93145217d47bd90330c852d563da8d8685eb0bd45d5448b919e23442458abe946711247f44a1fa57245ca4eec265030123965fc925d1d6d20d60e18803a6fa2e423f1cc1d17aa305c9be8b988f87305c60e8bd5175e287c5cc448186a6115c8518c4684370604141967282eb200c96d40e182ea316c10d817501c2239446983211b8a46d40539342843705d462d821a872b1054210840b0301086e7458d2b030222e48fe8f1102ea23945199433102604d4b2f821b1ff6387c9a08355117247f478889b7130e0dec0758f008437597c41a84cb0fba3a020d1c3212b9d05d64728423030202e445c94330fc605d443c91fd026a23444678f110842112435892b909020e543e18735163a2b745aa8bf717d62f3410d81a31ff6132a3e1c4810172060421088b91e22261c8dd8985146e2a4c4f689b313ba1f0c34088a50b061f6cab749dd884223943de8ffb279231243fc8dbb1d6d0e5605c8181084222e478880e111ca319439a898714222a4c4e0839519962f1c5d089dd1892429475b858716e50e56b108bc5072a312441880349997060439a91bb13da5a62632cb1d15ba2d545fb8bdd17d6141ca1b8e7d1ef6086a41acbcf172608a460547e391ca108c0ba8f9288472344467848b25710ad646796472571026612480991d9506461d484230df228444c38985049e09344f189d3152626cc71f83f9188e0dec0c882b50fc6510a070d4331a56060445c86611e2219ac33780e117ae2dcc5f580eb0ab31cd42838ccd237505d64728a3281c3239451980e0825b105c64040e18cc234ac0c088b91e2219ac33780b901c204b439a817519ca1564283951c8ab35cec5cf417591723c440ba412d91723c4405c8bdd0a0e04b40baca291b8a1ac470840e18cc234ac45c8f110cd619bc05c80e117ba141c09689c114523be470886b11d1504b6672951c81c31984337866b11723c446958181243a4dbc39a9225025a0d6c5088d2b030202e447286610cde19ac45c8f11243a4dbc912812d06b63844358873518ca11244e089fd14b215646658835159a2f645b886c901fe26a40ba839719ea148461e80e125e520d673a8a3c825b1cd45cf8b6b0a0e147c324923d13fa29642a98557147a04b441a930aa47b1cd47c98a10a44b1cd43358a29145a29345008a5d244a2e7c283851f147a154c41a874ea44b28a4695818111721984788973aa43b302c5d4921d0e6a0d6c795521dac722fb2906cbf71e1a2de28f9cb8d1e1a2da20d1cc0f03462de28f1c0eb16e946de1418180a3431ecc6c34a9b9d062a6c9645185903e45ce8f988d2a02b116c80a50bd8dc242f2184c76706121d8200dc8e31ed64cbc00d5119810218542dd9222a19b24041a590bb8c2e50fa153d53b265e) (ReplayFast.packedGroup 6 0x9942958b8101d60eb409d4a0b9f6604024bfc8c30201251696b8d6a927b03cc01196e9073d229e0be8c94909b17d435a87048fc7305c76c8c1a87972f541e58c1a8f871ae44bf47958e720d844c2432799ca0c9c03a4269822e0e941348795003d1f06b3c965d073d1e5633190bc8423009410842ef85de069c042476d902e1f4c15d95388db319c407445f79efa5d6a0cccbc703324f220a5c8bd029622fa2e9cbd316fe2d9c5d68bf1117e03fc55084e713862ff472989dc8b8b091c40584591f5d144e3f285130d8e070c5fe4581913e45a454689eb0d061f7444f8a8d131a2a4c7bd88bd11820c2c40281bb187228242c085bf8b4214042c24581994e18ec0618d708a8746b42a186b71ede15de0e18bf68acb291468a8aa08a872fe435b8c028a233adc5fc8ba91d122fb20dbcbf116fe36dc696414b969e3a82074ce7d09ee1c142e28fa881272e64049814b01d20bec0808c110f1208c45b28aed165a043c5ea832b182e06dcaa283a707ae4dc2195c32b1b4506de5968aed16ca30443c48c090202043c5ea857d17fe1cd4118954523062e0433283c319da03ac92e8f8517e642341ac8ea5143628845128f7b0a1214047dd8523196e36d4649899912d206dc548410f84620ef42158e212f8a365454987e906b20d5c4db810f2725024e5cc823101d215240a58aed0eb2024c5ea83bd10f23074215859f1b2a3884ae28baf10ea0d641ab8a93151a09949ba8db913d62ffc6848bf3211a4892049c0e9203e03a45cc823102962bb45968bf30a22551443c8c17183a3c443cd87dd113e2a4c5468a4f1ef627ac76d8751249e4734739821d2b8a470c39b8265122a2ffc846896f1416024a288cbf3173208c40a58c0917020f0c7888ced1c6614ac1a98a1b04ca2ebc6da8bff07ae12a66ee8d88865732ac54940e9865603a43b6432b81d2052c5cc8307079223f419543c99e2221e49c5432b97e62f946048df12f3641cc50d8a211b6a324c1958f5b18d10cae608810119f90c1e5ea8879183a10ac90e934081d32e646f88be501d2304408087350afa4a4a074cb991be221e4bcd8c1d17ca03a45b28aed165a34245d7830717fe15f473f8f7b15264c9c89483ab09510c1e132818108ba3c5a074c87901d22ebc1a9963e827704ec0c040e9af3603a209dc42107e5042e567900e81d330740748b9917ca2e04027810b12c20f5c1e180eb026e18f407a8f7b1b122a4c09ccf170301042e6728cd481d3052c6048be5170218fc5cc8b6515da2cb45ea8879183a042c1c18df12f3603a46728a1c821721e44a240e9879207a40278961132a278c4fe8a4101d204e409d952d0aae453438480c10216174c2fb895712b6318c49e8c7b060e0caa09cc1e9079204e2105c7951ad248420a5c511182e21e460e88fb02962f945cc85650aee1eac6f882310416150c65a8a5512363e646848ae7175e2cec5ea4543a23636a489f88710a86011c4088cc520d635ac32b859b2a224cb2105cb990a22305c47d85650aee08c43d5889b074e052cbcd8df110f230745f28b6515da2cb4788876d239e0f7457380e501da2ebc5ea835308562cec75e89b913761cdc39c8c9319ea245463496d7041515de0a58c110aee2f945cc87950e6a462a2bbc1010afa30442b2814b17325e6c2a182310e6a4844525857507ba1aaa2bad23d175d15960a5866f0cc21db2288c2fb02962f943ee889f08bb28ec54943e7822a38c2173c1f720c9052e0a588f111fe23ec3f1414b82961edc17388790fc50b9e0a587b7182e11743358879183a32e417387dd19260f5c54a8101114a105421091f9030207f46c4818329dd0b9e5d78c1708ba30445cc8c1d2f520f9a0a5c45d182219ac0a58ae713be0b9a22ec4810cd61ec443c845d13be1f8a22ec48110f22ebc22e88ff0fc511763d88b99203e052c57382311702466c4dd8cf508b912063d8866b0286185caa2854500b2213429785811bf257ea173cb8100b22ebc5cc875905ce0fb443c83e7184e1454bd643e7aaf23072173c2fb0eb2227417381432ce50b9e0c08baf17320b9c9e597a90fb6305c6e5932d250906ae57383e303fe135c269953105d602140d581a70e664bfc2ba805c85cf2ebc1d582490a5606043e089c11a0e2c0a11ec8ff043908463e987d70bca166a0ccc6c71791052e108814b0c2217bc335814301c221e411e82e7086a066413287e307ce21e42408c15179e2fe45f6842b0a21120643c84811d36398c841842b26fa2e2c288c6c712511206240851122a62f4a288c7dd2f2512064228a6d131a22f424086c721be2ff49be8bc889032fc45e3842b1e050f9e3fe8f670ee90b9e43c933b01d61f8c9a382e7182a2ba45948b61172e38446078e63066221146278a6e85cf10ac41a8b930462228c6978d54847b050c07088790cd6226c1ee8035047a56a43f18835268d08f60a1866b11360f7407088790422052c30882e704ca08f44e5860b002e007c0fa917b03a209f40ea8f23140a05442b292a4847b03840a1866b11360f74173826510f2052c3058611090208f415e801f03ea45ec35681a9033e10340e981510aca1dec11192a485cf21e4288421182961844335889b074e050c07087db04220f7401a88790ff60b9c1798ef107ce1444240c40b1df6482418e877687cf0404ad486d324f229242408b1e8423))) (q (q (ReplayFast.packedGroup 6 0x20c45738b5916821f7421583a9051102be05780b101d60eb46d797d0850b0a045ae870117860a14334866514862cc47db8b44978715d45b0828116ba070459a87b317862d040148b59086a4a9c5a24bc3895215d45b081c1166a0a045ae80b111862ce45d7c457075210ac9b64575850215d2254c28116ba15f45b2828116ba070459a87b309522e064718ac390323faa254cb5905022d745b280e116a21f742544a7987ea1f4a51dc1f50e65287e47490051f36207c50f49e786960f7c8814867813e02123d2c3d301b210ec6e7478f8d661af41b5428191060a041e08b4085030a041e38b31075e2ce40e08b3506960e9c0458089010e018c02f806120762d1402b8c651a4a3b9a390c0b1016a1adc8d188a285033b645ac41c1850207042bec87916c115562158a78838315545ac808701120184045805f00c60704773878f016602d411887dd1a9e48bc4234555838202bc0588555168204045a686230afa2d14aa28b31078603ac8ec457d810e0224030808b00be018c0e08ee70e6a1e249494555810e0224030808b00be018c0e08ee704e60ef42158a7913ca265c3c490d089533bd4ade4289a4da29e2142d5bd16a107062aa8b61016602d41428b590fba1e6c423855516c20a145ac82310f361f7425480b3015e29c44cb923f1d220a245a083a7075608fc59c81c1191e0e72142c7210afa15545b084a904e6331415e823f044609ac1428867168210ac3d248678aaa2d842548cc5047e0a144ca91ef167a11cca77909116ba09941eb88fd1b121f8e81581828f4b26644f383bd14f11c86254855516c21054662823f050a52ac4ca457d902215545b084a90afa1c846ba82848e43105405980b1132a26648f789e7167a3f1c636844908722d041de84aa8afb12a4408855516c215f411f8285132a47bc59e8411195a1f4c8118177212d0a1611880b3015e0a1414483bd078a0f0c3d08b4116ba2cc4aa28b448afb12a466245558aaa15d643c8b5c8aab0f142aa8d3116b11556254827310f22d743cf852b11ee448c5a0452b90221fb43e987d110ce21943f8830f0bb216b41a6801f19ee021445b819f192a2ef2254c4a91e5a2d72254c781016602bc05a87ab0f6221e41188b59168a2d843ee850718d2294c52a8a4d0566267453785550512210428a8da688bb2adc5614325a50e0cca183cbfd20262fc217dc1f70e424accab6429b8db61b5c00f423b81261f8a0cbc2c708ea102a0a6c3450109024e0cb8093029a3e8c5ea8879183a10ac335823b11462a4c6528b8100ae2a547a28a4f182e1ef419287dd053630443c193a11a9e13dc113828d25be0ab214dc14d032e024c7d18bd510f2307421588a3152632945c087bd109e230c11b8baf03ea338c06e8e00832f024c1928093032e5e6c0a68879183a0a6c60b883104763ecc5c087250cc22ebc1a983ad17aa2fcc21592588537024c0cb87b305f60534049857d1e22198414d42fb97ca30743ee83071702016c0a68093032e230c5d787990f665e6c51d83ad01d62a4c31c8c49143628845ea8c55192623fc3ab82fb044e19841548bf3047e5a7a183c093032e1ecc5f2814d15ce2f5422e8c46832f2f940a68c1102021e1c39a857d032e2fcc330823b182e0c1c43c8c1d0fba38bc7608a4b17021aac2ba430797ca024c1f28b811a023b0217dccab012508ee0a6809311f632e20cbc1010afa304439a8be50f0e5e6c0a680930a3e08ec41887b91702016c0cb8d2d1f0a286c1138cb71c720aa211dcc1117ca305c17d87dd27d1065e04983e507b62e043d28bae829b21e40cb8c17095230440a68093047614ac39a83070afa30746d191fd152514ae2548c11032e305c5968b6517e621e460e87350f06368c19591c1152608348d244a981260534183857d1812065c60b87b310f230746d1938b15262a5c2228f7b1b72291c5f983c9a11a03a211dc23b17010c1e08087b3053508ee11d8197182e0534049829b17fe497443c8f7b1b4a307211dc197182e024c3de8be514762a4c6d182fa832f0534049887900521ee414d857d26ea053404987b9053615f443c802917aa30747108a93047628ec5f291fd088a065a11dca97148e2a4c7bd814d01261ee414d8bff18122fccaa193cf09ee17bc1469072829b0534332867110f23c449ba814d0ce22e043328f11181238cc50d8cf50476024c4618baf190e14ac846423b9b6a024c1f08f1117e63044080873523762ffc2ba84a91785053611d866917e6024c18383e117ca0f2443c88fd0696378460e908d20e61c4c7bd8c1115263d6c10f88a5029a383a11dc87900b60c1c60e8be50126087c9538c16843f0f8447e834b0f7232f4156821f047534be32f8e1c8a0b198c282484b83fe103c307903d10da40fc970884a9a2b047406d4cfda5661f4a66ac8ed1ec633f246ac6df11da235466a4b4f91da208c5a74cfd91da2d3c9c491b499ab23b499b9389003d30ee5928ae518750c5643288670eee1dd43078617062a3bcc1354b9991d22e6265cc7b919570c9444d4ca794f609f263dca9d17060eb45b44bbb90222eec3e94c27ac0e45245c44b0388420d541bd8b03224d2e669c492b3169f3d8c8004b1f8f5e4e9a576c8c316712af605c8b149493020c03f86ac8b531a047558fa88b4724bc498896b18c6168c2d493250c7514ae05c8879183a) (ReplayFast.packedGroup 6 0x387c383809b0cae222c057816d20da408ca1440af9f4a0c8c06d80f30102068430c81d910ca11243ed889f15262a647bd892b26a64a7204dc8792812074406d80dd140a3e4c09d408b8a2a230c043884f0f660f9404580b30eee08fc12d809b106202bc9c694d50cd23b7408a865703a2072c06d815701de0a54836907128bd02be43c8093015e07c45e38bc51796141c35e917283e34d9c4e08a29017a3e84585409b90f2024c30e809b02962a4c4e181f116ce38220f8c1f1017a2bd45e341f197423ddc5cf414b90f202d413281811dda3e4c669805f15d22ca45e98bad17c62fc4adf84170752399c2b390e11d8e0ac46b883290f1502d66d18bfd17a62eb45f8835307524d5204dc09b29a902ce28a887901261ff440888250c3a007c04d853f01622a8454f8db9151e2744059826503023bb48f780af1c365aa40ad898e8167368c18340b18296099462e40afab7e178204dc8790cd2045444d8e31120d022e1f287b300ae14bc299808b10221dcc64b408b80ae0f9433887b3109e08dcbae8ffb10f2021c3bb825b284a3fb40aa81f103ea2814483906d2046385c3e9828d1baa2b2a043c84f0f6602e40708823213e46843ba87770a2a08fc12d808b015e026c09483e501623adc05980b5010e081e54390290fa502d67c9818111723c4405c80e102fe5d6c8f790a3152627044c380b51f42528c37641c18c86476c514417f97e23eb476891728167026c09487b310460f940588eb7015e213c84f91a10eee096c04580e101723fac44580b302fe2f8c5f88c0717fa1bbc87e417f91723c4485188b91e22208c3bb823f0eea145405a86b11f423fa41a987dd0892123400f820305421f64204817f01ba036c07a86491d5e0e5a0bfccc918b6352205ac643145228b45478a011892275a059c057046e021cbae8a871f8d02c64718fea81371ecc41180af109e46843bb808b047e1dd428a80e1017202cc04d8bf1180e2ff40588bac813702cc07087b31046427c8d087750a2a1ddc11f884f011602e404d8bc917ea2f9c5918ba303d2402414286b11465026e05980e10f66208c84f91a1109e022c05c809b193e3e845ce8ba503d21c245208a8f13e21a042c1889f0fb605fa04dc0b30f66208c427909f0eee022c11f87750a2a038404d8bcb01622f1a04dc0b301c21ecc427808b076602d45f486290f66213c4118777011603845f480b301fe1dd428a823f0c9228c44e4809a816b02cc1d980e10f66208c84f884f0116341405a8e510d623fa46ce844917da39a45eb8237091a53240c040b5a6ce2902059c0e10f66208c84f87750a2a213c04580af01722dbc5b98b7716ea2dfc3598f4a81631acc80440af8eea3c04747408b90462afca15888b1df1022655f9512810f015c542406397ea188c60392f3231a286c512898512361d148cd406180be00ac8bc805480bf0a045ae80af00be04045a6405f840e0a245a480b1016a017c5a8878f0e16396c521405f810e0224030808b00be018c0578ee705122d241408b5d01c22d9436380b30cd61c4c5a240b385022d740708b6506d60a045ae81c1166a1e043dc80b286d70a045ae80e116ca15d45b0808701120184045805f00c602bc77381c1166a0dac59c83db113623ec254436b840e0a245a4828116ba03847448b64840f15d45b0808701120184045805f00c602bc773828116ba070459a8b31040e2d941b58b51106212a21b5c28916920a045ae80af166204045a6820716ca1b1c043808900c2022c02f80631dce070459a80b1016a4f3c2c98a43168a3dec6dc87bd0ce2015c73e8c331f51081e598828116ba02bc0808b4d03822cd41f2808701120184045805f00c63b9c1448b49016202d40708b510f1e4f3c2c98a43168a22546dc88e711c6081a059cb5905122d24043808900c2022c02f8063015e3b9c05980b51e91081e89a820685130a045ae857d03822cd41408b5d06d60f6c59c835307ca2cc41d38289168210ac2aa89e5136e1dc21b5c4e116a20a245a080af05022d740808b4d0e420dac5a2472185022d740578101169a13845a88a2b05122d0405880b510f22d842158e210e422a5c5b28a4711c63a049e344e194560a045ae808701120184045805f00c602bc77380e111e223ec2708b6494570a245a0828116ba021c04480610116017c03180af1dce070459a8fe5168a04045a6836b16a203843308b6511361ee443c84e196b2070c5b0436b8a0e021c04480610116017c03180af1dce1e1c0e080b509c239fa144c08701120184045805f00c602bc773828116ba070459a83e105122d941b588e71fca2d143c385070c463de4515428985022d74043808900c2022c02f8063015e3b9c0e08b350aea2d841448661005212a60e18b58851315d45b081c1166a0a045ae828916b21ee401488fd1f06199402d821e8513021c04480610116017c03180af03863b9a057c1c1166a0a045ae8aed05122d040578b490aea2d8425481c1166a0a045ae87b3175e2d341328b3d23de10842308a9f190235445988ae716a12ebe0578b4905122d0425481c1166a0a045ae87b3016202d43638e8916622b9c5a893cf12da290c3fe8db91fde404a144c4a90aea2d840588bae850b0ea463340af85022d740e08b350f660a145a888c3167215d45b0828907362cc40578b4485130a045ae81c1166a)) (q (ReplayFast.packedGroup 6 0x1f5c2c180ad04ca060413191f1017d02b6522908d117a2a7c2b289f1015906863fe87db0f925ecc20e908d150105b600c852f0a2a018c0458fa310f2021c04d87b3109e08dc05388c307c2024c3bb825b040e0ab41a280b10fb65ecc3fd85b30fb2107486c8e61148a42340a5c179081a10542b6816d205a3c1c8e240b18f661ddc12d80190a5e018c0458fa310f2021c4278237014e230c3e887d30b064364730826502f22914846840d082a15b44518a93151a3dec4f58a69015b1a048f1409b8032022c1f087b31022460c47e8dd306961584436401981161ecc00c881111fa374c1a587251f4a176c43640198f66022c1f0801911fe2b9c02d80871186018c43c8093109e02c4056814b0536026a0a5c14b2bba3a72056c0b101160f8403187b300322b9c02d908f047e021c461887901260994522814b175a2fc47688b7f1a5a06dc1d68ce50159052e5228511214606840a58e891eea2dc20d0cb2316ea2f64286915c8163022c1f080630f660064573805b211e08fc04388c310f2024c0588265025a14443ee902d0d8e2c8c5d18b7517b20d4c1d6850724b60e4a096cf1517e102c6358808b07c2018c3d9801915ce016c847825b11fe021c46188790126213c0c0809b01622094101845c8163016c847825b003e07dc09687fd0eea02c429f84f3156d04b60d095310259068630d872f139604b6269844923f63a7204dd08f04b65e5404d8825003e07dc479834509b2522c156409b8eea5d7c3198b068033018c045849f118621e404380930f66026c3fe877500321ac4aa688bb211a551c3ee82650302541c0ad898f18b214fa00cc7b3010e024c461808b093e018c04d87fd0eea145443c812d003228a42788b0b1fee06041328a451f52428a00cc879010e024c46180630f66022c24f809b0ffa1dd428a812d1182339400c818123de577200cc265148a05fc059801902bf0704851412d80c6021c461887901262a8454f8db916160d4c096818104ca2914967817e825b47bc2308bf11e3a301a04dc05f10f2026c1328181017e2a8454f8f7b1b7247bcaee8ae916522eb45f895bf180e3dfcaa68be31dc63c748ae924f09d21bbc081890d182a1e644778fb4817f312c7d088bc8137291484688bd15422a7c5528f7b1b722a3c52380b32a3a18dc0888129006a00c462180ed114610c474f90a280c7022c1f08879010e230c049884f0f6611140318f8315ce19a447e80b51b263a8c28a853b0a7a007c08a81f30cae055c0a986b104fa037404d9109017e10542508181034210845f18281117902fe6d9863b12523b4204dc0dd035e1ff440388050eee096c14a80bf1bfe1054884809b1b76228a04dc05f15d22ca45d68ed118720d4c6b8943680c71ecc222808b118621e40438093109e016c04d85150a7614f400f813b00c60994375812d02be077c3fe877704b605ec34b869101b616446f441df816a21e40c081df175a301c5f18c4b0503338472141df816a06042108e13254e2e7a0afc08701161ecc222805b0276026c29e884f003e024c461806310f209947c981810a760f84a1c825b02be0aa43fe822704c610840ef8e1316d5098eaee8cfb2429077e78b8421152626dc32841a1974a301c23087dd1b2d04b60fb812c82771c9410f406380c607dc370812d8cc223fca3e406390f221f405a813b100e44240598a1b144a339462a891b14822aac075812d02960d4c1d68a2f2336018c2718a7f05b60794826414b9a522eb209dc8790166286c672898d14822aac45e812d81d634cc87c835300c502ce884935c8163043416587730fb2425c3e940af89920aac156825b2915026e3d98445011621e404388c30126213c6578dd30ef61dd411f87fd104a007c8178f8b0cc2187c04d80b5015e442405880b30cba1ac46d9935c81631284ad0840c815f06047c980af084257745d685ab16fd02be05880af01ea2a3432e898d1a3902d60ef8c02816710543539537293e44243e587cf0b8213dc31a8a2519ca3dec48d8a4115262aac4518a2f175902c60c080af15262a5c4e18a47284e2e7c5d28d331d9102be7c990bf114657742d58bac8137331c3758dd1131e50e2045c879010e230c049884f0f66022c6e987750c3a209400f809b088a40bc3308669016602bc3758eeb15ad026e3d9808b0eea1ff43bd823f1186021c43c8dd30c3a024c09d80b1153e2a3c0a580b50ce23fec02b857f24aa241c38f871727d5022e43c80871186024c3d985150116387c04d813b198a08fc0968265034207c65b38e9c834329140b681a116de2f1c7448bc883430d4c70f842b017a27045478d0714224d94450416d97422dac5d180eb0d8e3a9209dce1f0126187409d87fd0eee08fc0968265016a2a4c7bd89c31b72066405e8a75175904b60c08eed1f2605b45e98bad16fe04b45f8416da3de270459f90b8827718742e991dd0161026e045884f0f6614ec29e8445003e016c04d80af0dc219847189439038e096ca3e888d298d02be461808710f218743d9844500b6387c049884f016609940578f932606597c12d80e31b2a0d4456940b38e0e368c54b8dbb148e03ac55540afa872387c132817b1f264c0cb2f80db01ba0fca04dc84f003e230c43c80870f662044662825b287238c404d82650dd633340bd8495190a098c357409b90f250e47188811088a) (q (ReplayFast.packedGroup 6 0x238c47e8b2d161202fc57e88c31ed22c0205fc007163a1eac0b687a1017d05b647e8b09008200f4a979367132902fe21a8b0c8013001c58e900d161a002458c80431b62368c594400981c223ec47888ff165a2c845948b090fba00249be8afc8013001c58e803f11863bbc580400782da00240038b110eb202fc0808b150c461cd43c38789161a2bf47ab8ffb0cca42ac5808e1f14fe0d4c92840bf8e6a02fa0a7c8d1119e516455f40bf82da00240038b11008200f4b808a5914c229344ce814f15fa02fc921952f07862c247c18af8829f5c0453089c914be0acc0b68009000e2c4401e8043029e3f948d98b0c829f0e9c1ed8a7e824b40ec586400b90fe2c92004c00b164a21fc0058008811f0ebc580400b80162cb404781251641023e0058b2d000e2c4443c88fd11f62ca4584888b206a41dc57c86fb1601002e020804311b6238c5948b210f063c2c6d14007807e010c0a78b150c52001c596816d032a19345148a8f0016236c4738b291c422c22005c14f162a18a401f804302da06543268a2919ca067c3c38789161a2bf47fd8e3315f1001e0cf800700131e1459240078086053c58a8629007e1b1c3268a2913e22a3c047800b0012001c554887916521a04341889f11461fa43f3818f15e1067e0a78b150c52010401f804310fe2c940ca864d145a29746c241958d8e1acc04980e11631053e0a7816d9a4a2c920a7c759020104960e18124829718fc6a240bf817e2c8457e8dc10fba049643c8b28817f1cd43c087b70f722c3457e8231196902b626f909a8137492c24c83212425012e246840b081a0084250804b091a05bc62887d110263fa4a3b404b891a103420580211fc205e40b78c510fa2128446988df11b6204c3fe82c1010a07347f480b9014a029c6098bfb181a30144558c1f0e6a012c277850b210e2f842c58bee8097188c60285c109ea187c6f285151d622fba010c2c9058205e40b7858f010900363f6887911ee026c60680bf0e6a02b445b88eb183600340408083009616c435185bb22761f443eb9623180a188c3fe881525661adc01082c92e4210340ad8179124e13d42968a370a2a2fbc6dc8f1280432efc16583550042502c0a595de801b23dc3f6809b017e02b445b81250fa21f5c959814f18e605b44539357001a30fc6f2414f91ee1fb443c809b017e02b409287d125661ff43eb8c0d11d6306c45b87352276053c1a4846526ae0bec26c84d5219a375c23e83e8829f188c3528085180a067c35b814b17560d4ca05844908c210345df414b80ce41545df84bd16f9049604d8879181a1fb447b80bf015a23ac60d88b70e6a160c092913b28be188c0a586a5010a30140cf86b70d0228dc4f7898723760d4c9748bbe829723dc3f68879013602fc05688b70692119417d86172ada1354959844903ae3e2c23e8dd718ed049647b87ed013602fc05688b718e61a8450b876d02da1a1c1a4801f1bc6229c6f2800c813723dc3f6809b10221f4409288b70b62052c81b8c730d3618642a6414b8fda20443e888f7024a22dc2d8887901362ee45ca87d317c244eca2f86230efe00e4111831716fa09ac82a920b0b2a1764b74854d296e3982092c09b10221fb43e88bb900ba21e45ca87d317c223dc21d8cf70882110c730814b0b1e16342d6913b10d6188c3bf83430986131c01c853f0596007c5be8885022a053a05fc87917c223dc3f68125116e02fc541869f18e61a6c41040bf90f21fb447b8be1024a22dc89d8623017e0d4c1aa8bab177e53bca818473033e3f843d28183156905b647b8879150647fc63940bf817e2f82092c87908762efc67b814b2276188c1aa80bf8a0e303439a9436815b33dc3f688790c26026c60680ad172a1eec9c0409b9022026a056c879017e02b460d40bf8fda23aa056c231015a152443c8cf7029644ec311843b177e0d542ce8415017e2fbc4c289b306f2049481c414b8d3e12c2092ccf70c2621e421d8bbf06aa10543f6913106fe2df406e866718be0cb205fc05f10f22efc3c482310eb20d545728833113a18fc3109159001a261486989d32276292c4d98a2914b21b1c05f875123ce44c41bf824723d6447407282d322ba0fe40df8c24817f017c12486c70c461e241a983ab04621dbc4d48a11130a33d44f689ef132a27044d9935f0bbe0a1c59f837906fa014c16c81950b4502c63dd93a6813723dc04d40ad91ee21e470a8735181a026e3d687ed274e14aa031d1cd020638fa00cc0870126213c3d988791186022c03180191f4608dc053809b015a222c05f87fd0eea1ddc28a852f04b605b40d080f3024a2914846817b010602c43ed90970fb243640a58e6082f7517c583412584ca05ec06d8125187e1a442c886ae8343022c00c87b3109e08dc056888b010e21e44618063013602fc3fe87750a5e1ddc12d816d010201fc3fd80b082db07cca129048817f3e8c049816d04ca02fca958eeb257a0a320b6cfa30126423445e8aa1153e3dec07181f31c0203742b240e3948a5dc4ba58353259d02b643c808b00323e8c043809b1186018c04987b31ff602b43ba87fd017e09948468f8f117a2a8454f8f7b151e368cba540bf830202fc5508a9f138647bc4a440ad8f66022c1f0889b00323fec43c8fa3010e026c42782371186018c049856902da1ff43b9810d0552038c11382210342) (ReplayFast.packedGroup 6 0x25c61618092929351bc45f4947901622fa04ecbf9013a2fda49fc87917fa250c49f8415084206044a38a9307c22ff444f87db0fba2fe43dc834b11fa4e9c26884772565251e43c8bfd127e10cc4a183e101d6293c7bd8e35239a18f47988be709c22f643de84451fca3e8c5fb88e711fa353c05a493f90f22ff44a180eb127e0eb45d188c317ee228c5498f7b1c6a3cc45f38bd91eae3e8c47388fd0126070c05a493f90f22ff4075893f2681250e0758bc9077e10ac97d893f9ef626dc31b887506f524ee233910c8a6f13cc29b493990fa44ea49bc1811ed646144674921891223442f582cd296a07540e88ada922b1d7c6e2891492332464799427791a209dc3e8491d858603845874919994e3a6229bc5372d05245692388cf0932234a186cf331d3211e4a6085e30bce217a10cc21504320c32488c2db122e0942486ccf725c523ce67b953e91e34c4c00f48ef814e02942a0802504e1126624c88290f9923ae1248c8d25a2112463e8092912b22542c24499ac22126217ec2fd17d9236e37b801f2b72234a453c8a70f362bfa453cb930f12302a44aca0905d921b66df8b8690c7096c87443998732036a30ed0190c391f3624787cc909f07842b448218caa14f4a3e480f86a6579a07dc3a1073e08fc07d47a5832a26123d1cc0517de592c35980b917f51e7e849903917291e3e52380e8808b290c022478b97ee38a45ec47738ad239621a8c35112e112be21484ae8edb1cd45f540fb889203ea3a4c4d7017e104a390c2fb05291c7e16c82948a273ff490440df84622a3c683932706fa0a8406f830e81f703ec74243278fca1b1c2898bf880bf017c61d400780be001c19340c5800e017c062471780be31fa087c05f000e043a0c8c05f032105d6003805f02e913fe02f800709fd0bfe02f800705fd08e600382388e0f001c02f8d3c8077001c01d446f80be11ba376c00718411b7e02f88ee8d5f001c02f8a648d4f001c02f8c4e8d47001c02f8c828d0f017c00392a88ca3001c02f8fde83c7017c00381e28c3b017c003880e85c7001c02f82e28c33001c02f927e8c07017c0038c608bc3017c8c345df800e017c6864419800e10621d8c05f000e0ec22ecc05f000e36322e9c0071cad16ce003805f1fe516c602f8c248b57001c02f94d68b47017c8c8459380be24e22c5c05f22391606003805f1e4108b602f822c8afb017c4314575800e017c720456d800e4cfa2b4c00700be1e8a106c05f000e08322b3c05f000e389a2b0c0071ce1155e02f80070c05155602f80072d79153600392b48a7f001c02f8f3c8a5b017c8be450d80be5252278c00700be3862277c05f000e521a274c0072249064e003819289c7001c02f92aa89c3001c02f8c56897b017c0038a908963001c02f8f388953017c793446d800e017c2364465800e46a222ec007225910b60038d70883b017c003911e8813017c00390e28803001c02f92008767001c7744393800e29421b5c0071239004e003801286a3001c48c432d800e2442187c00712290bee003890c85db001c02f8c3885b7001c02f894685b3017c003894285a7001c02f8920812f001c02f8096856b017c49f407180be01c2150c05f12750a6e02f8c62852b017c49b428d80be3c3a144c05f18790a165e58c5b178d0a061f1815484fb20c4aa2814284c72e2c5e38bf126fe2e82110cbe317122f149bf8b9e83bf2e447058c0e838307d447d866f02ae226c42881d50e6106fe4f48880836f21aca73834c833f067c60641a190260ad20cfcbbf17a22e546608baa832b589c5df414b98362efc6068bab0e6a409a09bc7b5135d049635886e10dba230400f82c71c5903560f9811502a502fe1878d4a808b001c1858fbb0089023e1fc8401031e06e2046c05f000e188c3ee858080871364176834e808323b436f872c807f070c5c8400b8dba1b8400f4009958e0e1495f400780122c940038d8315f1001e0048b25000e3b64590400780122c940928007163a002c57e87af00122c9402b8883007e2c241a58e0d011d00fe00483c11649002e00580090f3e2c92005c009001500f63da85350cce364a004c009007a36d46a2403d800e2c7405f8b0d0f6200f401f895f00822c240218fa30cd62b9c57e89df15f22a740758136808701045848a1b000e2c7405f8b0d008602e44738b1524ba2be41f191d480872c6443c805f143600245888621249e2cb435e8041147e2a340468aa900862ca473e8f071c664ab445187090b4a0352020c0091622010401f814b1602065458c835307520e4c4e389ed007e010c325918f0d7a067a0cac14b160200240708b2d008202f44e389ed1a89052e4c98a8d143600245888007163a010401e88c310f22bf4594952f1cfa1d2462340bf80122c4401e8043017e2be428381951632052c5168a010aae1e843cc8afd10622c820cac50700122c44310803f008639f450d8db50c8a15440ca819f957a2cb205fc0bf074e1524094805b0012001c58e83bf07860eb45848afd16021ecc130908e817f00245888621007a00fc28380eb085900260038b1d00322bf40038b1d203e2c343d0800915f20f0c9218995149a01e607580788013001c58e8009203e2c34020803d007e34243348b0106a605b457e83ab017d05b63d98d60817f1e841188c2c801321e44458b29000e2c7401f80091642)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23448f784491bf905ce161803281bf00cc47182a72a8a2f640198507013a2e34118804f17ce59ac39a817317ee01e63d5909e809f027474d8bf900662e3447187810f122b0c5fb4033813a042c5fa80331d3615dc5fc4033809e060404e8b8d10fa44ec5fe80332e6a2f22019c0df17f2042c5fa809d171a00cc5fb87ab0b3e120457389b917b22dd464983c300f100ce027818110fa037c89d8bfd08420d5404e8b8d0462127c5fc810b17ea024c39a831517460f5c0198bd923a632d41e18a4b16ea261433786e31489037e419804f012602747b9404f82162fd404e8b8d10f22ff406f8197179215549be8bf911f615dcbe287db009e121c24292b3003e183c4b981b6809f065c5e4810b17ea21e45fe809d171a4df45fc85772f8a1f6c47d855501be04840e0878f009e0214160924918da08440c188171569013e43c8bfd0126065c5e4809d171a042c5fa937d17f223ec2bb97c50fb6037c2aa81c10f1e2fdc2e287e70fd2050c5ec83bd04622b540c4819d05363c8c92b826d073a0f745ba804f096227946ab82ed0a3a141c10541c185d641d4223819d24ad065e06f8415013a2e34118887917fa042c5fa88ff086e065c5fc8e9b0fba3e341d383c307562dd45d1949b08e652e42eb419781be10e4a4f810b17ea23fc24f841510f22ff4049809d171a20cc0cb82e709860704835906f0f562fdc18a834304da526c5d1431584620d4c1d583791516341c3f4823883830274019805d17b223fc5c692b310a6070444d8b750cc2291401c42e78fde18542bb88ff013a2e34118956d0f1e21bc95987b703ee3c6426b83e3118d065ea4f87ef08ee11d425b92b305cd037e43c8bfd02162fd404e8b8d01be193c5d18555032e1f6c18a8449137e2fdc3d5848115ce1e4a18ac87917fa193c2aa80df02162fd447d8197204607f461a809d277e1354191885b0fc633145fb419790f22ff4327855508de065c18a446f90f22ff4327855502162fd406f88fb2566204423b81f717ee135419187e2862b027406f887917fa193c2aa810b17ea23ec17383230fc62fdc3d5846f06291f8e04e8b8d0c9e2e8c1d5835302162fd406f857704621cd41248287018e2652173d56d0c1e1854173801e8c9f042c5fa80df0aee23ec04e8b8d10f22ff43c58bc92f8a1f6c3278487090a4acc00f860f048606da327c8fb1fc2102c20682c1058e193c3c7826d074a07349598d35003d1e3e3d58efe81bf21e45fe810b17ea02745c68bf926fa2f2447f80df0f170f5c6c484730fc653ba06fc10b17ea02745c6887917fa2fe49be8bc90126070c5fb87dd1d3608c45d183ab1f1a037c2248fe10baa1e2c3d892a5072a1034299852f057a05e400f478b813a25722eac8ff03fe4c5206fc87917fa02745c6823101262fe43ee8e9b17460eac1a981c317ee042c5fa80df0cc234dc5ec8d0f149a45b206fc87917fa02745c6823101262fe43ee8e9b17460eac7c684310866042c5fa937d179223fc0e18bf715aa2f9c06f8b7515ce07fc1f187b109a6017423b8ec481bf08c457989c1149a1d4439b80de8b3f02745c6823109021eac5ec8ae716ea0f0c5678ecc8aef02745c687a10f122f642408bf681bf0f0c439873901bd15565e4809d171a167c5d144bb900a0bb2085c87d2276042a106c8d720b1042e049810b17461c0404e8b8d17fa08345f38a45211a12ec5fc87dd1d363c1cbe2876f1dfa49ec2ea803b206512ee1068be70e0242345228bfd0126042c5d1809d171a4dfc93d8bc916ea00ecaa28f9d1cf90836380810b17fa024c5d1809d171a0d4c11883ab26fe36545e48431041a20cc2378bf70e6a1e24063823888df23f404e901f0f563e0c4ae420d97fa02745c6821d17f23e542368bd9203e2fda085c701012602745c6820d10f22ff437d8b750216250c5ec83d70cca460c5fc900d0aed08361c1887d17ce08345ec913b0a0e024c56a846f17f908360498be70e024234522809d10f22ff410e8181041a0f5c6c480f50aa228a46728a8f259e240c534420d8e0202745c68ad5179246fc0878e210ce21e045498a9702db3dec6dc878e813b02745e484bb012624fc5ba820d1ff62f64283893917fa05b45f38a452a3a286c7bd8db515263c5c0c085550abd05b604e8bc9097625c204ec93f16ea08347fd8bd912722ff43c586690b0e05b404e478b92722ff421584bb012624fc5ba820d1ff62f642838be7148a547450d8f7b1b6a2a4c7e98f1717f224dc2aac0870d621e2a25dc93f16ea08347fd8bd90a0e263c5fa893917fa2b547df85870cd22f9c522951d08de286c01d83c9931a370a106c93917fa263c5fa893f16ea08345fc87b911fa238c5e4855517ee38845498a971ef636e452384bb17b219c401e83c8897724e45fe820d17f223f45e488e3012615545fb8e2115263dec49f8b750a0e54743348d09097515561068bf911fa2f2449c8bfd15aa1cd44ce8bd900e61e1c3f487e70a0e38845498a4f1ef632d41158554933b08345fc88e3012624e447e8bc90f722ff44c78bf5127e2dd43388e2115262a5c7bd8db9148e26741e4c3c917cd26765e48b43097741dc5d1420d92722ff44c7893f16ea1f7400c8bf7038601cc0498bd911ce2f246238a93149e3dec6a793a1041a332425d8b431745263e43c893f16ea20c45fc80e101262ff40e1801917ed) (ReplayFast.packedGroup 6 0x25fc02e8265216e07fc06b90550356055c34c94dd2ebe323a122c17f12fe277c5738661216d08f6088817f12fe35ea0bfc17f04ca060411e84d50cde0914088821c82ff08f426a866f022219a4aa68bf117c600cc0bf87130a2a303c4878281880a3052122c019048a2dfc5d68ed10a39091611e8be3022219bc3348bf12a9a00643898c0e847b14fc11e8019172d08f629f84d5022230745d68ed117c62ba413987a100ba0d4c1d58231050208f4132803309622f4c5b38e2b180e153c60a83310c0609141c5812d0d9a1b2c21384291a1e0bb45268edb0535153e47d87ab198a08fc11883ab06a6044460e92d113822714526899918d20a1c3ed83230f1d12c629f84d507c612c447e87ab113512c611e82651da22eb426a8be30f4209cc02e828107563054088803317c610141f1827300ba37ac5f1423d84e614fc26a8111183a2eb40c084b117a60f8c0c0823d1472226a258c23107562f8c3d08111183a3b4420b8afb272626cc4f28c551afe2cfc60a823f1d290a0611883ab06a6044460e88710c4649143a98bfd13822954132891b03020df457d921f01ba2f4c07a8280880b1014258453f975a044408080330c46303c3938be28a3b03ac1a984dc848b201c122875a89ab2eb45bf8ed109aa03ac1a9801909bb044460781010e6a00cc3118aea89ab2f8c7a98b968987253416c97088133303c7088735013112de97680718bfe01c450c413597a6044409a8c1c8963301c7b78ec8862734bc080413584ca5edc0c04111826a021c0888313104647b4237c0b910461ddc3ba85330a5e49c4236c3171cdd10de070892108dd0c56473891d1d150c4e08887b1026904461898111170204d2189c0e117c60c4c5f880b9009e18a47d6811111c61e043dc87ab172e303c39a96cd222e3d6412487fd175a32a4556892117a608a40c043138222204c08882c305fa303c5e988e317c60384654932f11a2122c55f87cd06262eb47d287b9172e153c96a42fd91c605ce3d58ac2822310dc6078c1517c605cc3cc80e116fe1bbc05c81111da22884500914d062905ce60a8be301c2301c05c82fd17a6239c21b8c0f022228845008e430a2a3a2c4118e99017605ccbaa44378eb204d217ec13505fa0c560438b9685fb2f8c0708c0701723054377804f04e61e9c17e92dd0e0a2fc43588d0902223b445108f45140233a461785530fb61ff428a93631fd24a04a8742fda186290a03bc0190439005603b86b11d16024c8468265002a0064142c119030106462838cf122d901de0c8908d050a0c5421b807711c64df417e8c02862b11b418a82730322013c03b908d11c60a1444e87351bb61f743c18c4908562a4c54a8a8d27fa293c75f8f452742353c13d85c9045612c45f486b905b60bb427484b720f20c544888766896f13741968359130912c675f86290d9215d44c3891106b212a43b3446d8322021c846444781ca03b4390419180ee0a1444e80b9120e024c132818103223e8422387b9020247bc4e08d750179111e13284470301064613281810322111e05c821c832302e403b889d120e3ecc00a40778d6206446e2908d13ba06443588dc501260a141f6844700ee1ff48fa9404888f1ac46e2908d1416087203bc28503221ac46e28093211a01dc7d083a902020fb466287f1047e398459f8ccb13821f6ca00431598020c545f54437971e0c545c542e986d6489a0c8c6b103220ba4799908c85d3064417480b9012600648db4191832204048464191888e0c545f58ad105fa0a141748181083610dc35880b911a6245402784491f42350ca83867f0e6a0642223c28505d2060421b86b115b22fa422380930172234c4678f33009e11244158499180218a43628fa106b639141d4853f1525111e1748437050a060444e94110ffa450c03b877727de2a3466b8451088e22e484686b118f25572223d44b156639847af42e984ca1ac41744437886e1f7460144378fba0bf218ac6bd0d66024c05c804e85d310dc846407785d20c5422382fd0fba0bf404986bd211a1e0414286b108da060403b87b30f622e2c5eb83311f91111e18a908d0f56040218ac6b11b8a0a141748447030202e402786b30f021ac417e831517ae17f473a87dd28ea4fba18ac89d0f621ef448a8dc685d30a1435882e9062a11b4237c8d3119e123440f88da88db09948464315913a300c18a91ad088f1ac421bc8d3119e123441488da862b1ecc9be8b8e85d31ac40c082e9211a01dc3d9821c85d30a140c0841b17d202e4027862905d20c54b93922c862b1cd460042e98f021ac43d587b318062e3c1988e751e050b9e46988cf103e4542155c7b118550a9e1c38d848423120c14b420b979e0ed45d441cdaca2156a0e2d3110a8107061ef8ade836f09c41fa8c28833b2fc46d18bec832f07140e68156813b0aa417482aa809f42cc019804f05862f9c06f8bf9013a2e340cb818116261d741d58b750ae22e8a0cbc033009e3a2c47380df17f202745c683ed0176208c5fb891d08da2e8a0b9c5e310bd013e0278bc901be2fe43ee93bc809f2f2406f8bf90fba013c04e923f1719037e04e8b8d01be2f241de823110f22ff401988e310263714468973503023e6c93484890bba2e8ca6d835316761eac4d98bf718aa23aa06fc87917fa00cc4718833093e037c5ba817317ce1a141e788130302)) (q (ReplayFast.packedGroup 6 0x2d2c03283dd1aed078e5748b7f265603ac19d8a1b1d4a32dc6da852301fa078a117c27303ba2fc40808111180e3dbc0198623181e1cd406b800f0f6e20cc2a48c1d0132022c5a5806501ea08bc5d6926b26be525a117c4491a7d07760808111180e3dbc0198623181e1cd400780d7183a1994117802917a6248c93581dd16fd08be5cb81010222301c7b780330c46303c39a800f01ae3074ab2822f130e0cec5508b7f118255145b383dd1bcd08be1188c0f0f1204040888c071ede00cc3118c1d15d208bc50d8a21131a32dc4f58c930cee23043419211037614040f1422f82224cac1a981dd8df62eb2007c0d70222307460a800f03ba301c80f8c0f020236b42a1822f0f0600cc5508b972d1e293c8509210845f08bc5d68353022207746038c0f020236b439a80331542188c4c3422f801e04440ee8c0712fe230c0198dad0df6188c63a932a83bb035c0078665182a044460e83130066188c0ee82731f462f4c117838311860f6c60786ab217a2dfc07583bf048a0d545e0945314b509163c187351422261452c8a9f136620341f88259176a472c488422f81ae003c0ee8fa317a6044418980330c4630745d68b6706a60ea41178d37181d08be39a90c120a50776088800f01ae0c4c0198623182a2e5c73181dd175a0d4c1178c0f1c2208f639a8d10845f407c06b41dd801e035c80f838301ae0444b478c151cc62e5c00783130066188c38086650a9230745748c0f1c220a0c39a817b149a3b8c8548cb31db6140422386a717a623fc371812d07862dfa0bdc73514b229bc54f880d048e22f445f86cd0e0e0b647e18331142a4222096c1110066188c68390d307022f0420a878a801f003c13281112b3a04ae00c810081f709944bf91b681172a945238aa101ae05b4384867123be2dfa007c111183a2fc4adf8c1501ae00cc096800f01161ef47d18c070606303c4618bad01320c1c9af851516fe3f9c338816d117902665148db919ca2a8473e86370a021942045c00f02223074096803317e230545cb8e6301162dfc07583c30256303c7088099175a0f5c07d80f5158e28a45268ce51a0e3b6c2714099878603fc1a980988257035c088808b16fe03ac5f88c1d025a3a9428a87b11fce044460e812d0aca22f2045c0d70222003c60e812d00662fc41f18671011604ac0bd87b115ce301c142816d259223043fe8fe70892420472385330f8209aa0b6caa102da2a920bdcc15022205ec60e412b8116044460a8c1d025a00cc5f8812b02f71da4607412b822230745f880d70f621dec3bb85150ffa43dc7d4408b801e0f8c06b8111006630745f88c15047e022c47f959d180e526c1818bad181e1ec43bd87770a2a1ff478e838d09cd022e11f80d7001e0f8c0888b97183a04b4adf91d5181e384439a8249175a0e74a4d844914c60602007c111183a04b45f8800f17a604440198c1d01ae36fc67f92c911822eb45e087fd1c22112491c87b11fce503c297817b18560484008c1790819003e5e98bf1182a044460e8aa1154636e47a28307001e201429185c7181e022c5cb8e6321fd003e5f8811100662a847bd81dd2b7e3074096812f1b720c1c28a8aa5148e2a8c7a28a4f17a6305406b854915d204ac14d87e1065e08bc60787b1001e149c4f98a151fce3f0c4218b970bfe1c0438489071ff6392a007c111183a36e41838f7b2b7e2ba400780110a021cdc1b686ec82572fc4088803315423dec0ee95bf183a04b40978db9060e293c60a80d70a9227d409587e1045e149c280873706da18e2117ccb3182907762848e7c825f2a7c4f88aa11ef618dc0c68682825727d45f88111006630745508db9158e03d41838aa712562a8c5e9812d2b7e3054574829502562dfc0ee8bad02061534935412b852a3dec66c80f90ad20bb42a6880708b2261c10c86190c7204bc09584b283bb293c0888c1501ae15241ee81dd181e149c46185010e6e5a3c731875283bb305460e97c10f0603ea0bfcbb506160bb209dc6231cfa286c4c68db513d62ed41858ac70d0603242d840d782fe04ec1ee81dd00ba5a3c11780d70cd2045c8838c31222a0e84bae940681af035c7688be3022230745f8812d0e2645cc6078515121d08be5f18b970f4201740bf813b07ba044406b80330c463b4460e8ae9182a0a0433782451a122fc411e8edb0ea613ec1178739088e473c31c83bd14362f4c6da81ff251e2b1a11ec623149608f45294245827604445f180d700660a043378b970f4205fc1ee8c1d181e384439a8a13048907760bf813b07ba044406b803317c630744618c0f0e6a1e1c0ee8e110502284c33782458d562fc20eec13b01ae05fc5f181111062301c7b787130df62fc209dc11101ae00cc311817f1da22f8c60e8ae916fe016c999803901d618e450d8a21144a32dc649892b1186303c26e91a70e6a1e1c2ac835706b2089c119836906ca2f04122823f07e236143b18c150a32202c09d832d0d462f4c4d681dd08b60cd4255424587b60e74151949b08920c8c2568bd2847b36d467a8ac71cf618e206bcbe3022205fc4bf8b970f425a3c132818106aa04047688c1d01ae2f4cad983bd082e2bec9c989b913a6279464983f91afe31a41578c150fb6332a06bc23d048a05fc1eb8101111e035c36a90bd09d6195464791890739035e080823d048a1eac47f817f07ae) (ReplayFast.packedGroup 6 0x4b40148bcd173a04d639a9078825b1ef444e8a67268e0f9402b810d1ffa09c205ad01f0036024c08c8265009e1adc31187bd117a1ff491c812d2daa0f8405a82070ffe3b0c02b8da31b1e4992096c0930d6e199445e87fd11821ef4014968d0e6a01e41f28057040e3b0a03cc62300f22dbc8d88b9c8233006c049818123de2a7c08c812d0d6e042c80f8100825b1994049812d00524142096c093203e57ba08cc01b01263c5c5498f7b23de2a7c5208a290f7a00547fb8c6b2ee21b645d040df95422a7c6dc8a8f1b46439a03cce211e7646aa02dc093003600548f48e21206a46ac54683c916e5006e00d80790f620404027862318021cd402d889d235a1ef45c7878118061f7406f876f174901e602d889d00f2040460091ad009e188c08c8ba500b6300c39a87dd06a64eea08cc04f01bf016c60187dd003604640968a93189222945e5842101bd04b652789b71b822e3c7ab93c711ce2d0c55f8689229d0466311805b18061e0c39a87dd15b22fa400a81111c6a2ddc2b88bcb189210ac9dd91c116da2a4c54693fd06ae0d642808a5914de293c4f5830f0ace2004341815d05b5044639a87dd143628847bd898519262a4c582407980b6300c3ee801b00f237ec338858916ed037e0b9818080f301e4027805b18062b6406f80150222024c04681188223016c601801b02222d4c5c7937d17960f5c473889a8223006c07dc08708dd037e80f801a80f3006c80f805b0172024c1328c030fba005407d915f153e2a3c722405b8036016c33287b7086a04046008735009e188c03c8b7701be2e941a990a5130a10ac4d98bcb233623f48558c9081bf006c02d87b70cca10d4080804f0c4601e464e8b7710662b6406f88fd179610ac1df8e2107e62a4c54c835706b23dec4db892b0c7635547b2850104621384073c2fb01cd037e00d805b0f6e199421a8c0115b23d5c44d8b8f07ae1e240878bca80f31edc3328435180255145e58079174a0f7437d88e3113501e639a8ce680b7006c3db80151e3e016c60080791812238c39a80df0ce255147fd889b17962e3c1ee842b1a362e9206fcc010e6a238c5f48f1f16ee471471a8ba519ea10dc8dd818080f3016c600801500361cd406f954500f22f2c3fe8fd081bf3c7c00a8be916ee471471a8ba514363dec6da898515264574b938e2101ea36645e5407980b6300439a8be90202013c78f801500362b64aa28bcb240e10ac9ad8e2124d624a40c0844908b611645498ba51012470c4c383dd21020b6c1ac839f2dd2136c187405b80361edc02d8b811811016e02d8bcb00f2013c78f801517d2410c117405b80f2013c78f801517d2006caa28c9d238a4bcc5d28a1b258a36d4049901300b62b1a03ccf1f002a2fa400d80b904ca024c0c091ef14522a7c03c915d1f52016e07a851500b501e667f8bca80b755145bb8e8d174a0f5c834839f08fa207200dc01b00b6044447e8079020209943d581811ba63e0c8f7851517d200545148fa880f301e400d811111fa016c5ed804f0c46037c7c08f83174a1eac1a997bf1801037e0888c4317b62fa400a80df0f56465c8b940798222006c5ed82c3102601e406fc1e31801016e02d8b7700362f6c08881f1012604b406f810104ca0604b93842123de25844e0821f174a230c09a8b8f10e25e3210fc0df04ca5c9c0c080eb093e0eb45179321243e118484589b3047e335c65e8fc1171e37bc0c581b903de04c44bb412d803604b408841f18036044405c804f025b188c09a41119806044409641738176239c1eb875f293636242f593b4825b04b4601413580b62ddc5ed821f26d5006e5e5801b16ee3274068826503e103469bd804e803704d460182450036238c5ed81e302e6300200dc8e305fa19a42c380d10036060455791ef138109160948093048a19a412386fb1749091e83b8bca848b2f2c5f480151e3e08bc1329207030108be2158ad9009e4dec9ad80c51252039422d845708b228a48e485b1158d07c68de818083c72fa400a8712826b2f2c419889d26fa31245c78a93149e04d400c91ac826b2f6c9be8e2f171e021c600412d90662f6c44e91ad1f2a046600c8b8e822302e45fa86231eea2f6a06bcd6d1cfd022e5b88ca32f7d003e43c800e8067419c5c4400f8222307406b800f011604b4019827d0902407c461812b03e100ce0458119026a006401941358116035c08886b11f2e553208cc08b01ae407cadf403381ae04d45bf8671025a044460e8c0717a6003c04587590f6e08bc5f88119178209940f18032845f003c045914701ad078e2a4809902da4b241858a271b7e47241714135825a04446038bd3026a00cc7b791d0825b0444007808b01ae1edcaa288fd16fe407c0758bf12b7e0774603954d03c62e5cb4783c324f62eb41eb822f10e60d545e082651b1204b407a8a29169508be1be8d7d1365078e00c808a83bb3e8c240408b81ae003c3db8c0f0e6a022c13e86170cd62dfc07581dd0052277c2a28b972d1e2eb428a89a483bb022c00780d711f619ac3db889b04fa2dfc30b8111020200cc3118c0f0e6a30745e9814307b62eb45b38353214a3a74508841713822f046e480f505c238c400f8fb11ee1022e0ee8bf1020204446038f6f0066188c607873501ae003c3db8c1d045e2e5cb4787891f0a14040f1954517a649ac04c808b175a))) (q (q (ReplayFast.packedGroup 6 0x26d2085cbcf06562f32074c0e9179e2f345c38231065503a66908029017238845498f7b11ca10ac50e80b599762da2059cbcf254e2f1203bc077005202cc4458f90816700a405c889d016a03a4bc186550a2a253c47193c7016628847bd8a01152638844eb40e981d200a405a811f017222743788abf0ca61f34166839d04ba0c5c8658059072a591c44488a30ad62a4c7bd80b281d300a44468f90816b195c37886f30f9a36aca42407780520f743348117222a441c1d086f1222501ce47189210ebd00a603980290706006c04980770302099402786230d6e02d408c810b0f5601e450d8a3f263639fc37d8bc5178e19c40744079931a27ac46080791179046635b86231c4210ac5498a8d12523dec4c689eb06162ed434086830ba20bb40988a09007616fc31d410b81260604132804f0d6e188c1c18bcd0216286c51f931b1cfe1bec5e28bc70ce21edc074c09901d1042e35b898d13d6230418586770d0606ec38340b58302099402786230706127c47e878b082a228c4948a8d131a27ac460807986161a0434181bb0ba21c1a03bc073106600a400d91ef1e2e2a7c546807706aa024c10e92f5130a25fc02786b70e6a13c2039c029003601e40c0807300ef188c10e897f021501ce00d802900ee2a4c7bd8e331d6e01e40c08421151a27ac049889d00e645bc10e92f5118625fc2a1804f117a33fc8b0880507663bda03cc01b005201dc54689eb15263dec049889d00e60e0c1f68265009e239431186b70d021a0c2c18079118222f418581bb0ffa20145838707093e048203cc09304ca4c040274077812601cc4518f17082a0604132804f0c46368c47290a7260101ce5508a9f1ef62a3c8f7818104ca368c472405b81d62dc201dc0c3031a059a014c0290036024c02d804f0c461adc01d807715822e7c5d380c50e6a01cc3c38a1b1ef63eec75487e70fd226344f5829b11820c2c34181bb05d901de311807915423dec03b40798036024c35b862311823fdc224818100f2286c7bd89eb016901e6049801b0d6e3fdc0c088c10892188c03c8a37016b2a4c34188a302b6356a03cc62300ef39fc09a8bdc8077006c049805b009e1adc311803b005201dc03c8a8d13d61a042c180b4818b39fc5cf40b591fa1eac00c88111ba633143e887ef21ca37dc1358cb11a5501e647e87ab113e1f6c00c8811198a2194235909d04d6088c3ea40778eb2024c35b862300ee01e46d1920f1752286c80b84f080f3024c35b8a93152e3dec523920f1d922b340468019171101de5508a9f1ef62a3c6d1920e80db05a409882ec8077006c014803b0216016e132818100ee040201dc03b0126188c35b805b1cfe286c6728f7b13d6290454986830e12227c45181b105be230418584a31592064a02dcb9f20fa2f1201dca9f151e016c01d804e80b7228c132965e80772a7c54788a315423dec73f842b178900a600d80930076040402786b700f203140148fbd240e2f1c5e68ac90a5900a6062801b005200ec05a88330126040402786b70c46152402d8a93151a2a5c4c689eb148e22f4460830b0d021a0cb4685d103761cd417689870262033c0b3806d0316130c385405b818a01e400d8029007602d43db80930202013c35b8623113a228c02d8671023205b413141199066024c46080e32d19016e062807900b5031601d8101003600a405a87b70126013c35b88fd2a8a08740c080c5117a23043fe8449285e0d241a1815d1146105408c415d8d6e0c2c3118a93152e3dec52392652ee2333c8bb8735202e15b416d4119913e1f6c43286130c1a021464c801e818b2a8454f8f7b199e031203cc01b005200ec08c8101009e188c03c8b91174e2de4096c3b704624dca03cc01b005200ec08c87350cca006c014803b016a20cc0498101009e1adc311854900f2127c8c183a7025a2b045c1977116d61e241fe8a1b19ca3decb8e898d14823eec8bb830b0ac104b639a835314224eec19d87e916d208c411c4119816a20cc0498101009e2274aa281df023200b45648ce31581046639a862301c6228c549898706a62e0c5ce8789021d038e39a842b08622e745c38353075608c45088238816b024c080804f0d6e02d401a80df807e070c56e808c816b227436983530c464cec63d80eb0676009c3a2918c80771ec4222803b0f6200a40498015050a099407185330a5e02d445e92390ffa1ddc93882c704d502d605a8a9f01be2a3c6d1803481c74a943ba877b04461ff441290cb1f1243c205ac03b0f6200a400d80932a8a08740c082651ba61454299852f016a1f6c00b8cc5102209ac1119270816b3c1c816403ba03e1ec43ac80290a92006c049889d002a00ec2fb826504c6376c0278a451b461f7454991691e0e46348e1802d01ca3b3a01dc093113a098c770862104ca013c04c9197202500a600c80290036024c08c8265009e1adc31187bd113a02d424f80e30da629f41a98e890076299c3388099259e290407440e38052006c049811904ca013c35b87bd113a0d2c47e9545285e1ff445e8aa1153e3dec07140b58052006c049811904ca013c35b87bd00b619c41f280570c4602d401292390592495454f85470e7a101a05acec3291640a454385128053006c049811904ca013c35b86230cca407c05a8aa1153e3dec54789f124ba388444f88a30d021f6c20a85832746) (ReplayFast.packedGroup 6 0x3ec1a98359137a2ea419581112382089cbb884e107ca015c0c48ec3110a4a6a07dc0290172013c311833b27761f7475b40e992ae1ad435c82ed02123f2a045c01500e600a405c804f011603a4062c6230e6a03145498da317521c9c5ef40c58c463dec4c38353018903a60458001002a00a405c804f0c464f1c55f873522224adc0c040d193d6249a05dc073005202e4027862301762ea401a8b93025a2dea05dc7350fba0cac40793ba8117000400a8077005202e402786231816368c9538a9317ba3dec93282c31ff6200c5e640158052000405c804f0c46238c05c804f0586371440986b1157e122c0a788d10632597c3ed87d9114a160c86240138c46368c3ee878306562a4c54a93bb2382083c75f8f4520ae0d7c280850900260cb44008a0f05da1ae42c29168800301dc03980290172013c311801b113a005400088330116188c6d18a93151a2a5c7bd8db913d6291c68f86371cfa47348c786810d063b2438490ef016606cc4c3911100760d5c1a840b39f524734755408b974206743b6927c800300040398077005202e40278623006a022c0598ba10eda2f1c1a989852a8a286c73f8bd68167022c000803500e601dc00a80290172013c00d80b30e26188c44e8bcd1cfe286c7bd89eb15261a0440983cf0b061f447949306816702cc5ee9545179902ce47180b9009e188c0598ffb2a8a2e1c5ce8ac9010d02ce47180b9009e188c5cf8acd178a021c5c487b906960844173903f0de9021e1d58086811701cc03b80290172013c311808b003601dc00a80290172013c3118e21085603447a58a93151a2a5c77b8f7b1b7227ac52381e11cfa1a0434193cf1f3e412c2e680e90c02444450a896b0075022e5d0876d19cd02265498fbb26463a7a000c08900e601dc00a80290172013c311801b01d6497450d8a251ef632dc6da89eb12d2246c549919f0d0638849e488e7011631ec7868001030202ec2af87fd257606bc059935f1d4a1aec7f18b830a420a343c48e8481672e845178415164e4b0c40980be811700a405c804f0112497450d8db5002a01cc7bd8a931c424f241f088e70c4601dc8cf873502220cec7c78f9306960b9c05d847920164aea044c07300ee005401480b9009e188c5b58b7906a6022404587350f7a28444c38a291526368c7108f8f2792238c1a583e11bbe0b9c8a8900b0ded022655c8b7300ee2de40398b6b002a00a405c804f0c46006c5b48c7b010f0d4c3f58735263208c4508898310ee2614a1b8523132a28a452c8c931236286c28486bf24c2493c25e4077810e01cc01480fb010e02cc00a808900e600a405c804f170201dc7c74087810e0224059801500e600a405c804f0c46006c3d587b11f1e3aec50692a716e1021e0438028816700a40438029058600a4a1580290112407c17e80b9009e188c00d9007254e225a044c02901121ec403980fa811302cc01480b9009e022400a8139006a01dc4448e988273238c68c40778c4601dc28a91e0811302cc01480b90cd236048ba8089111220bc15e938d24e102ce01480b9016619a404480a9105e0c7418c94f324e102ce09c80290172013c31180150166238c4648889006a1dd428a8076816700a40438139002a01cc014801b00ba057c3d58891111e5d7446d93b7105a076c8c98ef7030210ac05d80b282bf329c799413980e600a43d880fa80ef22740af4073805201cc09c80770912232c1024077827201dc1ee807302ce222453d87c082cf00a474c8072827301cc014882300e600a409c87cd1a1600a409c847f267201cca5688e311865d6c54b8a4700ee00a44718035003601cc68480151d92124423f844905562f141fb8b8882732364014407780e600a403b813902bb4f9455f4139805201cc03b807b827201ec46c4139905a20bc6b3801e80f71f3429e95090cb901de0148073225601dc03d80b9113a368c6ed407b913e1f6c2f44077805244ac00d8015152e291c039802900ee0bf40ae407780362a5c52380151ca21c142f7870900522a4c03985fd0172013c3118f7b0c6a13dc6dc91df1f522dc428a87b116a651ea039c07b111601cc449807a80e700a403b8073225602e40278623027212240c0965f06aa4d047bd89870e6a4e4209cc02900ee0462039c02900e601ec338813908560c545e2413980ee01ec338807317ae2f740948015070600a405c804f0c46006c4518ef715262a347bd8db9233227ac31a915d0d76480c34085a10366041c056895680e700a405c804f1cfe3dec5498da3006a01cc09c415d9d6e32245e740e98eda3ea469c8fe31d5501ee03d889d005201dc89580150172013c311801b1bb603a40ae810b11462a3466b89eb0d02160c0b38449091223240c091372db9059e1cf80f502cd042e2158bcd02161f7439a83692775059e31188a31dee2a4c5468a97149e3dec6dc8ebf13d6291c68f8635239a493c8c786810d06213482584df0eda2fac6f981b11966168a0aec0e900ee00a40ae811881d300a403b912b00f60f741ed80e882bb00a403d80772256112424487cd091e060482282af122a12646bc411991a650743fb407b80ee00a4471811908fe0f5c03d857107462cbc4694119805201cc0c088e30172013c311889d02321edc44d83a707ba0f6c8f9920d04523c6a08cc0292cbe238c05c804f0c4635cc9ae8e7f0b0e)) (q (ReplayFast.packedGroup 6 0x2a345478a4f1ef63d144c68015003248d428387991eee18ec915916d0eda03b407291c30e6e08cc35584ff088e2e9c4d685f900e60c944234033806604ac027803700b24634095804f0c46006c00087dd00b62a4c7bd89b71e6218ec5ef874d0e4a35545e2405b80321f74095804f0c46006c00088a31c42016c2838bc50e4a2f7a02dc0770e4a2f1402d8bcc80ef2f7c605805b8f0e1cd47c283692f7d016601b80330256013c311801b00021c6c31d8f7b1526388444f8b6f0fba1c945bd4037806604ac02786230036016c0758507006e227c549836d0e6a00645bc40378036016c28380e501d603b401680330256013c31180010fba1fa43f3801916f60a545bc87250a9a1e1c5b7922b25f500ce00d800101c2024c03c804f0c4600cc51b8a93203644a478b889f0fb61f743f3889711f601dc63d897d06a6022c55c8b69052a08c44b5803701ca4c942a6858324de016201bc03706f9022e07580371d9a1d143a69436806f26cc4dd898519ea1d0c31d4033949e3dec4db8015006608c404580eb078618ec8e5838124c200dc2188618811708c400a8b710e361e84634863b196a13ec0464079803609940c083550842022c5498a4f136e01e455c8b7116d21c6c3d0823118d232d427d837f011b1fa43f38739088d01e604580791525022e132818102020004070809319a61904b2a87db11f61eac5dd407981d609940c0842106aa040400d800101c2024c7bd89b7160644c463d9335184e198451c89de80ef013c311801b1e2e38844518181082a1e2c2f64059a03625f41a98987130a260c43b8aa11496286c52e89c9265200cc6f68d9f04f61074765401b800219ac07080930036060403c827d11f61edc44d91ef145201640a183db20ba01dc095804f03324d6c8de8b7280ef000403c8059062601dc02740598f6e185c13e8fa3250a02ec02c86dd0dc2022c8b140798036060400080e1012601e47d1828280f30004070801b0302024c141801b03020d540008079113a0384335965f0126228c546898d152626dc547808d268e1dc4533807307ca1aac369408d83020d540708093243600f446186b10ff2418a03cc89d0002038400d8079012606048f78029153e0064080832722d501e600080e100363e8c014c1810506024a00dc001113a0fb4132801b018a02d424f8fa301be01e47d188ff0cd6277c3d8802880f30004070804f012614446d286231ef626dc00a80790d8e2dcc5c58ba10462466a03cc7dd113e2a34311808d00f22e2c7448b6881bf000405a8fa3113a038400d80c504ca013c0498ae7006a1ec419380de816b227400080e100360314132804f0c46024c05a87bd01ce368c5498a8d1ef626dc6dc898d13d603ec1f2805700320c9cb6a92390d021a242c18ed7040e1f440a282ac81f700040708093009e227407d819911864d1a07dc00101c2227421580fb0fca2dcc4618a2f174103ee00080e101261b1c71a8dbf14ce230c5b540e797da00d45bd8bcf15c638d205ac00101c2024c44e801b018a039c9a38835006a02d2073c001113a006c06280e701d202d669080b5179d03a600080e1012609940278623113a368c546898d13d603ec36392bf25921a0434184490ffa160c0ad87d1081a066c75640e780020384049889d00360314132804f006a368c546898d01ce03a407dcb8b26fa2f1a074c3dd0f620004132804f01c2024c95f92c908921ff472387c1014e08da073c6231b462a4c7bd8015151a263444e82630d8e02344368b82816b38842158a931ef626dc05a8e351aaa08c45c540b5816a3ada062c2650cd609f430b88fb01760314394873104022924b7b81a503924cf2062c66b04fa23ec3db889b018a099407086ff0942072c09089cb12c9031630b80a7040240fca16908481771edc30b81dd250a15142f38fce8037099402780010cd6006c13e861711f61edca29807721564a1402c86e124c6022e265801f0b7a372a03bc00111f6407c07080770cd61edc44d83a704fa20cc311854901261c040a1827301162f345ce8ac916de0d4c39a80eb214a261450884310866286c4d9895f138218ecbbc93210a12138414d806101ee25dc0f781328117188c710842b15262a645478f7b136e24ac039801516d6470c0758d551e8218ec7b284e10a02039a03bc66b0f6e23ec44d8f5707ae050a00dc89d000219ac070809300363e8c80f93471c422a3ca2980730da642f452d407386a6115c0da401b800219ac806889d00020384049801b268e20d45708b93114e043a00dc0010cd6514c132804f0c462274070809311fe00a43698353003600fc1d5807700e60f8c0458dd122fe103420882c121b1022e132804f0c46000407080930cae38c43588125003e2a7c23a82c7080d01ce47f866b01c2226c9fc80731c62007a03bc4151e1101ce9fc9569003e2c6c6f1402987ae11cc3c5839f073a10e40c18f2324ae09b200dc353181600d45bd8b9304621cd4693919a802b00c4016863a80271cd40094001803600a405c804f00e601dc000863f002a022c473862301762e9c56e8c0b179a0d4c6d192a70fba042c9be83a919c63b9407d8a93152e2f746ca8b9101ba03b40728b790e721cdc52789c3148e1d041198e0109fe111c0ed80e922cd02ee01480b9009e01cc03b8001002a022c47386230e6a02ec06287bd0cca) (q (ReplayFast.packedGroup 6 0x3c5f741dd801e19ea0e5c00f16f906fe0078c0c837b003c3df41bb801e1f1a0d9c00f0f89067e0078c1e829f39e410e4111a02a0c2c16c40cba13218a40658fe3135227bc341401980321dd2000c1a50fda237400088131942053c13b4001902623a44688a1f00022e6447481111026565c05c819f1799068639b87390bbd067e0078001102623a45cc81112b2e02e46068ba7076a003c0008883181902e605c8f3303ae4ae45ab831926c61a3427992708003003c2248b99102623a49c181110172013c3ac81b32372124c000861703422eac0ca8bef17a22efc31487351422067c4e08e53037a2df20d0c78502222e640d991b903422e6ca3f8bb08343204c08888e917324e0c0d081bb17410686409811111d22e6422481b32372124c00093830172013c31486170eb206fc1ad947f0e6a28444e081a10cda072cb4b8c8d170d072e3dd90c8837f185c5ce8881037e387c0dec7bb00ae19b49d54001a70600020ddd47f178d000600780b9009e00040948701036a06ec7368ae5032a2fbc5f08bd1177e3064314878708361cd437c819d142226144c3824f049a041408189e31496274c4ec83f907f605840de8975052a07b416784aa837b267c17d920509f506ee0078e6d175506d600795828003387c0dd81b5000106ee007862907762fba0dac00f0e6a0eec0ca8bef27862df20d9c813269d06c60078bef27d22f820d5c00f0172013c5f786290f461a0207dc0fb0fa5069e29d8536834b003c43d41a1801e0eec5e8419d86b6497a0ccc27505a902ee05d814483271fac39a8173142226a4a1b810514b227bc2848187112a1a0208cc47f0232234c0c9839d063e2afa0c9c8cf2c8e2afa0c5c0b9009d05760f3884e80f7057403d41838a2a366a0c0c6c11d5105e623687d882e718a4795864682db0d540b189872a1505a60c08bbe8127024c60d41679ffa1f5c3e992090bca086a0afd14b0529054620a949d096a16740f38294821712a41ac810a8293045c88a865d0a763eac88383a5092e05241cc817923110536298801e827303d405b40c5a5061f4203cc359061d013e0278bfb00f237345e440bba70e2afa03cc0bb17ee013c5fd813900f20f145c6826110fe4fcc64790b12922031209cc04f02722fea0a2c8e11e65050e1309047191e4fca09cceb9174504ce21d88e108f2157c46892bb03a22332096c8e102574cdc7b18674824b157496b412180a20cb4498407d85b201f42ab411191d20682087c2312499042e3168a1082032404812890c81f71f44010c2c70582008400f858d0b2a219a074c8f919ee348c26881fd0299039e47c88b70e5e07f462840e388ea4352070d0471cd654247a140df8c224bc2062d03b17b1030e1a5840e8177013c6928bfa816b41ec16d406d882e0d544f289e3136e27441bd83f92b320c140de80c3031a01b2046c9ab0669022e194805c80f3013c4418bfa80ef0b1c00f405d812e11c2000c00105e9016e39a87ff0f362a845518a4f132e3afc7a28753051e2a2442284f7009a3f52000c87d00022d7a023c5090a0229343538cb3088d01066899748806f3d7440c8d190ef2179c3e6402f849e114c1c7402b805600bc14740358cc607fc020400f8002003a019c097136100a61ef9040803711849e14019840618ca00ac0831d69000600d8001006619bc00a805d003223ec0148037006a1eac44d83dd00b61ddc3ba8047062e399427987d880b700644088034808f1ddc3ba826b004a399201ac001003600cc00a805d003200a401b88fb106619bc44e80e101260404027803507ba226c01f8047256602a43078059204607ec0ac81a90e6501663e9941b10d5011e01f86ff003e011c0fd881720465164b5387d2808f0564a508731149206a4b76403f83ea044c0ab403791f619bc57381ff07c6055c01b803f2eba075426b886108bd00fe1f181ff11f623c476240378cde07fc1f1815725fe23ec053860f1d8a117c39985e30bce5acc0d484f5110a5ba2014c001003223ec419801b002a017401980e101260f9c0148101009e00dc08b803507c64bfc01f801f0c1e1b74adb403f83fe045c1a1840f09ae393c0d3826f06320894011c02325ad00de0148101009e000401983e7003220cc00d801500ba19bc07080930cae1b7471b8dd9006b188c6f6889d03be088439a850701c648ac9a04029800200cc1f3801911f6006c00a805d0cde22743d58da9103a2b9c44d911b067a007c3bb83a7008e37dc23586570e321f6c0a880dd140a295c0c04019800200cc337801900520f9c01b801f006a224489f82bd104e381c4a29270806b0004019802907ce006401b8035003d00de36e8722806b00040708093002a006441380351c8e46da01ac89d0002006c0198015003200a401a803700ba19bc070975d0e7a2bdca9a8495093653cc132831924e100d602e866f11fe07fc9a492ff1042055c7fc86dd0ca6007cab8803503462d5c3bf403591fe19bc20981aa805300dc01980350036005402e80010cde038401480e91d8a23fc0ff83e32eba065c3a44037803200cc01a801b002a0174000866f01c2024c1ee86ab236e03a4a4d84730baa4bfc1338439127900660198035002a006c44e800101c2024c01f8f952469005600080330cde006c44e80e1012609cc095883107ca013c01a862303861f7444f8a93152a) (ReplayFast.packedGroup 6 0x26147f4847b8e6a06fa238c18b050a06fc39a8d02835b015c0ff88ed0cda0bcc46a83852f66055a057c2bd00ae10e40da83a7035a19b41c280af04890e160ff88f918a2000c01488b11c060cfc0058156835b11ec0da82bd086a10e417a81ad03e21f6c1d38c5100061fd41c283a308e10e16103854906a6081431186b7090206fc01e81df070a018c02389f10b522842240c7350ffe43b2238c1f900ae07c407784810cce11c40ac93e70923194c1d4448182d2081c10281df053218846a8814b204e2a8455187b51b723d1498285510d7e0c8c0818847107e10b42fa880705d911ee15e843903e20d2401e847b0901123e0fc848b874603ba240c2bd069200f40ef820705ea10d41a9838519ca284439f8e7c88f718840ef438594522a7c03283850aa106b61038245007a077c14c81f103de070c2a487db035a475c4388a29153e351c80b806527720b6c1c289f721ba19320d6c1ef06a61f6c9e040af807a015c0ff866d1fae4edcbae81d5015e4b84ba997b2815f1ed4396872b015e1844ba987fa81df05dc8bf81ad01de0d7c02743198d4a23e421083190b7202121f0c3e1003d11d608a84718cce4122237c5b90c350bce1a282f327c511ae221802888cb05dc1d440338d861b0445d88452c6e4a1c019832488bf0d6c1704101920233dc221843b000a3e9c30a95ad29ce499c080415782ae43cc3964435886a0be481d81f4832f04540f9975d032e0e540ec4447a5ee4122011c885004511163339049022a015c42b8b17003e0d146b28531010a16d42bf443583ea10d421cced91ced056633381591ff2013c70b92770af110de1b487d0886b06d415e81f52c3e0c7c1d387bb00ae0d2c21a9304863f279c3dd834b063e2c5c40d8290886b015c3dd8f3f0c1a0a445d38d2503e910ae3dd834b015218346b18b16884323e43528732883b18dc31e862309ee062c2bc913d05e9092e1258a88883705dc02743c5878a0332207d49d081903460b080d10c69101e1b682e0880b4bcc1b643fdacf24e3c1cf434d81e20ea21a0d237217a534439642eb8c2e21ac43282eb0f760d3209fc8f50c2e539c1a090bb10d60c7c09f434191ea185ca738341062204fe30b88f5074a0e74108813f25d50fee1b5838101090fde1308aba87e7183c1c6872e87d719741f58654875b0eb40e543eb8cc603d40e583ad07210fa68c083a887cf081c6448202824b445432b8c4d02490f9643a86b7259622f2068c0d114350f8e108839c87c305f420643dd81d60efc8aa8ecd23960a543a6845d0c71050610381cb04fa03d40a043db840a0bb402f829b0456479a1ebc39506ca007a1e7c207040609e457d81cb19ba083a161c1f508c20fb410182c320a106160e88184879707d40da8ede879313a415041e183ce078438f43c7836a088c80e820e85a71484280917284d714c432e40b99046237ca7f80b91d310096236826b0fa61f6401287f30bc60eaa056c5a503c21c0c17680ad0d01092e29289f513f20cb412582d284cf099c5d943c1907e169c42243bb85fa007a19ec38d06730da4170421b8cda015c2bc86110c1609fca4e821a834321c40d040998d7a0cf2023c6c7013100c60188046864b0c9419c40fb920a03ea01bc8dd006d0ee633e86fe876f19f435643b58cfa1aa21d5c67d0b35061633e8184809f1a5402743a98d22013a078c0f1009d0e8e350804e87431a2c027417182e2013a0bbc177009d05f60be804e87331a7c02743958dd6013a1c7c6db009d0e3636b804e87171b5402743818d3a013a1b6c69b009d0dae34c804e86d3165c02743658dce013a1afc599009d0d6e2c8804e869320cc0cf41a190e6068209dc6c702750d0e3c190a0867b1ffc2c040998c520262116c6bd24f500ae015822c866b176467540af898a02ba197c7a125250cae018868680931ed4024412f8c4604ba193c90110950c763138b468633020474b431787aa3cda18ac08311e500b6016844685231ed4148431380621862186c47b282d0c1e2d7876485fb197ca29402185920082105c20b03e10be6b7181e285eb565404941c9839212e2066c0cd041d0b9e1b593a8813b015c336803f04c2015c04e42d5a12a06d41d383c1078e2dbc6928bcd05aa2f3c485805718810b560da90950782349416a42e18d1e013a04ec7b51a2e02749e28f4c85bf1a5c02742d59f662f3204ec26118ca02749ac8fc484bb48dc005825d022e0f641d0421383e2081c0df8b2b03c5046e04981bf0ffe08140a58ec90c4a11944d689f50a4a171c83f40c99f2606d40b48207040607d47de841702363b1c54f8aa713a224ac11c83f9095e12b406482cf04260be2166c1f1012606fc5af84611ea90b0e20b95f8808347c47fb400f801e010215ec00f0f3d0aae007885c8533003c3d1428d801e1e92142c00f06190a0600783ca832b003c0ca427d801e42d202fc00f00bd09ee00785048297003c0a54277801e3aca13ac00f109109c600783b884df003c374426d801e5c7a132c00f22b1098e00794c0848f003cb4e4245801e55aa11cc00f2b3508de007959e845f003c5ad4225801e0a62111c00f246508860078e14843f003c3394211801e0faa107c00f1729081e0078c04840b003c5724203801e2f42100c00f121107ee00783e883eb003c5d541f1801e304a0f7c00f1831078e0078be083bf))))) (q (q (q (ReplayFast.packedGroup 6 0x5a40f582bb003e07cc45584d883d70b5c0f185fd086a0d4c01182bd036a0c54a3c82270ffa09bc1388c4b1f6a2a8454f8a4f1ef64b34899863c839b0b04aed80e30742416a0dec6b70c463b245218a41147e3dec4f8898d0c6a1a0445e83190a0613e42e8909a82430b5c3808007050a0bd40cd8023016610d415e81b5074e00cc17c81210c3e22dc67b835b009e0b842e081d12aed0486380803302d2118445682f9037a09c409041bd867e209c50396092c46133c1ad81f90109048600f81f3021a0ea435883d703aa23040ef821f154218840a98f7b0f5104360e88171039e0b84ba9827a806710ec1998017104a038c1f04007850a0bd40cd82d703c607c40da81bf000e23e410385fd0ffe1e3416b8205016604a421a82bd04e606d424f81cd021a290c5508ec9006622fa086c7ff0f1a17f40e6963716563dec4ff8ebf037a47344ed80ed021a44bc27e81210ab507362fe87ff0f1a29c453b8f7b1d7e06f452391cd01da3b2438786c306e625e40f541bd9d7e3dec3ff878d239a18dc43890fb0d860dba0b0d12f0c7904360c38592800f0b5c0df828505ea066c0f18435004602cc0da8007082a33dc220843b02d211840868fa703e206fc3ff81e302c216b4303968282c307fc39784210d62198c462885903bd04362ce81f10ffe1e3410282070bfa45045508a9f15463afc4e88f451f8258dc0ad816107320d6c0274007850a0bd416b81f1037e1ffc0f1878d040a10d4086816922822a8454f8a4f1d7e09c465989db000d043616b81f103c606d415e80b30046066c17882070bfa0a1417a81bf0ffe1e341d381bd04e20e5c071927307ea0b2454382a5021a0c8c02681cd04250e5e0f881e3040e17f426984d103b60c8c3878a7304250a160cd82d7050a0e5c0df4285836a238416b8284872f062c16b81e30c461c9c21a437393b60dbc39d830e86df276c3b18761049e1a8a0b0c78d02c605840b2829b054205d44ed830f0e7614643b04333802e24143e8836906be0d6c071801f293e0042192c80709750c6649d9017097622f217cc825086d0bce13d87d085230a44053842a85e323e49f188b7068a1a9216bc3af08690ace3e8824304f70d6c042425397721f420d5c17d256603ea074d4510841008e05982bd036a0e9c011834b01d206ac81d82f88357094c0da82bd0166008c0d581ef0fb609ea156c46708d2100213dc89f1526293c7bd86350c7a21c41b9875484a70e9c15e80b3004606d41a580e904e106ae1a5800511ee11aa074c0570f764c1417882ac816710d4b0f83ac804703a431f81ab05ea008c13a843903c607c409487db057a09cc0da80b310e2094c13182070bfa09c43128f610e9e1ffc4028a530566390c2ad852900a227cc497426383fe198c16b42538046066e21c819b03c502ce011843903c607c405984390046078c0f881b5057a10d40d582f501d209ec10385fd04ea04a43ed827304c6094c4fe8a6f153e397480b880505b224bc138940284a710e4011827503c61f6c138825284f707fc331827b05af1fd418c427b83c607c47ba81ee84a72934672930922d9070e28d81b122ba2b1c358891305c106c6082810300bd03a60da843903560bd424f82bd04e610d401181df036209d40f1835303e208143ed826304f603a423486d11f7204145508aa3149e26dc4e18db91d7e3d141cb8a6b05e61ffc129898b1312070c4d588470666066416b875106fe480c21642f3836a0af421a843903e2008c0f1827503560bd424f82730362098c3ed8a3d107a094c0e1898a84f717cc4028f051a8d098e3ed880712762a8c7a28e5d107e081c19188f900064f8a074c1b5087206ac17a849f057a09cc21a802303be06c413a835303e21f6c1d382d905da26ac0e180e90c42260c4c38c931e8a2a843a8884704660c92074c12904e60b64497805105b6245c17681df04ea078c102849f10e210b49468c510fe6040c0c483b304c603a4138844914060e5a131c1df040e0a6433c870c838706d421c802304ea078c21a835303e208143ed82bd0bfa17e410381ff11f20bcc18c827b04e247942168c5101ca06240c88233053506c613a81e306a607c410287db03de070c0d8898d18aa36d47dc8d4712760b6416d82ed1356245c131836f045608cc4508253064a2a4c7e68431130e18ac316805e886321c42168103072e22ec323426383e2351c16c89ab05da07bc13a81e3040a1f6c1388e5f0eae10c42198a4d064a0a6c53785f9108d06c65258a8d11420dbc8b641ad8d8e18a40f781f1113e3bf49dd9169151a1ff440388050e6e160c4c68b071f72167444a41ab8872008c3ed81b5035606b466a81ef03c607c41038299251106b60da88e10356008c21c87db050a06c40df41ab804610e40f181b5025a066e0f880b3a54e07ba057c62922ba18dc07a89fa804710e41d381b5057a02bc0d6818b086a0d4c0f8802311c23144001828503f2134c31181bf04c604b42e181df0532064a011c439074e06d415e80af035a152421a835303e208143ed81ef0336368c5498a8d1ef636e44f584710046199c0ef81ab053202cc9e0447186a607bc0c5820708e2368c5468057040a13340f992830906004e01e8013037d120e4f5818b03be06ac3148583130a1cd455b81bf0f6a4c12011c18b00ae40c4824802303be4edc314848303aa) (ReplayFast.packedGroup 6 0x8c059801385220c7c53c89e6800f10d416b820501660af40da83a703e2001c01481ef0092024c0c58035040e004c041408983e611d2041c029074e06d415e80b3000e0b5c0248093006a081c0c581ef03e20814094849f03be0a6404192f306e2228c77b8a8f03b628a40574083943633947bd8db51482022201ac18b00ae07fc33688ed206200d40ab93b703520edc3728611288900d633681ff206200d40d481928093012416b802903de07c445c8007040a02cc21a82bd04e606d41d382450fba00f444f81df05322a3436386cf0da207fc3368fd7131a40c407a893b01ba0bb416d89170262227c54989c3136e3dec54683530c424eec31d842d251a1d1c4a0942706fe063c0b5404985ae00a445c800701660af4024803d0489012616b802903de07c43ee82d703be00a40f781f1086a0d4c01181b5113e3bf454687fd0ffe26340df8ff702d206b4199402981660af4003805705ae07c421a8353004606d41d3889d014a081c0418cf7005222dc47082f50092046c0ef8621024204340e8814b01de0214ba982c1024b49cc071410d814a081c02b87b5026e00cc0f98169021a11840278f1d0a2a25ea090c3a70606011c0df8009026e2a840f98f7b015d046e02481f1007a06fc0ea866700ae046c0fc81c1209205647fc84908237199c01e8057010a064c1a284c103360afc09e87d702aa0d7c96b4049840e015c35886b705320b841d48667032e0da47fc8125003e07047fe87108053020c0da82bd0166008c00383a70052012417a402999ee02940c588e1076a00a403f81f903520cfc5b184d320623fd400f84790cce049c1659272809306d404182d7057a02cc0118007014a015c0f8843506a60e9c08d83a3010a0d14024803d0cce064c0cd81db062a08d409086b10249048615e80830746021401181b5074e02cc0038057068a012401e819b062a089c16b81bf03e21ffc1a48667032e02941038121117a25b455085ef149e3dec75f91330839048601181b511720b5c0a5812124e6007a024c1b5057a020c1d18085068a22e467b80b30046001c052805705ae0e9c0ef82990c420afc024814b0336051e93981cc82430e8c04280a90399012602b87b504be0be4b6c801f009237fa08dc2070d6e188c1da848103f206a40df8ff5007a03d40ef8047231d020e05982d7000e0af408d803d03be06d401180a505321ed40a388e105ea020c02b8435074e4c142668121008e02bc63a80088243020c019835b0241046e0a981b5028e238417a82d7057a02cc0118007014a081c08d86b10d6e117a08dc2d7037e054c0da814711c20bd405982bd000e015c0f8843506a6008c1d381850f0207540e9811b0a1616bc2b781df03a218849db904902964e8ca1241d58c4612020e9c8e106b6549a0e8c1b511c20b5c15e83a7098213340cd92f90c42052a08dc1bf11c202040528207113a015c0f88273093e18fc0c984c1099a066c97c81691fee11841668aa3154a51b47a28a47049e093408d419b87ea5ca209ecff9027a103432c81690a2a0b320c9c66700ae111a0c2c185036a051c47082f505ae07c40df87ff0106020415e80b3000e015c1d38349260a1cd425f84c9099a11140ef86211eb2052c28a840d1fc2546c078418585ae06fc0da814711c20bd40418081057a02cc003805703e210d41a983a7260a120426484cd0c5211140ef41539156051e16b81b5057a02cc0118007014a081c02b8435074e051c2db85bb02a61ed401e825f0af6268c0ef82990a2a007c75281f301ba3fd40e9869309a6051421d82f502d2118478e4153828e0e6431182d7036a0af40598023000e02940f8843506a606fc0a9812d03be0a6498c85230325054e16b81bf036a0af40598023000e029410381f1086a0d4c17a86b70901051e0da8023116e10ec0418081057a02cc0038057074e051c2d781530b961f5ca3483f5110a0aa4151856f098e40c20a9c2bd0166008c0a94147828e0b5c0da8023057a02cc00380a500ae17042c181850f6a00f42bd81df053214543108fa9145227c4340835a830b008c0a385c105ae06d445b843b02d20af40598007014a06fc2c1820706b6188c39a91bb13de1a0435b8299025a024a0a3c1b5057a02cc0118007014a49dc302818503e6051a0c2c007036a0af40598023014a49dc04183a7030a22dc21d80830102015c2e587d728d20fd44428573055106160da82bd0166008c00380a524ee22dc21d815380ae0e9c3da81218b961f5c73082a8814b23e41788fa725e2184467b400785ae008c05982bd036a066c14280070242081c1788cf708760294183850e814b0bd416b81b5057a02cc01182f1087605a40e881530cc6077c36381ff11f23e9c67b843508c210541a983a704e2029439785ad28a21f5c3fe82af2bf22312052c6630c4607fc47c82f11f4e33dc21d844108861c540c285c10bc6163c1dc80a503ae075426b81eb0596036ca3c80dd0ffa18e463a88c483d72214b18886282a702cc01181b503fe23e415e82f11f4e33dc21d844108860e9c39684210b5a181cb119469003e22140ea815283a306d415e80b300460bc421d844119ee3e9c00ec2f906b651a402782e103a20072090c28505ea0b5c0f880070336078c21a81bd024206d415e843505ae078c0de83a3073202141a28cf7004602cc1d382f9039a)) (q (ReplayFast.packedGroup 6 0x353412c8bb5016a02f2024c0a304e209d40f8809303c6080c10281df0c420124224824708b6114422c8169014206fc3ff8735147a29645268ce524422842050c62104ea043436382b105b2027c0ac92c90ffa1f4487a80a100310566550812f149e3dec0908716813f31446378fe1081a102c0b7809f0f960b1c00f85390eea02861128fc50375012605181e303be09c40f88093009206fc3ff8ed31479012605181e3012607c413a827103be02840b4823700d201240f1809303be02840b483550c4250dc0f1809303be02840ac404984060e9c1df81b51a2e3f1402481ca82b305a4101841706aa078c0ef809324b2072c0ac826107b2345c024839c82b3188415881f502a6286c73e41538e6e1ce40b4898d18aa17c412c82db0362245c946942681431884102810d257e1b1c0508aa1025e145c5278f7b1b72470c31c812124060bec38b410d86da0432093c95505b2114c08340ef871603ba086c12720c203bc080838f0219047e413882507fa007c1348211023e38ea093c827104a054c09341578ad21b7c41f41558dbe174a0a9c38f003d04f62e985690fc201c6038884481df0db4093906101dd049e4138825024b007c0be83a882271b7c08941218c4642b2089c5ff0ad2211a086c38d087e05dc457410198a20bca07ec38b01df0db4203835b06be5274042834d02ee45fa06ec38b080d036e07e81ca80f30d5c03c40d5837e1cd420b8355040e08140ef82990c5228444d4898313c629644f78c9322b6030c8b08cb3072603543ef86df05360b640ba85231b15035639a89a913de28445378a5923ca200442385690b421a02061c44d124902ce39b82e881374d8c411825b03761dd2017c187193600ba048c7090e0a21342fd81e08107062c1d38009077a08bc59940818fbe395203ec177081901ae2c787d080cb0d6c0d5804e8093044c04d40458e0a1acc35b8bf2808307d40b48195281900d60e581f5016649d2011c2210fa5004e3fe81f10ffe0ccc0df4007857a06d4003834b004602cc020801305ae00a401a82990012062c17a81df000e10d40f180490ffa20440df88bd0a3e2a846dc8ebf008a192a024c00705ae008c15e81b500d600d4004818b05ae06d4003800d03de078c00980290532081c17a81df040a008c0598435057a147c024878101de01f45218a9315423eec89482ad00c901f66dc8ebf054e192a009c007004602cc15e81b50026001c16b8023057a06d439a822100d7094c0df4035801200a416b81df000e10d41a9802301660af40da83a7219a030c01a83fb07020b943108271286e0884636403585ae06d400383a7057a02cc06181ff0012062c51a810103de00d4a4f816923de296451489fd004643340f189010e020bd401481df106604a421a827300d62c7ca2681bf0f02147c6c2873506120e1c1bb807d0da2192a035c2d7036a001c1d382bd0166030c0ff8009031628d408081ef006a527c0b491ef153e56b422482f50ffa0c84462801f0d62073c1d44045870e1daa01ac90106d654c41f980e280130b5c0da8007001200340f74009805206d4003843505ae02cc094849f00020bd401a8169008a0022020c2910f76279c58b8257036d002610381df0d8e18a410280411b721afc0048a9f154a2a3c8eb8a47203644a43f39164808b001c01180b3057a06d41d380c3146a100c09240419542077c3638207202e011201ac2d70052077c21a800700020bd436380408053001c0008029057a06d4003834b086a0b5c1a9802301660e9c17a800d03de00d40df806b018628d420a8449010255b430a860f293e05a48f789c10106046c1c5854107d5020e0f187870e6a05a48f78a5906ee2704224863f06a60814094808301aa274c4c380db0122202c1b740db8c5e18fc09480db035e515c00f40db85120b6ca138959021103560b491ef14b20ddc4e0820504725b740b182af06de1f5440583ab05b6136c4ac82890212509a041c63102ca2752040c663146a030c1a592b3102a068c370847701aa196cadb953105de23bc42882a480d70b5c1d381b5057a02cc0118007005200d40df800d03de0bd40f1834b040a10d4103808100921e0439a818101de01ac041810d01b6405c176829b22521fa41198df481b7008c08d82d7036a001c00681ef005202cc5508a9f1ef647bc0b4890525ae03c406d80dd04e218f208dc35f0fa10436233880b049e2522041d01b151a26340418467128d020e80d8a8d131a405c39a8a93149e06240c082ed196a268490282b302d21184822406b8e6a06040f78353040a1adc90b808300d610cc80d827715262a344058987131a18c4317901700be0bb4144822b1296268415b40838d6e1cd4077818101062a4c5509129202e0c2c38f40838e6a03bc52780830fd208cc3a8408386a61cd44c39217056a0a8404189a709d2202c15b822b049a2542077d327186e2762041c6b7233a22f40418aa080930d2c024886881073afc39a87870fce261c4ed83c88103003410381ef0ffa4acc40a96db03e604540b480e3099e105404081d902fa1adc13b40818d6209da024c00d03de0d2c84e80490102182404181692db61ff483640838696038c83692b310aa0a5a024d09d1fba21543e8403586961ebc01a8dd320e243947a840358f5e0d2c51a944d064e20740d186e126c100a615e81b5000e) (ReplayFast.packedGroup 6 0x276280863a812f14d486780e080e3197c3c0819f0a6a446a035c0fd0fea027a024c2d902aa01bc024403f807e08ea02ac329113210a4038403f801200fc02d820303be05a4310805500d60e9c00382371e8e2a7c04a81bf0e6a434a04ac7b50e3901ae02d81f1040600fc0b480551e8e2a9c49581df0c4200242a48701012a08dc0358417018501ae1c181f104063d1c553892b15423afc54f81df0c420814139806b033e06fc39a83f129960304508406b9b723dec527820308a2077c31081f1040a1ed41308d590ef6072c06d85151f52192436780f905da0b64216806b012d025610181691e8e2a9c4958aa31e8a2a844e1899708a208140ca81f50eb6261c9188e87042e1cd439b8103085a24c44bb8053012a0ba43cd83311d061d141474095865253dc976829c80ab016c0ef81f1007e00243fe87ff100a201c0df80551542047c0ef862101e6270c0ca81f5130e48c439c809c80ab07c43ff81bf0ffa002408f81f1100e201410185f105b225d416d893302d20c9422887ff0ffa188410280090a921c0407d81f5016a02544f0879b107212cc976841900aa07b4284831d085a0ffa07dc1bf001203ce5aa8236812b07c44038805040617c416c8325012a09cc11b40b583ea06540b48c550f2a2614918809d8e6e06c204ac16908a2188410280951496286c4f080978c424b9c36f84190a121d3c31c80e5085902560fa819502a6261202dc00928ee21fc1558797013900fe00485490e0203c4102820303e2077c3108097007e2a8454f8aa3154e293c4e18ebf1e8a24ac04a819f037e1cd46c583f1299647ac28a823f0afa07d40798159016a3b8c132813d06b219b4196898b04a20cc4118805a81e7080c1d383bf0446072c1078057043609fc27b8e170e9e1f6c3eb40b5840607c42a487010169036e0ef862101b502d61028ebf03be06fc39a91eb02b2532c4e1857d07e2293c65986211dc603ec132845b06b20cb44c58251066203ca04ac0f103be025c01f8aa1131a2a7c310820300121c040868ee3022604f404a82ab00d63564439873f048e02d204ac20303be188454f8ee3022604f409486c70eb22a844e1899703e21524085809501660e0c6ac820f066208c4926828f04aa014c49a8990827b077c3638aa11b7226dc7bd81cb158e04bc0758d2d01f23d9418940b38c42080c102824703ea372498e860324d6040c059411384060efc0da82230226072a085caa712562a8c7a28aa11b72270c0ef81f1040608142a4810b08b64d4469d81f503963564107833115364bb409e410b8a92081410181f103be1b1c085415988b20ca4976883f027b1f84038410b95463d145508f7b024204bc09e403f8c4207c4101820500124b24086819f037e1cd408583a7077e06d411181cb041e19b402b803f02b2170c36791eb0a4609b400f8a5f0a9627b45db415980124b241d381b5021a067c1b6815914b2362c1f88515047e086c70b840708360e34628968282b34ac4964825901f5042e10292c9021a042c0df4071878201c20aac2ed05b20a6c36f85092741042e39a92b12592188412c8d4705b20b6c07d8a5914de532c03c8985143626cc8aa815481f70bb450482db0e6a18845268ee31422042c03c850115de13b204bc0f103be18840f88203040a0fb400487010ffa1ffc4028807037e04343638097154226dc8e1811f01f60aac3cd806b16aa21cc39b874103ea3b1c93082e8823f06d41118b55041d03ee0ef86211542470c553892b1b72270c4cb8a4f03e21ffc0df88070ffa080c2a480fb08b64d4469d81f516aa083c19882311db64bb4926802b1312095207dcaa31e8a2a7c4f88aa11ef6077c36381f10c42080c1028549025e03ea089cd59041d03ee4038805064a0b6409880490a121a0c01d863a812f1b1c0df862103e2080c2a48bb5257e36fc0bf809705b211241238991125e2d54155820f066208c41de80fb132a44049268053047e04a41f140fb840a29346838ee324c210b4638805e81e721141e084b681e30b54441409d813a220a077c5350efa0386005921a81830d841b182e6813b2f3c1d3820b079a02745bd40a1805a0df2039c5350cbe486c66887b50dc2002c89f86590efa594c08e831b15ee104a035c62104063dec4db898706a607d46ac81cb01d60efc696874b0655012650a81128013028c0f8809303c6080c102827504e201240048449048e116c228845902d2408407e806b037e1ffc31197bf0e6a0d5c1ac86a31b1629645268ce52441002602480a304e209d40f8809303c6080c00481bf0ffe02841b6838b0752056c8a2816900e6027a050c7350ffe188c45f922b1541027e1b680dd01fa0e2c1d4833906be10f4160817d003e03c420583212bed01ce3ff87db274233e452540098092028c13881f10126078c1018759013e05a41aa841700e6002411b4073882e0d541b6838b0752056cacc89d313a226dc57d8771041e072c331825d00e607d2004c623001209740e580eb077e288a04fc7590092028c13881f103c6080c077800900d7028404f811f002e241407d800b081a0524a4e843f01e601ac68a40a1890a09b4412853d01c10026311809303ea00241a9943706a6188c39c8737016a263462a80a11a9a09645da8dc9239e030402f40b58e6e1ce43118a1b13c226cc31c8121269600b2050c98d18aa))) (q (q (ReplayFast.packedGroup 6 0x436c0d7862113a2081402d804f02d256648698fe303721cdc1a8404fa1b620940be826d009d016e10281f5000e0d4c935934b03410026078820305020024224845100b605a2004c00501e21d64004801500da2a9c4958aa103e2081c101828100e60ca425684b3082a105c0ed81e902d2072c830848b020100560368aa113fe258c07881f1000a081c10186b10532050402490db0029012608a8c4d0cba235c0f14015800a03c410382810d6e0a6400a806d154e24ac54f89d1154226dc3ac82030012002c257816900920d5420b959907964d2c1bc83f901ca113a036c03f050201b445e404f881a104ca4e87cf0732013a036c03f0502005445f405598a2527404f8084802b0014078820705021adc14c86b10406091c228801502d101260b482790396337411b40458c46081c35b8a9f13e21a044938aa11ef639fc5528a471b722a8c10281df025e04843e1804520261c2431a884d1fc615a475580ad1d9e261c22c8218807f03c40f8800504060a043fe87ff100a201c0df8009007e01545508a9f1ef627c40248449048e114422d845702d2016c0368e7f24ba078c8ca81ca80933dec002828101e206fc0f8820700e601243118e7f24ba1a040f181cb0b0614d47ed8e3d232a05e2024c0f1000a0a04024800b019101ce4e18997037e080c0ef86211e3a470c28a80b30efe08fc087822e801306fc0f882070406001c0898223077e00240f18271041e08bc0e585fd0efe337428a81df0532273c7d44055800a0a040788203007e03c40f8800505021ffc0df8807100a1ff410382031b7e07d402a844908a2116c0b4805b00da188c49181cb232a11540f1406d840e077c3108923008e0b8c283813a80b74184080843f00f901564608280809303c40f88005040e080c102800b02d209e41e781cb136e46542d981e2807f07c43ff81bf100e20143fe8207040a0a6435b86c31176002c19282d902d208dc497841704f201a40368051095a072c2578419107220ec41b803d0a12078c03a89fd0ab500a6069924e802b002c0a48827104a4e3c13e400ba0c204041d1843f02ee0ea4ba383d680131e046c382aa800b002447a8055013a080c04987ed005206fc39a800502d20d5420b800b002a188c1148877041e246c12e8771039500561b680bd01ba0e2c45b865f1c460ea4aaf865c801705a420b835508a206fc39a87ed11ea077c132862113a62a84869822907f228a410782af00b601cc02440058012027404980290fda0154a8180b7007e23d445b949d0c2a00140059237002a1cbca6881c92522071c9ee839f052621ba05bc0090fda02da01fc1df0fda540c01f8029037e080c47a88b7082a527430a80c105d61ff495981af018619b451d40c38c461cd40e58dbd039603ac1df81df0d8e08141ac8357027a231422c84a91d490306363871303c50166119858a8053080c4088029078e05a4228835500b102f61b6838b068222da05bc6a5116a027e1608166813b4b04004805511ea3ecca9e852a812f117414a40058cbe42f447a861705fa007c24280970e6604fc00288b31fb1025e35288b5057101ae311924e802b06cc00a4055801200c4049824703ea0d4c00387ed040623d402c81bf0e6a01ac0b48417001e083c02a86232376261c43b8e67033a42940b689ed13a62a8448d824f04720fe402d8f8702ca04249028cbf12b501560b481f506a61fb402a826513a60fe402482af00e70e3c67e406b8e6a0d4c3f6820511ea00fca818623130e21dc50889851542246c4e48a291496286c6468391041e03d402d81df001635bc32b81e304e2198c3c391f70ea604840e582dd07b9016e3638e25118a078c3fe86170f76219202cc7ed040623d440880290fa605a41578bbd082e0fe43c087ad0f5e274c138820f04624e4a02ac8f506da0e2c06e83a92de6388c04f865d0cc63742024c7ed11ea0db445b83e9024500fe3f688f506da01941ba4031800e220a014c8110fda23d400b82430d4a22dca4e861520d61ebc02c4009807e016c004802904060efc11181cb04ba083a014c009005200fa004c05b03e2024c1018009007e197c0398097037e1ffc39a803102d23d1c5508a9f1d7e2a2428a809f0c46434a018c097037e1cd40f8820500e2152438083ed00d6188c0188987090226145388aa10d961b3452589b304b2455402440318e6a1ffc1c1870106ae01540bd8031046233ca02ac35906ae188c1c182050e02083c12e81cb01d601541f88a5914ba33945518bb519be096404e805e80ab0d5c31187ff016e2a8454f8aa3154e293c7bd8ebf13e23d144958cb3151202d431d805512221b341a140b7976a337c12c891080e7016c0f880930406002401f865f048e07d40398169032a02f40df873522822a844e18ebf130e02dc544862301ea14541c5865a817b06540b4809303ea02f445f875b154208fc4e18139018102f63fe80ef046d01ce02d81f5048e07c40498009007e01c40358623018622fc5508073026a06fa039c05b048e024c01f806b001201c40f881f5018622fc553892b1542270c4db8623040608143808073041e08c4301835322aa02f48cd86cb0d9a0ec2061c09304061ff43ff81bf00e63f6c107823f066208c466d80bc816b1b2c2e68680813f0e2c32a4097812e02d404f40c19aba3f6c05ac8270015027e04b94e91ab9) (ReplayFast.packedGroup 6 0x48640258021018900460df8623040a07d40038353005e00ec0088a410f86213416c8023052a05546778120804732cc66180288023188c1a9803b005e1cd41028a4d19ca0cd43578cb3239a18d420b86df062613844cf824d2619003e00280f1002e081c10187590022020c0038223077e03340e580371ab2003a008c005002e03c4000818b040e080c0f8801112c226544e089e314522904537802300f6077c14c933125ba4a5401581e303963564155402b840e07c442682030f8608140ef829925ba4a549e7870903c6072c2fd815d1ab2083c118828f00560a1c02982d9113224c4213829a804707c40c58623040607d41a9803b00461e0413782ab009e00f40e581410d620f9a027c623040e07d41a9803b0f8608140ef829926be4f3c32181cb0bde17ec28a80570af613dc73e8a25123600a40d09436807703b42148cea804707d410381f1031621343e1803b00450116283832f0bfa173c611403b86a61d6410288b9104618748a585ab02ae078c16c8fdb08a63642011c1f506a6081c0f8818b109a1f0c3ac82051172077c14c935f279e463c7d485fb020614549b1861d047e055c093931c802307c43ac818b040e188c101820519ca341c035812124ba39fc8e686350396078c270850100220e0c6ac820f05560cc4277893112ae27d403d805303be0a641478993133636d452387c3109a041c2938644802313846838a4d03ea0d4c0148b370626105420b82090e7205a401187510f020aac41181370eea1234297801080471f6c41187d3055e254c11f82410eee1ed41074017800a48ec002818b002e188c101820503ea001c1a980010172008c0f8819f037e05a40178735130a261c2258417149626cc4e9837b1f0e0fe48aa80e5240a159c4cf86de805308cc2138b36802f005c960402391be4adc21192b924a64a0a00bc0b90009003e00081f10316078c13882751cfe17f42e78a2119ca3dec5008a411c86156c3878515218e217c3ef85831301002625086f6800b0014004800f002e03c410186230126081c10288330052008c0b4821d053e0d547d98a9f08f62842011c6b707da011454f8aa50076008a022c3ed0c461adc5da830b1182008c4f18a4122ee1c243828111094e130c0378121143610942528150804733948e680228053188c35b8e7f14362884672898d192629045da830b22ee1c2488784f103c21cd43c382331969008e67286230c6a140477183510029005e00780090fda00140188203040e024c0fa907d0d6e188c54f926b13e208848578680801f00244198005113a03c41028203040e024c007804502d211441aa82790396008c00b8223041e3ecc0df88c10e6a2a845528265149e291c5a181e304e2443c3c383ef0ea601643a74017808a05a420b83550126114400b81bf11821cd45508a9f154e3dec4db898713a224ac014934b06f2189c76a402381e20014103809304060024007804502d2114413c81cb06aa1ac414c86c10d86045c88a865d0cce078c13880230446083c7d981bf1c461cd43c382df02b65efc8a295990c4a189c40589d300be293c622402383c601140b4841706aa024c2288017037e388c3c382df02b65efc8a295990c4a189c40589d300be08ac9c94017808a01540b4400f81e2024c10180090fda091c0fa800706a6003c00b8169082e23041618aa1153e2a9c15789b713a224ac0118b3722aa4d2c7e08463089d005e00487ed009e00243f681ab00da103ca2c8d52801f03c40fa8353000e091c0498005040e080c102800910661ac414c86c10d86019400b81bf0e6a01b40b4800f082e016c4e989e515420fe42568f47060a0b3c17f808c80db1fb40d5949d227200fa00bc0090fda00144088017228e1f4c3e88169213a08743d78e931e9e21a41a382ca80cb1ac4024405b9386261c2868e4c80ab3ecc10e40458fda06ac022804f87320192022d257293a103420884870582007c04283690746106a01fc04907520e8c042401780121fb440887d106b6046c0d58017120a0acca4e840d1aa60e8c1a6403b948e1f0a00ac62319ca27c431b803b124d00260788009037e00fc0f88005040e0814140819f008a005431188bd09022a8454f8aa307ca033c5278f7b1d7e0d0c4f88f4507e22a2431d8681229632cc10a80b5031a13945784015808a0054078803f03e2001410382030502013c0b4823708a23d1c13c80c9154a072c5238b431d92078a027c009000a0804005804f293a01541d1841b0f9222da027c7f306b601241b29682808b00240cf80f1037e00fc0f88005040e080c14086b10d6e1b04361804502d2012402a83a308c901261cc845e808b1cd42288f4706aa105c5508a9f1546261c52789b71d7e27447a286250c4e32cc1f883f922960c041ed401581e200240df8735033e00fc0f88005040e080c102828103be0a643108f590a424cc404c8a4f1ef632cc85682a100f21202004c01500da2a847bd80f10eb200fc0f880050406081414080090c4639fc92e804503c6072c01e820f0c0646540fa4009802a01b455089ff136e258c07881f1000a081c1018009009e002c41390db07ae01240a0404f84060a040b48451079e0322004c01500da2a9c4958aa5148e2a846dc89c3136e2a7c07881f1000a081c101828103be0fbc3108551262e470c004805b048e1144027816880b7)) (q (ReplayFast.packedGroup 6 0x64450d8a2118aa324c7a29321007e013c0b4921f007a03dc02c8324807f02a4823853d047e096c19b8f42807b08cc20f8b3f243e066407b88410a9a17e414a40358002003c01188f9037e00d41e9825d061a03640e5816901d600f40f185590c460db40028027003d00f632f8056806b008c0df873503e2003c03780930ffe00ac0fa804b06a6188c50889a91306296467a8c931512276c6598515006a078c13880810a3200b431c4035ab560bf4358804f0081003e000812d0017003c01182070016008c0498001046e10ec9a2802100b6072c50d925c8017008c007820f04620aac04981f1000e07d41a9800b037e092439a83f1018e2962005c0230126003c11b81f5000e083c118820703e2002c35b81bd0c4600d40f186670a6a00f486d81150cb100f629a82ab1fb608fc23687d90b0649dc70b86810af228dc02689970515003e01181f1012600040078143037e1ffc1c18273040e127c0cf8735007a00840b48061007e04a4032811707a2078c0a789cd0bfa0f5c49a865d00a2060a01fc023001e081c0498001028606fc01e802102d20d5439a819f03e20f4c31f8205039601d403b85490c4e189403c8a4b143628fc4d9805f0ace1b7c3ed845d041208ac186875307ae13dc01f8887023a09ac647405f81d6479c0f2863d25ca08ac360874d00be45bc82b8aa280c3008c049800f040e00040a181bf007a00840b48735033e07c43ff820500f6019408b81e3029e3d840c083d70fbe1f8403089b91546455c20488be80f7008c0078207012600040a181bf007a00840b48355033e07c43ff863f040a072c07580750a9201dc313862500f2292c50d8a6d136632cc0b091572396025a03cc98d196e19dc97a824a80ef1cd419d40758046081c049800f0002050c0df803d0e6a07c43ff81e303ba3d843ed830d07ae195471181a7038900f639a802303e21ffc00086b70c4600f487583e502d2056c033400f8046001c0fa800f004607c404981bf0ffe0d4c1038205033e1cd401e800902d211848a0875b15422a8c1268a4f136e261c7a28cb322ae11740af403d8d6e0752007c007004607d41a98093040e07c4102800f007a078c1388275037a00240b48075149a341c3c8802f22ae21c422e86df0e9d01d64e089fd153e0832017ca4d19ca2844856924f005d003e01181f506a6024c10381f1039603ac03a800f0012078c0ee816908c2343c6728f3080eb1adc0de925d03c6286caf28ffe804b00040a2938711c2062c41186fd004a5a4c00f4073970a01c600088e107a60462037ccd5000101b6000814501764e1c5a788e11046246409986fd0f6a007c2f3809b1d4d003e00787b50a6a0e5488540239db2008c5c983c52241008e000803100da51dc1ea802280db3b6448f4065822e01940448e790299018608b8a5d1402445432e86670a2a0182034c261118222f422487fd07ee1dfc07a851522ba390c5eb40658cce30c2010c00108e6019c81092f9058e00840be8177003e314404287d10bd60122030ca89276500ce628803300010176000843b091d0026000843b0011005680b83190262005202dc6230849003e66891af026e3744a1c835f05bd002602d800f1ffa01741eb84a125760024830810080bb0ce4092403f86be069c27a4009800210ec03f8177083600fc1b48008801f016c00088a918a2471c007841b06d2007a02dc00107460e6462880850582051a005c00100160e8c1cc88b1010a0be40e6400b800200cc454800f21b6002a02cc42d0e9d014e029800080af42f41dd40558002013c412860b20c21082027c00111f2038c81092f90d4a013a029c057014a0f7c1c2402f805e18e2008c00111f210ec23980d925f222dc1e980bf0021013e00780768097000447c836d01ba0e2c01383a906b60d7c4898dd105890116034928b167d00ee3da839a805f1c5c072854c805701c413a402980020db406e838b004e0d6c90d861b19ee039a013c36d0679008e04a80a2802f0e0c24f86c7144e4afc18584490e0e4fcc1414011a0063142002c0050001003e000843b08ee22dc206816f18a100161c78049075224340b88c508003001400080f1001e06fc39a80050316005c1038623040607c40cf8011006e008c1d38223077e03340e5802713fa28a45208a5900522d0c0f185fd008a1c3a014c207109a1f0c0df80370e6a188c10281df053238a416993310e12078c0ed80af1442324c65980cb0b45009e07880050046062c00781bf0e6a188c672863706ce2842011c005031603c41018017040e003c0f8819f00220e0c31188b9004626544f18a291482296453787c3109a00a401381e7095e10a401d84b506aa022a013c20703e2062c42682030f8606fc01b8205005615a4017802705420a6c0e5893302ea16ac10980531686083c118828e806f1f7c2848c53024100be6598233084e3db2013c62303d203ac01380d723b2392411880608057062c4268383040a22e41aa816900564ce43588abf0e0a0bdc2fd805d0ee60242015c7fd1d0a08fc0554029840e062c42687c3040a077c14c80d5252a4cc48c793cf02d2072c07a85fb09120e7c1d2856907b208fc1ae820e804700140c580f10406005c103800f03e2067c00881bf0c4608145268ce51a0e32cc0358121239a18d415086af09c2140403c87db06f2105420b81691562) (q (ReplayFast.packedGroup 6 0x2410781f1001e06fc01481df00361f6c3b787390e6e007462a8015243e1b3c0d8401d8e6e1ce41aa8231149626cc76d91050141006e1b6800521b6009c00f804f00022434b04801c802f008c0058027009e05a41aa836d000a007c0008009041e08c447c8c8f0036072c00b8ecd10e218844dc81df192603743a8835b0fb6243200dc3d50bae0c441ce40178002002c0138c8f0046013c0b4835506da001400f8009041e08c447c81cb01d63b3401c89b31376078c6da898512ce1cd40df802921b6578c0ef940f219e03d42b182d08023002c00680230c46005c0b4804f00221a9445882c124e50046000843b004601bc0498009041e0aac0f888f9002222dc0fa8c510fea0d4c00781fd069e06fc0fd801b0cda015200dc04f104a000447c843b116e31440fe80090fea0d3c0dd822514f6176c0734017801a008c005806f01260024141401588c2263462a88c5243e201c40281b0802700044588fa711f200240ff83d509b2134c05f9273191d0036000800b11f2003400a80130002003400487810a564e9200ac0090789004e00088810019003e3ff823c801700541038009041e003c0fa82050002002c0c588e10c46009409581bf03be0a64043400b802a081c004820f001e07d410280010126003400581f10556077c14c82370c4208b40e5801700ba31440198013037e0924a3683f1085e119c2348a590a46178417640178c420d4c0de804700c600fc80840158062003e0078009078a220a007c001001a008c004820f001e08c40008f2511c211fc46885eb11720024107924702560c5c7888133039605a41e1835519d9003e011800f0016077a007c023001208dc010862901260004033815b0876081c0f8800f037e016c0238d41147e27c44268a9f002d003e181802080130024018800e8013002400083d3069623dc00a92b308fa5d4426b4015806a1fb4000834b11ee21ac058909d252d003e000800d0013008c000801b001201cc0494009801e008c0ef862103e200540df87ff0e6a00b41038299060600248758168805b003c01181df0c4207c400a81bf0ffe000400d83d30e6a067c47c80d902d2434c52c8a9f1d0a08fc7028449191e231436380268037008c0fa8015037e1cd40cf800f03be08140f880010036024c0c5806f026618a414c8169032a00dc49682d3051a28440b985231496286c52c8105020632cc03585a2803722e40118015037e003c0ef81f10c42006c1038299060600240a5401b801e008c00a819f005607d40df8735000e00f41a981df0c42072c07f803b004e013c00d81688057008c0df81df03e2078c015809300de081c14c92988057188428f873500021ffc82f93ed1eb2284c10387db0d620db4024890c802b00ac007801500020f4c04a8275004601c4049929f02d20a6410381df040a07c41388621005a0d54017402d93fa28a454f8068802b00ac0368023012600b42a481f5001e0a64103875903be081431080150aa2190c081800706a600fc00481691aa211848138aa1153e1ce439b842d13862744187898b167e25bc0228301011d00fe011820503e2000401f8987204e28dc550816908764c0201fceab085a1a049cd8318802b003c0118299040e077c0f88a291b722a846a88169002a0022016c02303ea00ac0368093007e04a4011820703e2078c2fe800f04ea0a640ef820504e609c40168621037a040c00481691aa2409c550854d13fe24bca01403f805601b401181f503c6024c00781df039603fc016c023040e003c0ef81f1037a15440048db90f3a05a2015c00100560f4c04a8023005600b4000826107a62d3c049800f03be09c47029055191e537c01385150d8e45ca016c0230056003c0e5826100022d3c04981df04e234b470294f11436323c07a8db5158e009a015c02b005a00f63368052805b09d4000802b07be07fc47c802304e200b41b68027000a007c19f84d909ae000ca2c402d8046078c00781df000218840fa8353169e024c0f886c7007a260c4c291e52976324c50d87df0fc2145c65a8639045600b201ec00f0046077c0008b4f01261b1c0f1862107be07fc0fa8353000e23e40f887390e6e00f421d804f09a60bc42e1882508921fcc4588da11542231440381c303623cd201ec00f0046077c04986c70c4200041ef81ff03ea23e410281f102d21184068803d27c6134c178833f2b5a11bc4588c8b093900f639b87390c420d4c000841519ee4384511859d0a9a00b438b823314aa246c914402b804607d4003800f0056072c0fa8353000e00045a78093001e077c0758621026e029c027816921ae11844e0930f19ca1b1c20280048057008c0ef802b039500ee3638172805703fc0008b4f012609c46968a1b18aa36d486b8ac7021a05a2007c00f005600ec000800d22e221fa01dc00106961eec47b838919ee1fb405893812566378c5938de4806b00043f6834b11ee0f4c18680352566007c3079580806b07dc23e84d68057003c00088f710221fb458f400f8046003c000802b006a00a40a18623000e07d41a9803b04e200fc0e5803d01d618e450d8a21144a2614649891b0e8a4eb201fc001007623e40ff82630cc60bc49a48cf70882436c074403d80460004007802b006a00ec0f1806f0126050c0fa8353005247dc13880070c461d640f88205093e072c0758a230c72) (ReplayFast.packedGroup 2 0xd28001001623e4004800d0046083c00283a7000e0f0c0e581ff001e000c021400f80024154562801311f2036400482ab116e243422080df037600ac13390db003251a2002c00d00460024155800b0022005c0fa80050c42077c014804a800b008c0058027009e05a41aa836d000a007c17b806f0126))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2178986 : (runProg 6 (evenMask 217) (s2178986,get4 s2178986 0) p2178986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h42 h44 h46 h50 h58 h59 h61 h64 h117 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2178986 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2812,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z786,Z3656,Z786,Z786⟩,⟨(R Z1454 u61 61),Z4141,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2034⟩,⟨⟨(R u70 Z278 70),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z966,Z3840,Z966,Z966⟩,Z1569,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨Z487,Z3310,Z487,Z487⟩,⟨(R u7 Z1122 7),Z3949,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u50 (R u42 Z1701 42) 50),Z2435⟩,⟨⟨(R Z627 u69 69),Z3479,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R u26 Z1295 26) u58 58),Z4031,(R (R u26 Z1295 26) u58 58),(R (R u26 Z1295 26) u58 58)⟩,Z1851,Z2647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2841,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z824 65),Z3712,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1488 26),(R u57 (R u42 Z2067 42) 57)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z996,Z3883,Z996,Z996⟩,Z1589,Z2365⟩,⟨⟨Z521,Z3328,Z521,Z521⟩,⟨(R u71 Z1156 71),Z3971,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,Z2476⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4067,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1912 6),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2882,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z900,Z3759,Z900,Z900⟩,Z1522,Z2185⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1039 117),Z3909,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1623,Z2390⟩,⟨⟨Z560,Z3380,Z560,Z560⟩,⟨Z1196,Z3989,Z1196,Z1196⟩,Z1795,(R u50 Z2545 50)⟩,⟨⟨(R u7 Z704 7),Z3574,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u26 Z1388 26),Z4088,(R u26 Z1388 26),(R u26 Z1388 26)⟩,Z1952,(R Z2695 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2904,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z933,Z3792,Z933,Z933⟩,Z1547,Z2255⟩,⟨⟨(R u42 Z425 42),Z3294,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1086 70),Z3931,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1649 1),Z2415⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨(R u57 Z1234 57),Z4011,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1830,(R Z2615 u59 59)⟩,⟨⟨Z749,Z3614,Z749,Z749⟩,⟨Z1419,Z4110,Z1419,Z1419⟩,(R u71 Z1997 71),(R u50 Z2766 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2823,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z3663,Z792,Z792⟩,⟨Z1468,Z4146,Z1468,Z1468⟩,Z2040⟩,⟨⟨(R u7 Z286 7),(R u122 Z3089 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z974,Z3866,Z974,Z974⟩,Z1573,Z2306⟩,⟨⟨Z496,Z3315,Z496,Z496⟩,⟨(R u7 Z1129 7),Z3953,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u50 (R u42 Z1710 42) 50),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z633,Z3498,Z633,Z633⟩,⟨Z1334,Z4036,Z1334,Z1334⟩,(R (R Z1878 u5 5) u53 53),(R u50 Z2651 50)⟩⟩,⟨⟨⟨Z35,(R u117 Z2846 117),Z35,Z35⟩,⟨(R u26 Z847 26),Z3718,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1493 26),(R u57 Z2076 57)⟩,⟨⟨(R u71 Z313 71),(R u122 Z3195 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1001,Z3895,Z1001,Z1001⟩,Z1601,(R Z2377 u106 106)⟩,⟨⟨Z527,Z3337,Z527,Z527⟩,⟨Z1172,Z3975,Z1172,Z1172⟩,Z1772,Z2482⟩,⟨⟨(R u70 Z677 70),Z3540,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u26 Z1376 26),Z4073,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u6 Z1924 6),Z2667⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z3763,Z907,Z907⟩,Z1534,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3246,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1048 117),Z3913,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1628,Z2395⟩,⟨⟨Z569,Z3386,Z569,Z569⟩,⟨Z1204,Z3995,Z1204,Z1204⟩,Z1799,(R u50 Z2553 50)⟩,⟨⟨(R u71 Z720 71),Z3579,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1392,Z4093,Z1392,Z1392⟩,(R u7 Z1967 7),(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2908,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z942,Z3824,Z942,Z942⟩,Z1553,Z2259⟩,⟨⟨(R u42 Z434 42),Z3298,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1095 70),Z3935,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),Z2420⟩,⟨⟨(R Z602 u5 5),Z3439,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u26 Z1274 26),Z4015,(R u26 Z1274 26),(R u26 Z1274 26)⟩,Z1834,(R Z2619 u59 59)⟩,⟨⟨Z758,Z3619,Z758,Z758⟩,⟨(R Z1425 u90 90),Z4124,(R Z1425 u90 90),(R Z1425 u90 90)⟩,(R u71 Z2003 71),(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2833 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z802 1),Z3674,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4157,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2048⟩,⟨⟨(R u7 Z295 7),(R u122 Z3093 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z979,Z3875,Z979,Z979⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,⟨(R u71 Z1142 71),Z3959,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1744 u106 106) u114 114),Z2462⟩,⟨⟨(R u6 Z644 6),Z3505,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),Z4042,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u117 Z1886 117),Z2655⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2857,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u50 (R u26 Z860 26) 50),Z3724,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,(R u26 Z1499 26),(R u57 Z2083 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3201 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1009,Z3899,Z1009,Z1009⟩,(R Z1611 u64 64),Z2382⟩,⟨⟨Z533,Z3352,Z533,Z533⟩,⟨Z1181,Z3979,Z1181,Z1181⟩,Z1777,Z2486⟩,⟨⟨(R u7 Z688 7),Z3550,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1380,Z4077,Z1380,Z1380⟩,(R u70 Z1940 70),Z2681⟩⟩,⟨⟨⟨Z162,Z2891,Z162,Z162⟩,⟨Z919,Z3780,Z919,Z919⟩,Z1538,Z2203⟩,⟨⟨(R u1 Z386 1),(R (R Z3259 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z3919,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2401⟩,⟨⟨Z575,Z3403,Z575,Z575⟩,⟨Z1213,Z3999,Z1213,Z1213⟩,Z1811,(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1400,Z4099,Z1400,Z1400⟩,(R u7 Z1974 7),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z2926 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,Z3828,Z950,Z950⟩,Z1560,Z2269⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3302,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u70 Z1102 70),Z3939,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1673 65),Z2425⟩,⟨⟨Z610,Z3446,Z610,Z610⟩,⟨(R u26 Z1281 26),Z4020,(R u26 Z1281 26),(R u26 Z1281 26)⟩,Z1841,Z2630⟩,⟨⟨Z766,Z3629,Z766,Z766⟩,⟨Z1434,Z4130,Z1434,Z1434⟩,Z2016,(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z809 1),Z3696,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1483,Z4165,Z1483,Z1483⟩,Z2059⟩,⟨⟨(R u71 Z301 71),Z3097,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z986,Z3879,Z986,Z986⟩,Z1584,Z2357⟩,⟨⟨Z512,Z3323,Z512,Z512⟩,⟨(R u71 Z1150 71),Z3963,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1749,Z2470⟩,⟨⟨(R u70 Z661 70),Z3512,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1356,Z4047,Z1356,Z1356⟩,(R u117 Z1895 117),(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z895 u90 90) u114 114),Z3739,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1510,(R (R (R u42 Z2141 42) u44 44) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3211,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z3903,Z1032,Z1032⟩,Z1616,Z2386⟩,⟨⟨(R Z552 u44 44),Z3373,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1189,Z3985,Z1189,Z1189⟩,Z1784,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u7 Z697 7),Z3568,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1384,Z4082,Z1384,Z1384⟩,(R u70 Z1947 70),Z2691⟩⟩,⟨⟨⟨Z188,Z2897,Z188,Z188⟩,⟨Z926,Z3786,Z926,Z926⟩,Z1543,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u65 Z405 65),(R (R Z3263 u123 123) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3923,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1639,Z2411⟩,⟨⟨Z579,Z3425,Z579,Z579⟩,⟨(R u57 (R u26 Z1226 26) 57),Z4007,(R u57 (R u26 Z1226 26) 57),(R u57 (R u26 Z1226 26) 57)⟩,(R Z1824 u44 44),Z2594⟩,⟨⟨Z735,Z3606,Z735,Z735⟩,⟨Z1409,Z4104,Z1409,Z1409⟩,(R u71 Z1988 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z957,Z3833,Z957,Z957⟩,Z1564,(R Z2273 u106 106)⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨(R u7 Z1113 7),Z3943,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u42 Z1695 42),Z2431⟩,⟨⟨Z618,Z3471,Z618,Z618⟩,⟨(R (R u26 Z1291 26) u58 58),Z4026,(R (R u26 Z1291 26) u58 58),(R (R u26 Z1291 26) u58 58)⟩,Z1847,(R Z2643 u113 113)⟩,⟨⟨Z777,Z3651,Z777,Z777⟩,⟨(R Z1450 u61 61),Z4136,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2023,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z787,Z3658,Z787,Z787⟩,⟨Z1456,Z4143,Z1456,Z1456⟩,Z2035⟩,⟨⟨(R u70 Z279 70),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z969,Z3841,Z969,Z969⟩,Z1570,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z490,Z3311,Z490,Z490⟩,⟨(R u7 Z1124 7),Z3950,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u42 Z1704 42),Z2444⟩,⟨⟨(R Z628 u69 69),Z3481,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z4033,Z1322,Z1322⟩,Z1852,(R u50 Z2648 50)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u117 Z2843 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z3713,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1490,(R u57 (R u42 Z2070 42) 57)⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z998,Z3884,Z998,Z998⟩,Z1590,Z2369⟩,⟨⟨Z522,Z3331,Z522,Z522⟩,⟨Z1163,Z3972,Z1163,Z1163⟩,Z1763,Z2477⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1373 u123 123),Z4068,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1915 6),Z2664⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2883 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z3760,Z902,Z902⟩,Z1523,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u1 Z373 1),(R (R Z3236 u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z3910,Z1041,Z1041⟩,Z1624,Z2392⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨Z1198,Z3990,Z1198,Z1198⟩,Z1796,(R u50 Z2547 50)⟩,⟨⟨(R u7 Z706 7),Z3575,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u26 Z1389 26),Z4089,(R u26 Z1389 26),(R u26 Z1389 26)⟩,Z1958,(R Z2696 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2905,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3810,Z935,Z935⟩,Z1549,Z2256⟩,⟨⟨(R u42 Z428 42),Z3295,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1089 70),Z3932,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1650 1),Z2416⟩,⟨⟨Z596,Z3434,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4012,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1831,(R Z2616 u59 59)⟩,⟨⟨Z751,Z3615,Z751,Z751⟩,⟨Z1420,Z4111,Z1420,Z1420⟩,(R u71 Z1999 71),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z795 1),Z3665,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4154,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2042⟩,⟨⟨(R u7 Z287 7),(R u122 Z3090 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z975,Z3868,Z975,Z975⟩,Z1575,Z2311⟩,⟨⟨Z500,Z3316,Z500,Z500⟩,⟨(R u7 Z1130 7),Z3954,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1720,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3500,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1336,Z4038,Z1336,Z1336⟩,Z1880,Z2652⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2847 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 (R u26 Z854 26) 50),Z3719,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,(R u26 Z1494 26),(R u57 Z2078 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3196 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1002,Z3896,Z1002,Z1002⟩,Z1608,(R Z2378 u106 106)⟩,⟨⟨Z528,Z3339,Z528,Z528⟩,⟨Z1174,Z3976,Z1174,Z1174⟩,Z1773,Z2483⟩,⟨⟨(R u70 Z679 70),Z3545,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u26 Z1377 26),Z4074,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R Z1926 u46 46),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2887,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z3775,Z911,Z911⟩,Z1535,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3247,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3914,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1629,Z2396⟩,⟨⟨Z570,Z3388,Z570,Z570⟩,⟨Z1207,Z3996,Z1207,Z1207⟩,Z1800,(R u50 Z2557 50)⟩,⟨⟨(R u71 Z721 71),Z3581,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1393,Z4094,Z1393,Z1393⟩,(R u7 Z1968 7),(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2909,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3825,Z945,Z945⟩,Z1555,Z2266⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3299,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1097 70),Z3936,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨(R Z604 u5 5),Z3441,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u26 Z1275 26),Z4017,(R u26 Z1275 26),(R u26 Z1275 26)⟩,Z1835,(R Z2620 u59 59)⟩,⟨⟨Z760,Z3620,Z760,Z760⟩,⟨(R Z1427 u90 90),Z4126,(R Z1427 u90 90),(R Z1427 u90 90)⟩,(R u71 Z2004 71),(R Z2777 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u117 Z2834 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z804 1),Z3677,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4162,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2049⟩,⟨⟨(R u7 Z296 7),(R u122 Z3094 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3876,Z982,Z982⟩,Z1581,(R Z2326 u125 125)⟩,⟨⟨Z506,Z3320,Z506,Z506⟩,⟨(R u71 Z1144 71),Z3960,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1745 u106 106) u114 114),Z2464⟩,⟨⟨(R u6 Z647 6),Z3508,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4044,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1889,Z2656⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u50 (R u26 Z863 26) 50),Z3733,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,(R u26 Z1500 26),(R u42 Z2126 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3202 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3900,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1612 u64 64),Z2383⟩,⟨⟨Z548,Z3353,Z548,Z548⟩,⟨Z1184,Z3980,Z1184,Z1184⟩,Z1778,Z2487⟩,⟨⟨(R u7 Z691 7),Z3563,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,Z4078,Z1381,Z1381⟩,(R u70 Z1941 70),Z2682⟩⟩,⟨⟨⟨Z163,Z2892,Z163,Z163⟩,⟨Z921,Z3782,Z921,Z921⟩,Z1539,Z2214⟩,⟨⟨Z391,(R (R Z3260 u123 123) u125 125),Z391,Z391⟩,⟨(R u6 Z1067 6),Z3920,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1636,Z2404⟩,⟨⟨Z576,Z3410,Z576,Z576⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4000,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1820 u44 44),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u71 Z729 71),Z3593,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1406,Z4100,Z1406,Z1406⟩,(R u7 Z1976 7),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2927 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z3829,Z951,Z951⟩,Z1561,(R Z2270 u106 106)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3303,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u70 Z1103 70),Z3940,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1679 65),Z2427⟩,⟨⟨Z612,Z3454,Z612,Z612⟩,⟨(R u26 Z1283 26),Z4022,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1842,Z2639⟩,⟨⟨Z771,Z3642,Z771,Z771⟩,⟨Z1436,Z4131,Z1436,Z1436⟩,Z2017,(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2838,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z811 1),Z3707,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1485,Z4166,Z1485,Z1485⟩,Z2060⟩,⟨⟨(R u71 Z302 71),(R Z3103 u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z991,Z3880,Z991,Z991⟩,Z1585,Z2358⟩,⟨⟨Z513,Z3324,Z513,Z513⟩,⟨(R u71 Z1152 71),Z3964,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2471⟩,⟨⟨(R u70 Z664 70),Z3514,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4063,Z1365,Z1365⟩,(R Z1900 u69 69),(R u50 Z2660 50)⟩⟩,⟨⟨⟨Z88,Z2869,Z88,Z88⟩,⟨(R (R Z896 u90 90) u114 114),Z3756,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1511,(R (R (R u42 Z2142 42) u46 46) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3231,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1034 117),Z3904,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1619,Z2387⟩,⟨⟨(R Z553 u44 44),Z3375,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1190,Z3986,Z1190,Z1190⟩,Z1786,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z700 7),Z3569,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1385,Z4084,Z1385,Z1385⟩,(R u70 Z1949 70),Z2692⟩⟩,⟨⟨⟨Z189,Z2898,Z189,Z189⟩,⟨Z928,Z3787,Z928,Z928⟩,Z1544,(R Z2221 u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3291,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z3924,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,Z2412⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R u57 Z1229 57),Z4008,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1825 u44 44),Z2600⟩,⟨⟨Z739,Z3610,Z739,Z739⟩,⟨Z1410,Z4105,Z1410,Z1410⟩,(R u71 Z1991 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z958,Z3835,Z958,Z958⟩,Z1565,(R Z2275 u106 106)⟩,⟨⟨Z480,Z3307,Z480,Z480⟩,⟨(R u7 Z1116 7),Z3944,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u50 Z1696 50),Z2432⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨(R (R u26 Z1292 26) u58 58),Z4028,(R (R u26 Z1292 26) u58 58),(R (R u26 Z1292 26) u58 58)⟩,Z1848,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z778,Z3652,Z778,Z778⟩,⟨(R Z1451 u61 61),Z4137,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2025,(R Z2805 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2814,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z789,Z3660,Z789,Z789⟩,⟨Z1457,Z4144,Z1457,Z1457⟩,Z2038⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3854,Z972,Z972⟩,Z1571,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨Z493,Z3313,Z493,Z493⟩,⟨(R u7 Z1126 7),Z3951,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u50 Z1705 50),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z630 u69 69),Z3483,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1328,Z4034,Z1328,Z1328⟩,(R (R Z1875 u5 5) u53 53),(R u50 Z2649 50)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u117 Z2844 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3715,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1491,(R u57 (R u42 Z2072 42) 57)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z999,Z3885,Z999,Z999⟩,Z1593,Z2371⟩,⟨⟨Z525,Z3333,Z525,Z525⟩,⟨Z1168,Z3973,Z1168,Z1168⟩,Z1768,Z2479⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4069,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1918 6),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z903,Z3761,Z903,Z903⟩,(R Z1532 u90 90),(R Z2192 u44 44)⟩,⟨⟨(R u1 Z376 1),(R (R Z3237 u59 59) u61 61),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1043 117),Z3911,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1626,Z2393⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨Z1200,Z3991,Z1200,Z1200⟩,Z1797,(R u50 Z2548 50)⟩,⟨⟨(R u71 Z714 71),Z3577,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u26 Z1390 26),Z4090,(R u26 Z1390 26),(R u26 Z1390 26)⟩,(R u7 Z1962 7),(R Z2697 u114 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2906,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3817,Z937,Z937⟩,Z1550,Z2257⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3296,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1091 70),Z3933,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2418⟩,⟨⟨Z599,Z3436,Z599,Z599⟩,⟨(R u26 Z1271 26),Z4013,(R u26 Z1271 26),(R u26 Z1271 26)⟩,Z1832,Z2617⟩,⟨⟨Z752,Z3616,Z752,Z752⟩,⟨Z1421,Z4112,Z1421,Z1421⟩,(R u71 Z2000 71),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2829 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z798 1),Z3666,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4155,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2043⟩,⟨⟨(R u7 Z292 7),(R u122 Z3091 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z976,Z3873,Z976,Z976⟩,Z1576,Z2317⟩,⟨⟨Z501,Z3317,Z501,Z501⟩,⟨Z1132,Z3955,Z1132,Z1132⟩,(R Z1742 u114 114),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3501,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4039,Z1339,Z1339⟩,(R u117 Z1881 117),Z2653⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2849,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u26 Z856 26),Z3721,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1496,(R u57 Z2080 57)⟩,⟨⟨Z315,(R u122 Z3197 122),Z315,Z315⟩,⟨Z1003,Z3897,Z1003,Z1003⟩,(R Z1609 u64 64),(R Z2380 u106 106)⟩,⟨⟨Z529,Z3341,Z529,Z529⟩,⟨Z1176,Z3977,Z1176,Z1176⟩,Z1774,Z2484⟩,⟨⟨Z682,Z3546,Z682,Z682⟩,⟨(R u26 Z1378 26),Z4075,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u70 Z1935 70),Z2679⟩⟩,⟨⟨⟨Z141,Z2888,Z141,Z141⟩,⟨Z913,Z3776,Z913,Z913⟩,Z1536,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3915,Z1057,Z1057⟩,Z1633,Z2398⟩,⟨⟨Z571,Z3390,Z571,Z571⟩,⟨Z1210,Z3997,Z1210,Z1210⟩,Z1802,(R u50 Z2560 50)⟩,⟨⟨(R u71 Z723 71),Z3586,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1394,Z4096,Z1394,Z1394⟩,(R u7 Z1971 7),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2910,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3826,Z947,Z947⟩,Z1558,Z2267⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3300,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1099 70),Z3937,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1661,Z2422⟩,⟨⟨Z607,Z3443,Z607,Z607⟩,⟨(R u26 Z1277 26),Z4018,(R u26 Z1277 26),(R u26 Z1277 26)⟩,Z1837,Z2626⟩,⟨⟨Z761,Z3623,Z761,Z761⟩,⟨Z1428,Z4128,Z1428,Z1428⟩,Z2005,(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u117 Z2835 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z806 1),Z3689,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1481,Z4163,Z1481,Z1481⟩,Z2051⟩,⟨⟨(R u7 Z297 7),Z3095,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z983,Z3877,Z983,Z983⟩,Z1582,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨(R u71 Z1146 71),Z3961,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2466⟩,⟨⟨(R u6 Z650 6),Z3509,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1347 u59 59),Z4045,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u117 Z1890 117),Z2657⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3735,Z872,Z872⟩,Z1505,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3203 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3901,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1613 u64 64),Z2384⟩,⟨⟨(R Z550 u44 44),Z3357,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1186,Z3981,Z1186,Z1186⟩,Z1780,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 Z694 7),Z3564,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1382,Z4080,Z1382,Z1382⟩,(R u70 Z1944 70),Z2683⟩⟩,⟨⟨⟨Z164,Z2893,Z164,Z164⟩,⟨Z924,Z3783,Z924,Z924⟩,Z1540,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u65 Z396 65),(R Z3261 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3921,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,Z2409⟩,⟨⟨Z577,Z3422,Z577,Z577⟩,⟨(R u57 (R u26 Z1223 26) 57),Z4003,(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1822,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1407,Z4101,Z1407,Z1407⟩,(R u7 Z1977 7),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2928 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z3830,Z952,Z952⟩,Z1562,(R Z2271 u106 106)⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨Z1105,Z3941,Z1105,Z1105⟩,(R (R Z1687 u105 105) u113 113),Z2429⟩,⟨⟨Z613,Z3469,Z613,Z613⟩,⟨(R u26 Z1286 26),Z4023,(R u26 Z1286 26),(R u26 Z1286 26)⟩,Z1844,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z772,Z3644,Z772,Z772⟩,⟨Z1445,Z4132,Z1445,Z1445⟩,Z2019,(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z814,Z3708,Z814,Z814⟩,⟨(R u26 Z1486 26),Z4167,(R u26 Z1486 26),(R u26 Z1486 26)⟩,Z2061⟩,⟨⟨(R u71 Z303 71),Z3158,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z992,Z3881,Z992,Z992⟩,Z1586,Z2359⟩,⟨⟨Z516,Z3325,Z516,Z516⟩,⟨(R u71 Z1153 71),Z3967,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1752,Z2473⟩,⟨⟨(R u70 Z667 70),Z3515,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4064,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1905,(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z897 u90 90) u114 114),Z3757,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1516,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z3905,Z1035,Z1035⟩,Z1620,Z2388⟩,⟨⟨Z554,Z3376,Z554,Z554⟩,⟨Z1191,Z3987,Z1191,Z1191⟩,Z1789,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z701 7),Z3570,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u26 Z1386 26),Z4086,(R u26 Z1386 26),(R u26 Z1386 26)⟩,(R u70 Z1950 70),Z2693⟩⟩,⟨⟨⟨Z190,Z2899,Z190,Z190⟩,⟨Z929,Z3789,Z929,Z929⟩,Z1545,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z421,Z3292,Z421,Z421⟩,⟨(R u6 Z1076 6),Z3927,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),Z2413⟩,⟨⟨Z584,Z3428,Z584,Z584⟩,⟨(R u57 Z1231 57),Z4009,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1828,Z2606⟩,⟨⟨Z745,Z3611,Z745,Z745⟩,⟨Z1411,Z4107,Z1411,Z1411⟩,(R u71 Z1993 71),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3052,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3837,Z963,Z963⟩,Z1566,Z2276⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3945,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u42 Z1698 42),Z2433⟩,⟨⟨Z622,Z3473,Z622,Z622⟩,⟨(R (R u26 Z1293 26) u58 58),Z4029,(R (R u26 Z1293 26) u58 58),(R (R u26 Z1293 26) u58 58)⟩,Z1849,(R Z2645 u123 123)⟩,⟨⟨Z781,Z3653,Z781,Z781⟩,⟨(R Z1452 u61 61),Z4138,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2028,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2815,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z790,Z3661,Z790,Z790⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,Z2039⟩,⟨⟨(R u7 Z285 7),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3861,Z973,Z973⟩,Z1572,Z2304⟩,⟨⟨Z495,Z3314,Z495,Z495⟩,⟨(R u7 Z1127 7),Z3952,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u50 (R u42 Z1707 42) 50),(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R Z631 u69 69),Z3486,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1330,Z4035,Z1330,Z1330⟩,(R (R Z1876 u5 5) u53 53),(R u50 Z2650 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u117 Z2845 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3716,Z845,Z845⟩,(R u26 Z1492 26),(R u57 (R u42 Z2074 42) 57)⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1000,Z3886,Z1000,Z1000⟩,Z1595,(R Z2376 u106 106)⟩,⟨⟨Z526,Z3335,Z526,Z526⟩,⟨Z1170,Z3974,Z1170,Z1170⟩,Z1769,Z2481⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1375,Z4071,Z1375,Z1375⟩,(R u6 Z1921 6),Z2666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3762,Z905,Z905⟩,(R Z1533 u90 90),(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u1 Z377 1),Z3245,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1045 117),Z3912,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1627,Z2394⟩,⟨⟨Z567,Z3385,Z567,Z567⟩,⟨Z1202,Z3992,Z1202,Z1202⟩,Z1798,(R u50 Z2551 50)⟩,⟨⟨(R u71 Z717 71),Z3578,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u26 Z1391 26),Z4092,(R u26 Z1391 26),(R u26 Z1391 26)⟩,(R u7 Z1965 7),(R Z2699 u114 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2907,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,Z3823,Z939,Z939⟩,Z1552,Z2258⟩,⟨⟨(R u26 Z433 26),Z3297,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1093 70),Z3934,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨(R Z601 u5 5),Z3437,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u26 Z1272 26),Z4014,(R u26 Z1272 26),(R u26 Z1272 26)⟩,Z1833,(R Z2618 u59 59)⟩,⟨⟨Z755,Z3617,Z755,Z755⟩,⟨(R Z1422 u90 90),Z4123,(R Z1422 u90 90),(R Z1422 u90 90)⟩,(R u71 Z2002 71),(R u50 Z2770 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2832 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z800 1),Z3670,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1478 u125 125),Z4156,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2045⟩,⟨⟨(R u7 Z294 7),(R u122 Z3092 122),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z977,Z3874,Z977,Z977⟩,Z1578,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,⟨(R u71 Z1139 71),Z3956,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1743 u106 106) u114 114),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3503,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z4040,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u117 Z1884 117),Z2654⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2850,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u50 Z858 50),Z3722,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1497,(R u57 Z2081 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3198,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1004,Z3898,Z1004,Z1004⟩,(R Z1610 u64 64),(R Z2381 u106 106)⟩,⟨⟨Z530,Z3351,Z530,Z530⟩,⟨Z1178,Z3978,Z1178,Z1178⟩,Z1775,Z2485⟩,⟨⟨Z686,Z3547,Z686,Z686⟩,⟨(R u26 Z1379 26),Z4076,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u70 Z1938 70),Z2680⟩⟩,⟨⟨⟨Z161,Z2890,Z161,Z161⟩,⟨Z916,Z3778,Z916,Z916⟩,Z1537,Z2201⟩,⟨⟨(R u1 Z385 1),(R (R Z3258 u123 123) u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1060 6),Z3916,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2399⟩,⟨⟨Z574,Z3401,Z574,Z574⟩,⟨Z1212,Z3998,Z1212,Z1212⟩,Z1803,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1395,Z4098,Z1395,Z1395⟩,(R u7 Z1973 7),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2911,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,Z3827,Z949,Z949⟩,Z1559,Z2268⟩,⟨⟨Z448,Z3301,Z448,Z448⟩,⟨(R u70 Z1100 70),Z3938,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1670 65),Z2424⟩,⟨⟨Z609,Z3445,Z609,Z609⟩,⟨(R u26 Z1280 26),Z4019,(R u26 Z1280 26),(R u26 Z1280 26)⟩,Z1839,Z2627⟩,⟨⟨Z763,Z3625,Z763,Z763⟩,⟨Z1431,Z4129,Z1431,Z1431⟩,Z2011,(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u117 Z2836 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z808 1),Z3690,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R u26 Z1482 26),Z4164,(R u26 Z1482 26),(R u26 Z1482 26)⟩,Z2054⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z984,Z3878,Z984,Z984⟩,Z1583,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z510,Z3322,Z510,Z510⟩,⟨(R u71 Z1148 71),Z3962,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,Z2469⟩,⟨⟨(R Z656 u46 46),Z3510,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R Z1348 u59 59),Z4046,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u117 Z1892 117),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u90 90),Z3737,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1509,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3902,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1615,Z2385⟩,⟨⟨(R Z551 u44 44),Z3372,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1187,Z3982,Z1187,Z1187⟩,Z1783,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u7 Z695 7),Z3566,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,Z4081,Z1383,Z1383⟩,(R u70 Z1946 70),Z2690⟩⟩,⟨⟨⟨Z187,Z2896,Z187,Z187⟩,⟨Z925,Z3784,Z925,Z925⟩,Z1541,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u65 Z399 65),(R Z3262 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3922,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,Z2410⟩,⟨⟨Z578,Z3424,Z578,Z578⟩,⟨(R u57 (R u26 Z1225 26) 57),Z4004,(R u57 (R u26 Z1225 26) 57),(R u57 (R u26 Z1225 26) 57)⟩,(R Z1823 u44 44),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3598,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1408,Z4103,Z1408,Z1408⟩,(R u7 Z1978 7),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z3831,Z954,Z954⟩,Z1563,(R Z2272 u106 106)⟩,⟨⟨Z477,Z3305,Z477,Z477⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,Z1693,Z2430⟩,⟨⟨Z616,Z3470,Z616,Z616⟩,⟨(R u26 Z1290 26),Z4024,(R u26 Z1290 26),(R u26 Z1290 26)⟩,Z1846,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,⟨Z1449,Z4134,Z1449,Z1449⟩,Z2022,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z821 65),Z3710,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u26 Z1487 26),Z2062⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z994,Z3882,Z994,Z994⟩,Z1587,Z2363⟩,⟨⟨Z519,Z3327,Z519,Z519⟩,⟨(R u71 Z1155 71),Z3968,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,Z2475⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4065,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1909 6),(R u50 Z2662 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2881 u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3758,Z898,Z898⟩,Z1517,Z2170⟩,⟨⟨Z368,(R (R (R Z3233 u59 59) u61 61) u64 64),Z368,Z368⟩,⟨(R u117 Z1037 117),Z3906,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1622,Z2389⟩,⟨⟨Z559,Z3378,Z559,Z559⟩,⟨Z1194,Z3988,Z1194,Z1194⟩,Z1794,(R u50 Z2544 50)⟩,⟨⟨(R u7 Z703 7),Z3572,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u26 Z1387 26),Z4087,(R u26 Z1387 26),(R u26 Z1387 26)⟩,(R u70 Z1951 70),(R Z2694 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2902,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3791,Z931,Z931⟩,Z1546,Z2254⟩,⟨⟨(R u26 Z424 26),Z3293,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u6 Z1077 6),Z3928,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨Z586,Z3432,Z586,Z586⟩,⟨(R u57 Z1232 57),Z4010,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1829,Z2607⟩,⟨⟨Z746,Z3613,Z746,Z746⟩,⟨Z1418,Z4109,Z1418,Z1418⟩,(R u71 Z1994 71),(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z3839,Z965,Z965⟩,Z1567,Z2289⟩,⟨⟨Z484,Z3309,Z484,Z484⟩,⟨(R u7 Z1120 7),Z3946,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u50 Z1699 50),Z2434⟩,⟨⟨Z625,Z3477,Z625,Z625⟩,⟨(R (R u26 Z1294 26) u58 58),Z4030,(R (R u26 Z1294 26) u58 58),(R (R u26 Z1294 26) u58 58)⟩,Z1850,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z784,Z3654,Z784,Z784⟩,⟨(R Z1453 u61 61),Z4139,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2033,Z2811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2178986 ok2178986)
