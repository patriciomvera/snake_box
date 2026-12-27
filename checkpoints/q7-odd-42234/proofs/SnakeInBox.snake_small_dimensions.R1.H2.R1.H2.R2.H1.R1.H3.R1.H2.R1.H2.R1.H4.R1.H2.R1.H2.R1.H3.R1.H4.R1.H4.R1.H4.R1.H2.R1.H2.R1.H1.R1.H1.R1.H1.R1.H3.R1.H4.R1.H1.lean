import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2438090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792364093) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 139100906021037) (lf 51683154018330)) (node (node (lf 1433745) (lf 3326221) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 128655746220096) (lf 129205167055019) (lf 129205167055019)) (lf 292766964886405152) (lf 9445746397716005126304)) (node (node (lf 101715094462613) (lf 3293515) (lf 101715094462613) (lf 101715094462613)) (lf 3691421747) (lf 3837319128084159971336) (lf 7047258153)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362543145) (lf 16040730831) (lf 139104127590605))) (node (node (node (lf 1220741) (lf 2089087) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 8389369933)) (node (node (lf 1450129) (lf 3195163) (lf 1450129) (lf 1450129)) (node (lf 3984766962290204688420) (lf 1966170) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 7121298999747529801888) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 1663051) (lf 1080992018976014504)) (node (node (lf 123708011454623) (lf 13422878792) (lf 123708011454623) (lf 123708011454623)) (lf 833265998702641304) (lf 132505178595529) (lf 132507192090855))) (node (node (node (lf 79791760605864921497911300) (lf 141304359002337) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 125356405981236) (lf 57727649128487) (lf 57727649128487)) (lf 96111964126363120197550110) (lf 12913153249393756454942)) (node (node (lf 3556974613) (lf 3162411) (lf 3556974613) (lf 3556974613)) (node (lf 3154468903) (lf 138553901154406) (lf 3154468903) (lf 3154468903)) (lf 5167980613) (lf 1062977070777794724)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 30239992635415) (lf 7315497035) (lf 131407546245323)) (node (node (lf 3422871587) (lf 17046757502) (lf 3422871587) (lf 3422871587)) (lf 104466222637226) (lf 1827033) (lf 9372026984762366017742))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123428) (lf 139650191573046) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 436900846807679008)) (node (node (lf 10671562903) (lf 3244351) (lf 10671562903) (lf 10671562903)) (lf 8781505959783715651750) (lf 12027736546106338197510) (lf 128108608413863)) (node (node (lf 2080595991) (lf 1089626) (lf 2080595991) (lf 2080595991)) (lf 35737953558581) (lf 15906611405) (lf 13429788191944845393964)) (node (node (lf 55528894341157) (lf 1187930) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 729113) (lf 132507057856689)))) (node (node (node (node (lf 548883) (lf 68726725247036) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 109961363914776) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472885) (lf 68725987057755)) (node (node (lf 1695879) (lf 3260687) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 13422510152) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744829) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 53330676293663) (lf 10201653272) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719541) (lf 14966972615) (lf 9298226494919463764140))) (node (node (node (lf 73735) (lf 8523595838) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 125355600674856) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 138553499295948)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 15906218155) (lf 126458870415456) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 486445941139456068)) (node (node (lf 1286173) (lf 3309935) (lf 1286173) (lf 1286173)) (lf 270245118056103956) (lf 58829979639883) (lf 61030211084331)) (node (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 34638710399019) (lf 132506252353741) (lf 140203907735783))) (node (node (node (lf 7379454313395251101828) (lf 141304358772929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174995301750325284) (lf 138550545711156) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691405487) (lf 140202833862863)) (node (node (lf 85772108734596) (lf 3178801) (lf 85772108734596) (lf 85772108734596)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 61029808365639)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 252231819058266134) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 3615787041520735256611) (lf 11275477032) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 104466155389082) (lf 14967054487) (lf 9372026984762097385646))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 123157785346106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 141302345490653)) (node (node (lf 1253401) (lf 3195205) (lf 1253401) (lf 1253401)) (lf 11215841098488869093392) (lf 15503843527) (lf 1071984270166769830)) (node (node (lf 6375596055) (lf 15301910628) (lf 6375596055) (lf 6375596055)) (lf 35737953558569) (lf 5436465223) (lf 132507057873101)) (node (node (lf 99517145063587) (lf 15302008932) (lf 99517145063587) (lf 99517145063587)) (lf 68723570810925) (lf 5973286937) (lf 141303419314385)))) (node (node (node (node (lf 1335431) (lf 141304224522429) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 126454038577176) (lf 56628540203047) (lf 56628540203047)) (lf 139100905971869) (lf 6241869853)) (node (node (lf 927837191354318982) (lf 3227925) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 128656283091016) (lf 4094009387) (lf 4094009387)) (lf 141300197744817) (lf 6913024067)) (node (node (lf 7969822190145161560200) (lf 3277151) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 128107132035269) (lf 128108608430249)) (node (node (lf 53330676293657) (lf 12080701492) (lf 53330676293657) (lf 53330676293657)) (lf 106115288719513) (lf 1712209) (lf 61030076833871))) (node (node (node (lf 1122439) (lf 141304358756543) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 138549740404776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823350956063) (lf 1826911)) (node (node (lf 225194276496244755) (lf 3178789) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 130307766132901)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 103366442524836) (lf 12175328519692063703115) (lf 61030076801099)) (node (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 32439015923739) (lf 8855446076609906966672) (lf 140203907735727))) (node (node (node (lf 368669) (lf 141303419248833) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 109963377180726) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 1144037465621381278)) (node (node (lf 17044108140563) (lf 3309873) (lf 17044108140563) (lf 17044108140563)) (lf 12819243183) (lf 125358017388676) (lf 495453140528414790)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 105015777091735) (lf 13758980293) (lf 68726792478821)) (node (node (lf 93469629776035) (lf 12215001142) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026781) (lf 14966907031) (lf 132507192107185))) (node (node (node (lf 253959) (lf 3211529) (lf 253959) (lf 253959)) (node (lf 10994520702001000833058) (lf 16107651130) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356260897) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 3211591) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 40136939708425) (lf 1908841)) (node (node (lf 12819112095) (lf 15704563818) (lf 12819112095) (lf 12819112095)) (lf 3825655833) (lf 6375989323) (lf 130307900350637)) (node (node (lf 99517413531813) (lf 15704662122) (lf 99517413531813) (lf 99517413531813)) (lf 95509714816837451367415836) (lf 123709622395033) (lf 9445818464107210014896)))) (node (node (node (node (lf 172037) (lf 140754468700348) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 139648178307096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9298023808194401632412) (lf 8389402717)) (node (node (lf 401425) (lf 3211543) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 15033172058) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 106993846205060452603936802)) (node (node (lf 50031738707987) (lf 3178861) (lf 50031738707987) (lf 50031738707987)) (lf 33538661834789) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 106113677910173) (lf 12483354682) (lf 106113677910173) (lf 106113677910173)) (lf 101716973658265) (lf 12396644407632502292496) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 140754602934462) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 105565196386356) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 69825498701903)) (node (node (lf 1946329107) (lf 3162407) (lf 1946329107) (lf 1946329107)) (node (lf 3288719403) (lf 138553766936676) (lf 3288719403) (lf 3288719403)) (lf 4899512387) (lf 129757943210148)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 846777897163456660) (lf 15705161931) (lf 495455339820105770)) (node (node (lf 2885984291) (lf 1966215) (lf 2885984291) (lf 2885984291)) (lf 270248416591036442) (lf 6174736404) (lf 140203773485263))) (node (node (node (lf 1417361) (lf 1157564758318907584) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 126456051843126) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 436900847076180048)) (node (node (lf 10256524826167014998022) (lf 3178809) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16040452267) (lf 56630151028807) (lf 495453140528185382)) (node (node (lf 2214846491) (lf 12885991488) (lf 2214846491) (lf 2214846491)) (lf 101167352037526) (lf 14832771277) (lf 68726792478765)) (node (node (lf 55528894275619) (lf 12886089792) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 794713) (lf 141303419363537))) (node (node (node (lf 647199) (lf 3195149) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 12885639232) (lf 129204227498147) (lf 129204227498147)) (lf 292768064666533936) (lf 123709622460577)) (node (node (lf 3246879176145877778440) (lf 3162443) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 132504104607913) (lf 44535120437257) (lf 7047274569)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 31339638497305) (lf 7449862223) (lf 132507057823949)) (node (node (lf 6641602578041397330052) (lf 16912621692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 51683221266506) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 548869) (lf 8389492828) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 100065759117336) (lf 30239321546787) (lf 30239321546787)) (lf 139100906021021) (lf 1810525)) (node (node (lf 1695889) (lf 3162383) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 16107700288) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 9445746397715736690848)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (lf 3959857203) (lf 3837319128084159954952) (lf 57731139051561)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 4362543129) (lf 13893198023) (lf 139104127590573))) (node (node (node (lf 1351813) (lf 69826438225983) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 8389369885)) (node (node (lf 1712273) (lf 3244315) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 16912449626) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 59930430971973)) (node (node (lf 10604478619) (lf 3162479) (lf 10604478619) (lf 10604478619)) (lf 270246767524986916) (lf 50032947060803) (lf 1925227)) (node (node (lf 106113677893785) (lf 737287) (lf 106113677893785) (lf 106113677893785)) (lf 864792845495894168) (lf 132506252353743) (lf 140203907735787))) (node (node (node (lf 110512261243017) (lf 141304359002305) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 126455917625396) (lf 26940786647049) (lf 26940786647049)) (lf 96114251527134608856825886) (lf 15101321423)) (node (node (lf 3557007381) (lf 3195179) (lf 3557007381) (lf 3557007381)) (node (lf 4228243499) (lf 139653412798566) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 1892455)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 34638307581975) (lf 5436448837) (lf 131407546245291)) (node (node (lf 6644097059) (lf 10200743953) (lf 6644097059) (lf 6644097059)) (lf 104466222637210) (lf 1777863) (lf 9372026984762366017710))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 436899747296051232)) (node (node (lf 12282175639) (lf 3277119) (lf 12282175639) (lf 12282175639)) (lf 1450033) (lf 13893181639) (lf 131407143297191)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 31339772813353) (lf 8707854109071898132676) (lf 13429788191944442740780)) (node (node (lf 88253503491431971867082756) (lf 15033171985) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723839311925) (lf 6510288969) (lf 141303419347153)))) (node (node (node (node (lf 548899) (lf 68726725247036) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 10201284632) (lf 56628540153895) (lf 56628540153895)) (lf 139101174472877) (lf 53332555816989)) (node (node (lf 1433759) (lf 3293455) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 6778806339)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 114912455614601) (lf 128108608659625)) (node (node (lf 35736342732825) (lf 11274616839) (lf 35736342732825) (lf 35736342732825)) (lf 101717107974313) (lf 16040714439) (lf 9298240007367613317292))) (node (node (node (lf 188423) (lf 69826371108926) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 126455112319016) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 123160135041180)) (node (node (lf 1812127763) (lf 3244321) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 128657893703776) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 486445941139456036)) (node (node (lf 2214830107) (lf 3342703) (lf 2214830107) (lf 2214830107)) (lf 270246767524872212) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 34638710399003) (lf 132506252353737) (lf 132507192058063))) (node (node (node (lf 237585) (lf 141304224686305) (lf 237585) (lf 237585)) (node (lf 3837174991453258285064) (lf 139650057355316) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691405471) (lf 140202833862815)) (node (node (lf 98966248267908) (lf 3211569) (lf 98966248267908) (lf 98966248267908)) (node (lf 7449600047) (lf 16913399932) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 61029808365607)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 279253966913847318) (lf 7315497029) (lf 129758144315562)) (node (node (lf 11208532131) (lf 12080021521) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 1827015) (lf 9372022478413690945710))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 123710025179297)) (node (node (lf 18143619768341) (lf 3227973) (lf 18143619768341) (lf 18143619768341)) (lf 11215908654132681342992) (lf 1035941177416278150) (lf 127558852591782)) (node (node (lf 6375858207) (lf 15435874309) (lf 6375858207) (lf 6375858207)) (lf 35737953558553) (lf 6376005711) (lf 132507057873069)) (node (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810909) (lf 15101272265) (lf 141303419314353)))) (node (node (node (node (lf 10872733828) (lf 139104127525053) (lf 10872733828) (lf 10872733828)) (node (lf 88858040197222780681601030) (lf 128653061865496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084401006900703232156) (lf 68725718605901)) (node (node (lf 1187857) (lf 3277077) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 16107765832) (lf 7315234859) (lf 7315234859)) (lf 141300197744801) (lf 6913024035)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (lf 92484965266054652776169490) (lf 128107668906181) (lf 132506789388489)) (node (node (lf 87045020344130017658339344) (lf 12214255623) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 101717107875993) (lf 53331750412361) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 140203773386943) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 139649252048936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 34638576148527) (lf 53332690034767)) (node (node (lf 1220629) (lf 3195173) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 128108474179749)) (node (node (lf 2214830101) (lf 57349) (lf 2214830101) (lf 2214830101)) (lf 103366442524820) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 8265006124671490523280) (lf 15704342535) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 279256166205636650) (lf 5973254165) (lf 140203773485287))) (node (node (node (lf 630813) (lf 1157564759124345056) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 12214550582) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 1843297)) (node (node (lf 30238247673875) (lf 3195187) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 1026932878649892996) (lf 495453140528414758)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 105015642742935) (lf 14832738507) (lf 59930565189709)) (node (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 122060287819926) (lf 141303419363561))) (node (node (node (lf 385031) (lf 3227913) (lf 385031) (lf 385031)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 35738356162593) (lf 123709890961569)) (node (node (lf 2066179465188917542920) (lf 3227975) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 106114751766697) (lf 48933703852103) (lf 7047274597)) (node (node (lf 14966595743) (lf 1966085) (lf 14966595743) (lf 14966595743)) (lf 35737953542185) (lf 7449731147) (lf 139104127639757)) (node (node (lf 125905692598437) (lf 1966097) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 52233044189259) (lf 8892402629997261095088)))) (node (node (node (node (lf 303109) (lf 1153060608667254972) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 98967321215016) (lf 96218610196643) (lf 96218610196643)) (lf 9298010295745849426076) (lf 6510321693)) (node (node (lf 663569) (lf 3227927) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 15301640282) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3195245) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661834773) (lf 8560262138234951729288) (lf 1080992019110461608)) (node (node (lf 123705863954589) (lf 12885426183) (lf 123705863954589) (lf 123705863954589)) (lf 106115288604825) (lf 114912858317001) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 1153061708313116862) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 109963242962996) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 69825498701855)) (node (node (lf 3556941843) (lf 3211559) (lf 3556941843) (lf 3556941843)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 1499191) (lf 1679437) (lf 495455339819909162)) (node (node (lf 3422855203) (lf 16912449543) (lf 3422855203) (lf 3422855203)) (lf 279255615845777434) (lf 5906137108) (lf 140203773485231))) (node (node (node (lf 1679505) (lf 1157563658807279808) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 128655075131446) (lf 128105521160357) (lf 128105521160357)) (lf 105015911309471) (lf 3579091739248066953248)) (node (node (lf 10256632915856673923078) (lf 3178813) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 12819226791) (lf 56630151012419) (lf 495452590436827174)) (node (node (lf 2214846487) (lf 13422362629) (lf 2214846487) (lf 2214846487)) (lf 855785096552431766) (lf 15906513101) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 13422362641) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 6510288921) (lf 141303419363505))) (node (node (node (lf 647215) (lf 3244301) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 123158187999296) (lf 129205167038635) (lf 129205167038635)) (lf 292768064666533920) (lf 9445746397716005191888)) (node (node (lf 3246879176145877762056) (lf 3195211) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 7084346957107568115856) (lf 3837319128084159971396) (lf 7047274537)) (node (node (lf 12819095703) (lf 17046683653) (lf 12819095703) (lf 12819095703)) (lf 3825639465) (lf 14027448523) (lf 132507057823917)) (node (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 51683221266458) (lf 811059))))) (node (node (node (node (node (lf 548871) (lf 8389492796) (lf 548871) (lf 548871)) (node (lf 56627600613411) (lf 102264782405656) (lf 56627600613411) (lf 56627600613411)) (lf 106115557138605) (lf 6510321755)) (node (node (lf 1302663) (lf 3211535) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 138551351017536) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (lf 3557187619) (lf 114912455614661) (lf 7047028777)) (node (node (lf 35736342749209) (lf 1187975) (lf 35736342749209) (lf 35736342749209)) (lf 3825541145) (lf 14966972619) (lf 8855504637150434525356))) (node (node (node (lf 1613957) (lf 8523726942) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 11275026472) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 139103322218701)) (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 17046683738) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 59930430971941)) (node (node (lf 12483526811) (lf 3244399) (lf 12483526811) (lf 12483526811)) (lf 270246767524986900) (lf 58829979623499) (lf 61030211084387)) (node (node (lf 123705863938201) (lf 1106010) (lf 123705863938201) (lf 123705863938201)) (lf 864792845361676440) (lf 123709085556937) (lf 132507192090831))) (node (node (node (lf 6198790635083801870468) (lf 141304358904033) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 128654940913716) (lf 57727649128457) (lf 57727649128457)) (lf 96114251522628260181950494) (lf 17114603743)) (node (node (lf 83417800140907063963435012) (lf 3260715) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 16108044394) (lf 7449468971) (lf 7449468971)) (lf 6778593349) (lf 57731273482279)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 279253966913945638) (lf 6241787981) (lf 130857723322570)) (node (node (lf 3422904355) (lf 10201735192) (lf 3422904355) (lf 3422904355)) (lf 855787295844155546) (lf 1777815) (lf 8855513644349823500462))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 123710025212121)) (node (node (lf 12282224791) (lf 3309887) (lf 12282224791) (lf 12282224791)) (lf 35737416622121) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 31339772813337) (lf 1695823) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 15033573472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311917) (lf 53332287234073) (lf 141303419347121)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224653533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724199971) (lf 123155503644696) (lf 30239724199971) (lf 30239724199971)) (lf 139101174472861) (lf 6241869901)) (node (node (lf 1695903) (lf 3326223) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (lf 141300197744825) (lf 6778806307)) (node (node (lf 7969822186296669536392) (lf 3162463) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 128107668906183) (lf 132506789404873)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 101717107974297) (lf 16040845519) (lf 1957999))) (node (node (node (lf 319495) (lf 141304358887647) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 128654135607336) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 138553499295900)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 16107962464) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 468429893160960036)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 103915996881045) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064487963) (lf 8265082710607389065360) (lf 132507192058031))) (node (node (node (lf 368657) (lf 141304224686273) (lf 368657) (lf 368657)) (node (lf 3837174995301750325256) (lf 102266795671606) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117051) (lf 17114587343)) (node (node (lf 98966516703364) (lf 3244337) (lf 98966516703364) (lf 98966516703364)) (node (lf 11879702699) (lf 17047617662) (lf 11879702699) (lf 11879702699)) (lf 112163609419908) (lf 56631493189671)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 279253416822489110) (lf 7315628109) (lf 130857655943338)) (node (node (lf 11476967587) (lf 12080783412) (lf 11476967587) (lf 11476967587)) (lf 35738222026805) (lf 1826967) (lf 141303419363565))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 126456320278586) (lf 58827831877675) (lf 58827831877675)) (lf 9371806279240076607646) (lf 141302345490641)) (node (node (lf 18143619768329) (lf 3342661) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783081) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 15436128358) (lf 10805829787) (lf 10805829787)) (lf 4362543159) (lf 7449747535) (lf 139104127639781)) (node (node (lf 99517413499043) (lf 15436226662) (lf 99517413499043) (lf 99517413499043)) (lf 95507501207548606221221916) (lf 15101272217) (lf 132506789224625)))) (node (node (node (node (lf 1089541) (lf 140754468831452) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 16107372568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 68725718605853)) (node (node (lf 139273) (lf 3326229) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 138551887888456) (lf 3288703013) (lf 3288703013)) (lf 106115557171377) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 87046200935750735069642768) (lf 12214919222) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115288703145) (lf 53331750395977) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 140754603065566) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 100067638165556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 34638576148511) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3227941) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 441393450110713923) (lf 130307497435301)) (node (node (lf 4093911069) (lf 1105925) (lf 4093911069) (lf 4093911069)) (lf 101167217803412) (lf 13826097355) (lf 61030076604459)) (node (node (lf 1335331) (lf 15704580202) (lf 1335331) (lf 1335331)) (lf 279256166205636634) (lf 6241689621) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 1157564759124345024) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 123157516910646) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117039) (lf 53332690051105)) (node (node (lf 30238650343447) (lf 3227955) (lf 30238650343447) (lf 30238650343447)) (lf 11745452199) (lf 1630279) (lf 4058752127208773959718)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104465954168998) (lf 15906480331) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 12483436602) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 1777753) (lf 132507192074449))) (node (node (node (lf 647175) (lf 3260681) (lf 647175) (lf 647175)) (node (lf 10994736881380318609451) (lf 139650460008506) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35738222010401) (lf 141302345474257)) (node (node (lf 3246879176145877778452) (lf 3260743) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132503030833321) (lf 44535120453641) (lf 57731273498697)) (node (node (lf 10671579287) (lf 1966213) (lf 10671579287) (lf 10671579287)) (lf 35737953542169) (lf 6375989319) (lf 139104127639725)) (node (node (lf 125906229469349) (lf 1966225) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 52233044189211) (lf 9445818464107209818288)))) (node (node (node (node (lf 565253) (lf 139104060407996) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808193998979228) (lf 68725987057741)) (node (node (lf 1187977) (lf 3277079) (lf 1187977) (lf 1187977)) (node (lf 7315234853) (lf 15435874394) (lf 7315234853) (lf 7315234853)) (lf 106115288670369) (lf 59930162520133)) (node (node (lf 10404368998033204142098) (lf 3244397) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 29140480991253) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 106113677910169) (lf 12886007872) (lf 106113677910169) (lf 106113677910169)) (lf 864792845495992488) (lf 132505178595533) (lf 13503516619794991923246))) (node (node (node (lf 79790579942186610048679940) (lf 140203706269886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 22542605918217) (lf 12080332852) (lf 22542605918217) (lf 22542605918217)) (lf 69823216672815) (lf 69825364451407)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (lf 5167947843) (lf 127558718357668)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 34638441930791) (lf 5167996997) (lf 486447590205374506)) (node (node (lf 6644080675) (lf 16912539772) (lf 6644080675) (lf 6644080675)) (lf 105016045559979) (lf 6174572564) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 101716705222793) (lf 16107618358) (lf 101716705222793) (lf 101716705222793)) (lf 140200551866551) (lf 436900847076180000)) (node (node (lf 10256632915856606773254) (lf 3195197) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 16040452263) (lf 12027628456416746422278) (lf 131407277777095)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 104465886920854) (lf 14832738501) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 13422960712) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 729161) (lf 132507191877809))) (node (node (node (lf 9961593105864873607174) (lf 3260685) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 125357211287616) (lf 102816082649251) (lf 102816082649251)) (lf 292768064666468384) (lf 8302034753247350751392)) (node (node (lf 88520954929301) (lf 3244363) (lf 88520954929301) (lf 88520954929301)) (lf 8855234388183685070992) (lf 3246987285079943315464) (lf 57731273269289)) (node (node (lf 14966579351) (lf 17046741118) (lf 14966579351) (lf 14966579351)) (lf 3825639449) (lf 14027448519) (lf 139104396091597)) (node (node (lf 8412526040113556504708) (lf 17046839422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 423388948615217178) (lf 802866))))) (node (node (node (node (node (lf 286739) (lf 8389361724) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 105563317338136) (lf 30239724216359) (lf 30239724216359)) (lf 106115557138589) (lf 53332555817037)) (node (node (lf 1433735) (lf 3244303) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 139650862661696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 6913040483)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 128106595147973) (lf 132506789404901)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 94298575369917379513745432) (lf 16040714443) (lf 9298240007368015970476))) (node (node (node (lf 1105927) (lf 8523726910) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 123156577386536) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 139103322218653)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 12684992683) (lf 125359358771296) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 59930162274341)) (node (node (lf 12483543195) (lf 3285391) (lf 12483543195) (lf 12483543195)) (lf 252230719546621972) (lf 50033081278531) (lf 61030211084363)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 1531963) (lf 132505178579145) (lf 132507192090799))) (node (node (node (lf 7379382255801213173892) (lf 141304358904001) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 2066251531580122365960) (lf 16107601972) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405495) (lf 15101321375)) (node (node (lf 99516339658901) (lf 3309867) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 6778626117) (lf 61029942616103)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 279253966913945622) (lf 7315529805) (lf 130857723322538)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 103366643761306) (lf 14967054535) (lf 9372026984762365821102))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 12482986042) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 123710025212113)) (node (node (lf 819742003801809030) (lf 3350935) (lf 819742003801809030) (lf 819742003801809030)) (lf 35737416605737) (lf 15503794375) (lf 130857454854310)) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (lf 3825655861) (lf 5436465227) (lf 139104396091627)) (node (node (lf 88255274414894044026257412) (lf 15301640209) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723839311901) (lf 6510288921) (lf 132507057660081)))) (node (node (node (node (lf 1335429) (lf 141304224653501) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 125354526933016) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971885) (lf 8389369947)) (node (node (lf 1695919) (lf 3178773) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 126457259802696) (lf 3020251173) (lf 3020251173)) (lf 106115691323553) (lf 7181492323)) (node (node (lf 7969822190145161576584) (lf 3244383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 128106595147913) (lf 132506789404841)) (node (node (lf 53330676293661) (lf 12080021511) (lf 53330676293661) (lf 53330676293661)) (lf 106115288719529) (lf 8781650092566125297862) (lf 69826438324327))) (node (node (node (lf 581639) (lf 141304358887615) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 16107503656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823350956079) (lf 138553297830044)) (node (node (lf 3422773267) (lf 3326241) (lf 3422773267) (lf 3422773267)) (node (lf 15906250925) (lf 138553498501216) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 486445941139210276)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 846777897163456660) (lf 12175328513094859710530) (lf 59930564976683)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576115739) (lf 8855378520966094717072) (lf 140203907735759))) (node (node (node (lf 630801) (lf 141304224555201) (lf 630801) (lf 630801)) (node (lf 3837174995301750308872) (lf 105565330604086) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691372719) (lf 17114587295)) (node (node (lf 1237015) (lf 3260721) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 139654889193596) (lf 11879702695) (lf 11879702695)) (lf 125357748953220) (lf 61029808136231)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 105015777091751) (lf 14027432139) (lf 1941613)) (node (node (lf 11476983971) (lf 12214255633) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 1630359) (lf 132507192107217))) (node (node (node (lf 647185) (lf 3178761) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 128655343566906) (lf 58827831894059) (lf 58827831894059)) (lf 1581121) (lf 123710025113761)) (node (node (lf 48930482233367) (lf 3162439) (lf 48930482233367) (lf 48930482233367)) (lf 132503030849705) (lf 44535120453701) (lf 130857387475110)) (node (node (lf 10805829783) (lf 15704342533) (lf 10805829783) (lf 10805829783)) (lf 3825655849) (lf 5302214727) (lf 130307900350669)) (node (node (lf 125906229436579) (lf 15704342545) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 14564270233) (lf 9445818464107210014928)))) (node (node (node (node (lf 73733) (lf 140754468831420) (lf 73733) (lf 73733)) (node (lf 88859811120685952419553286) (lf 138548666662936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 9298023808194401697948) (lf 6510321741)) (node (node (lf 270353) (lf 3162391) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 139651399532616) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3309923) (lf 50031738740763) (lf 50031738740763)) (lf 31339638579221) (lf 7969930299079227113608) (lf 128108474212521)) (node (node (lf 87046201075363972919820304) (lf 12482723847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115288703129) (lf 12396576851988690042896) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 140754603065534) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 102266661453876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823216705591) (lf 53332690034719)) (node (node (lf 1677893651) (lf 3309861) (lf 1677893651) (lf 1677893651)) (node (lf 1433647) (lf 16107995236) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 129757943210180)) (node (node (lf 6241394717) (lf 1089543) (lf 6241394717) (lf 6241394717)) (lf 103366241058964) (lf 15705145547) (lf 495455339820105802)) (node (node (lf 2617548835) (lf 1966087) (lf 2617548835) (lf 2617548835)) (lf 279256166205571098) (lf 6174736452) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 1157564759124213952) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 125356540198966) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 53332555735073)) (node (node (lf 30238650327059) (lf 3309875) (lf 30238650327059) (lf 30238650327059)) (lf 12819226795) (lf 56629748359235) (lf 468430992672604198)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 104465954168982) (lf 14027432133) (lf 68726792478797)) (node (node (lf 55528088969251) (lf 12885426193) (lf 55528088969251) (lf 55528088969251)) (lf 33539064504349) (lf 6510288969) (lf 132507192074417))) (node (node (node (lf 385055) (lf 3178765) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 109964048269376) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 123709890896033)) (node (node (lf 3246879172297385738248) (lf 3342663) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132504104607917) (lf 48933166964745) (lf 57731273498665)) (node (node (lf 12819095707) (lf 16912449541) (lf 12819095707) (lf 12819095707)) (lf 4362543157) (lf 7449731143) (lf 139104396091621)) (node (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 51133398212635) (lf 9445818464106941382832)))) (node (node (node (node (lf 1122437) (lf 1153060608667254972) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 68725987057693)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 15704342618) (lf 7315365933) (lf 7315365933)) (lf 141300197630113) (lf 59930162520101)) (node (node (lf 10404369013426501156891) (lf 3309933) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 33538930286629) (lf 8560262142083443753096) (lf 1080992019110232232)) (node (node (lf 123705863954585) (lf 13422362631) (lf 123705863954585) (lf 123705863954585)) (lf 864792845495992472) (lf 123709085573321) (lf 13503584176538449985582))) (node (node (node (lf 79791760533807327459983364) (lf 141304359002353) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (lf 69823216672799) (lf 69825364451359)) (node (node (lf 1946361877) (lf 3309863) (lf 1946361877) (lf 1946361877)) (node (lf 7449485359) (lf 16108011622) (lf 7449485359) (lf 7449485359)) (lf 6778560579) (lf 129757741613220)) (node (node (lf 3394471143134332141588) (lf 1089553) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 34638307680295) (lf 6241755211) (lf 495454789460115498)) (node (node (lf 2886000675) (lf 17046683655) (lf 2886000675) (lf 2886000675)) (lf 103916399583387) (lf 50583441014804) (lf 140203773452463))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 6789194545579406164104) (lf 138550679928886) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 436900847076114464)) (node (node (lf 100615985504407) (lf 3277117) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 12027736546106405347334) (lf 131407277777063)) (node (node (lf 6375612447) (lf 737285) (lf 6375612447) (lf 6375612447)) (lf 1515577) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 55528894308389) (lf 737297) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 5973286937) (lf 141303419347177))) (node (node (node (lf 1302673) (lf 3293453) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 126456722931776) (lf 129204361715875) (lf 129204361715875)) (lf 292768064398032928) (lf 9445746397716005191840)) (node (node (lf 84122774184073) (lf 3260747) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320592) (lf 3837319124235667931144) (lf 7047258185)) (node (node (lf 14966841503) (lf 139271) (lf 14966841503) (lf 14966841503)) (lf 35737953443865) (lf 14966989007) (lf 139104396091565)) (node (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021045) (lf 50583642390554) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p2438090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8a62ac74f163d2cbe05180a1107e2cba629c6050b6d3146112835c90ef21dc02a4c4f8796201a626c3d9100d312e133822513a131264f28c478c32200a622c6ff18652bce20f83c090bf217c5794c43883e0f2c2534c418ea2200a61fc0c10b7130f63fc89f498771d3c4014c3987c6201a61bc303186b03041924c33898a1aa2618c07d0f3a222c489892891f324bc47c44178aa2134220ac41700c610525d7c5a9175d30be1c78c2d844a099a5acc40d16b130ae2ad85570d6d30a611486ea984f1eb411486e6984b0e3c1aa4c1f983e308e31287811029307e5b78c1e9843069c313867e983f205440b862716b13076588853497f713a45fd4c1b8ac201a43138788983315742664c178aba134260ac7ad0fed304e02c805b01461e243fc4c1186f2303e01d80fa981b1ebc2d087f697f3114c41c4beb873606a40874bdd8be21a0a5b3c40906652d6e27286e496832cc45ad85d51682255c5ee888d1286007400c85d912c606a42de86030d0a16ac4b94b4196622d045adc5dd12b52d0659880cf111a250c2f785d912c62fac5ad894b16ce251c1c0846f17ba007400d8019002e2fe41ce89730b562d5c2de824b12a6180c1008b4117ef190c33d4beb97ee2cc25adc01d003216ec5ad888d128617bc5b389470702033c49e8935002a2fdc5f5896b09ce174c2ec801312c6190c323809112e61eb41148c0b8e1a1b9a5f5cb67128e033c00d80171816253c5f5835896b72d6c5984beb8402092a5adc88d128617bc1c6894f16ce251c1c080cf127a24d45fb8c0b12d6139c2e985d917d6258c3728b5b12e5302e5b389470036005c105824a97ef22344a185ef16ce251c067893d126a1bc437d897312d6176427389630dca174c5adc7ad0f562d6a5b3cb6712b617745984b8f829a15845c74b6996d2253a5f0c2f909452d9e5f0888d1286010c06780150bde2d9c5fb4c0986ce2da25b3c88d12862f844a5801b00320d7c5b34bed8bb216ea5f0cbe112c617645984be1911a250c0678043073217bc087819f17c21bc45f64be197c2147433785d297c324f449a801517c1301e10d8264980b08741ac4c03844a0d62600c78d104d2ffe3218bfd89c6174a5fdc7ab0dc92fe6067801b0032005c193824b060208041ac894e97ef043c086814901992fd63c6882496cf0e4c5b3894e97e71c3c3f94bf184021bba5f7c22b06b12fb638b871117852fae37889730e261c345e14be984020d125f3c96f0ea2259a5f2c2bf08fd2f8e158806897c3004c27181e9012209a4167826497bb2f745984bdf885a209a5eec9730bb2258c425895f12ee007400c860f0b792d3e1e58b4e97b710b44144bc3978625aa471c07d0882222449388e297b307d45ebc7150d71237649888dc97ab2d5c4a94bd3884e20a25e4c411081e2f225e8c1f50e2a2f3e3b286b8972315ac5c84bcd872a2dda5e5c39516b92f263be8068921b24bc4864bc785da12825ddc01d00322eea5e2c3f306612f0e5a3896697831bc43724bbf872a0be4250488d8bc22cc2436c07d10da22325dec3d907692eee30c85be97730fe440c4bb78ef201a25dac79910492ece3a7880497631df43fc4baf8ef21fe25d6c77d171d2eae2298b6097531a1c3684ba78d0e1b5a5d2c44706ad2e8e11286e6974311741e14b9f8c9a2e763de88349737139c3724b998f36209a5cbc2db01212e5631e879510552e4e31c8661172315b44124b8f8efe01a25c6c78f0db52e2e1848344913f24bc44f4b898c6220a25c3c17f08d52e164148579104d2e0e03e811d110a228649888a09703125c1e14b7f87f20f0a5bec41f10512dee204881896f310241c484a496ef0be42544b7587fe0f0a5b9c68f0da52dc61e9880696df1e0c0344b6d8c6220925b5c7a9106d2da600d801916cf0c041934b65889a2baa5b1c63510512d861c4835696bf2d544a54b5d85f212aa5adc64701212d66205806896af0c0c5aac01b00320c9a5a9c38b06b12d464258b4f8eee205a5a6c39503ea09825a5c39507e62d225a3c687168d2d260fa8330968f007400d86ac968b18244034b4389b21b4245ec92d11792d061ae893d126a116c22c8090967f210c40a4b3d8eda205a59dc4e70dd52ce600d8017049d23ce49688f2966f1a3c3fe4b358f1e209a599c77710962052595c38916552cc600e80190b752cbe3d487f6965b21242f586450d052c9e00e8017164d2cae20484aa9653102440b4b2789fe15a428148c5914a249c4624b2586060f641914b238aba01a2590c4c50d592c7e34386aa9623154c5884b1d8d7a1ae42af877b00d12c6e35e86b90abe133258ac58b16292c66141874c962f1e843a64b1585be0242589c6890e7d2c462aa8814961f1ebc586c83f10692c2e50680c1147d2c2605985b8960f074c1914b0588c2193c41e4b0384160d12580c86100192bfe05d85b895df00340f08aee95fb100c3b94afb8e8e1d3415a855500d12be64428af780aa218c43c4af590be02ec579c85d00192bc60068aef80aa2174497887695db220c49789048ee71dd43b9806895d70fcc1e14ae9886e209a573c3e310092b962628a8a95c7083c1088ae1801a01f4430893111092b7e442807c95bb0c243fe4adb8726043a56cc21f0dd52b5e11286ea95ab293c1c08a1c95a72b4c527837714692b4e1b3836d14712b4655b86f3157d) (q (ReplayFast.packedGroup 6 0x32ca6a9c303060229326a8c4650c9e20e26a7c6870d122af2441c92f11052f264b48bc9148135363d489f49a971c346954923925e248a6a4c3030645351e22e835c9a8b0f2c4044cd58d0e1bdc66a4d43883e33ba6a0c68f0f1e2de269fc30106ce0d1a69ec9c501c62742621cc43104d34ee06085be9a73131427d4d378f6620d269ac4c50b7d34ce20f88269a031994051809f00ae016c680862b0c5e1a0c698c84b13e934be0ef83269a5b20fc3d48834992f028404f8c969a57028c050874f0ea21fcc3d089f09a53087c3734d278076092a692cc4f0661348e24483309a4300ec27f4ccd883e109c6664d1f8bba16da68ec08300b6073468dc5350e95344e31a88249a03015c02d86030baa34042f585ed0c5e27746878d1313d134660fa870b0d79345e25b85b69a2b109c4134d13938a180c2db84b7199e27344c2877713e926164a089850d7e07bc0094d11983a1d12687c5d51965343638987f89a171b54684c6890d55341e38586b6910f221c03e4d058e0e1ada595c38306e20df44ec89d116562732681c6970ff9340602b805b0c5533fe3bb8ca0997b028c05086f1197933f63c687f499f71e3c4124cf9886e20a2625c3851896272267bc84317f133d6199833703ea0e8a679c07f00ae33c609183c299df033c1a34ced879633ae301880699d3074c3554ce7939230bc4f64ce593e21e8c3fa4ce38f521e8c4f6868f13e13386401878d0e9e1fd266fc3cb0941337622389d499b70c041914cd98f1a20da66bc1df163d199602d80570cca1914315466580b6015c332862a99ab077c3564cd397ea1fd2668c1f504d133361e189d49977176c65d4ccb81820c9a661c68716f3082c369466983be0c8a332c9fd0cca2de44e68ccd13b233444e8830113c219a466186310c06028404f8ccb10262df42534cd18c06334466789c499a3027c04e80e30722043a667c5e1187d332e31885f90ffa209429087310f1a332a666c9e10cd2330c3188603014602842fd88251052044c3c6841f084e27541e188130fea27d2665c74513e12de64f086691986180c4fe863116f2274431880a1013e2f6c41489d9083e10242534cc9816616f2663c0e3021d2de62fd88290226107c5bc4cc580ae250407180c89657028404f8b2a96f3027c5bc89d91052109c5ba89d49987016c02b862e99830f341da4cbf813e02741af8383021e271265ec7f70ff21ea43bb89ed0de627a265dc1910cb932e61f9846c996f077c1954cb5814602843d187670fe932ce26285b699631e343f94caf8dfe2c82656c4b70b7532ae1e5881c9897028404e835f06e2312a654c22b0ddd329e11586ea994b18142dc4ca38c0616e2650c83f102d327e41f8814993b028404e86f10e0209a44e44c9b8f1e1b4264cc309068d325e20f8437094e0fe44ea4c838f1e1b4a63fc389095531263c686d2987b130c3544b0186221ff236ac6d51392077c4e689f10d12175463f8c3d071a2c044e8874f0ea21a9c4fc85b70c0620741ff8add13a930f64f88689187a27e43a88c4513ba17ac6244c3d80ae250406489f10daa27240e981df18fe27144e685d5187a27943808c8903be27340eb81dd03a60cdc4f08c830c0a31f464ac4bf0b6d30f64f886890d36175405180a1013e020403f85eb13ba3114262874f0b6e27d4301884b0d020cdc61e87f50b92191420483ff0e3a11a41d186df06b9324e3a7881c99231d444024c8f84161b5a63fc6d51392077c4e681d313e21a2463f89f90ea20cc462283cb13ba20242f58c8d8c322792580c5ef160131fe36a89c903be27340e985d518fe27142f789dd098a0cd4645c0b30b75321e210834698ff1b5463f89c899070f2c2048c8313b131fe0ef89cd03a60cc41e5840913b231fc6434c898d121d4c26386a8990f175464189e50bd62774642c4c50b75320e1c281910902320612180fa98ff02cc19a4c3d814602843a78c3c98fb260449e8093016e02fc5784c7b8322276263cc3cb06611b5636a89ed03a6028404e808100b231d41318201043e0894143826913e21a6c63a89f518d627f41af89d101460284040807f00b6016463c89d908d610b41a2882706121e344ea87f30fee1e2440783c098f31a241ca89cd18ef0c043fe4c5b86be0d2c1a4842d0602316a63ac70f13e931ce0c580bd01e931c620f835c90c324c44304b01988a2772431c863097e2c02637c18f15f32be403e4c6d930a25040094c6b8146028402d80590f522cbc3c487f298d30a6c14a84808dab1b544fa4c5f86061ff262cc301068d1b560e989f10d121bcc62c86d5139a076462f89fd0f1e260449e80a1013a024c36986d10402098c38c89dd09ae13644128827058e05ac03e888510c621840068c67860e1ff2631c73f0e7215042964c5f907e211c4fc89d90ea22b9a36ac9f118be1a2434d80a30142027402d8059072a0e2c4ec89d118ca27f441f89f90f121d4463186a913ba12dc38c851904c61b543f94c658f1e2f7a631c6890ea2311262fc6890142027412f82010da61e3c4fe883f108a27e44f28751100618244f04c5993e21bcc62c874f0ea21a9c4fc8c5f1029318605e832498bf180c2ea85b698b3074c4f886890d5212dc62c84c513b931761e6847a98b727341ca89d898b3028c050809d0e321fdc13185190dab1e3410084d50da9315e1bb8303079a) (ReplayFast.packedGroup 6 0x38660458650991f2aec5198ac314c21a1c6474e178046008419a4e158fa61f7c3a24e139c26178c2f48a0c9c272a2c708c5e71411383e04e80489c1b2a9c2f38a0e9b4f2a9c3048a9a937326e4401880507b228fc3048a3c983f0a8c3a34b7f91fe18244c14b47806e00d437749ad839a26b24e0c1df164926f619a8333056207ea4dcc9a5100519a618183730cd126d63a282a90e9926c60c8837f090126b615281f893530c24210836916052696534860914cd26860ee8b1e933b213c60f49998de62d1a009c975002526464ac8990931b25444c6498992f226224c1c965130524d64be8934926325c4498492f92ba24ba496c94d1259249e4a28926923725b448d491792d2245a489c949122524064aa890091ff258447f4995888e2dfa048c941012123ee49f88fa8063007c0184027926e009a473c01511cd24e60118da685ff0b3417f4049803e0122022c01f0089011e00f8046807f025401f403d812a00f2020c095008100fe014803e807b00a401e404180520102048c939012100460088090802726e40094991933a004a4c6c995002526264de8012930726a400949359382004a498c9b5002524be4d08012925b264400949279312004a48dc9b10025245e4d680129227263400949019332004a47fc9a5002523ee4c18012810f021c0094085810a004a01bc037002500d601a8012806300c40094027804e004a473c935002502260448012806700cc009405591ce0152006c8e7001922be47388ae912b239c44a407d922601f2434c91310d123d6489890090fb249c43e486b924e21aa433c92710cd235e49388fe91ab249c47a48cf924e233a43ac92710e92226496888890cb24b443248b5925a22d244dc92d11352246496889090e724b4439431392620c4a469c9311235230e49888fa918324c446148b3926222ca45cc92f1181225e49788b8911724bc44b4699922e1a62189c8d30625222646a83129103235c189407d911601f243ec88900f90156440805490f721ec02a486b90fa0152006c86b001921a6434800c90cf219c006486590ca0032705c6890ff92b8e0168ae2971f027c5c7485d803621726b4c6871ad12f263bb8bc898e70dd46394c138142304a5c6c68f171935c601b8d709b530e446b24cd78dee335a65ec83f197930864278c2081b300ac06c42eb81320baa174c09905d1064e04b8192832f025c0cb4195812e06520f3c01b03cd078e00d81e283cb006c0f240dd8056037206dc02b01b508560168214842700b41094217805a085a10cc02d0431137601784dc89c300bc27044df805e137a264c01d099100fe00b803e807b005c01e4599813616622cbc09b0b2d010600b8040818b00640624da7854a369a17fc0a105fd35860518d60996b20fc65a4c19804a306260bc025182d13ae01b84ea899f00942674049806201222d6c0a30b5916c605185b08b5f028c2d740cb8042032a064c0210191033601080cc85fb028417e42fb81420bea0d5c09f035506c604f81b0808b00c402241b3813e06ca023c031008d06b604f81ac962b00dc58a40e78066039a11ac035046908be01a822e899b009426641ff804607fa0d7c09f035d08ce01a8232846f00d411b4231806a08c2268c02509a1134e01284d283fb008c0fe41fb804607ea0fcc02303f1363e04f8d8e916300846d44417804a105a42ec6870d221a4c00681e510ba24bc45842ff85460bfa704c76f0d71381e0c8837508f53816033841c9c0321347004e038086043a700c3f9171e12aa6ffc4e90ddd37f63b388169bf7068c2554df98b1a15fc3fb4df78fe216043fc4df5808614726f9c4e70bd614526f8c0430221374e0f98268910b050425248799bae1e5403e8885126221e46e987590eae01526f7c76f0e8a154435b4ded828e0f0a6f5c179078537a62d48680971f205c5c788189bcf1da43b580689bcb1dcc40b4de384f60f02441c88300f9378615482869bbf191441c4ddd9b16128a6edc6890f39376614e83229baf187c6eac3eb100d374e402880307d60fa430e80549ba30b2c16483449b9f10fc6e6c63b1051372e180836707d6201c6e4c13b064921fe02a891310fd371e0a8867c9b8b1d3c35f4dc38fe2156c3fb4dc1834e129a430c861001936fe05a80b09b7b033c6ddc4d50ba536e609083c291d724b44754db7857a0aec1a24db5860236c26d9c281078136c634387fc9b5f0f2c1e04dad879602cc19248e9926223a26d5c3f9102d36a60a180cc9b4f07340fe4da5839e0f026d1c287078136863d9883c9b3f1e3441e4d9d85aa0f226cdc20f0d261b4a35dc4cb0d75366631a8cfa9b2f165c576caed00f9365614183c09b270f2c5834d91867e1ff26c7c16d028206b26c6c1830cc1362e1e588049b1318244014d8790a216ac3fb4d8589961ada6c1c3c90782051457d4d8187e612826bfc76d0e8d2ede3a787468ef71dec5db48ef925e23ba6bec22506a935ee1848437076935e65748827084e293a6bbc22b06b935d603280630f0935ce30f8807026a19726b8c45b162935be312862700d135b63028635197535ae0328067082535a637986d69acf0cd4198814f0191359622880df06ad358e53783d315012c6e58d80250d7935862ad85ac9abf0c246aec4210689356e0f586b8972f00d45cb4d598f62117c41b4d5785de1ec43fb4d558bae))) (q (q (ReplayFast.packedGroup 6 0x3ac461f4eff91062b7c443886510ee3ac425e4efd839e0a1277dcee918ad3b9672f8ecf03aa3ba4772843b0872208c76d4ef9818602ec43b887b10be21cc102803f04953bde3018d169deb0f347034ef3950e10845304ef1845600d276dc5d91db6064c72342478606176419380c10176397c7678b55104e20a431d86391de23b8c4418adf10de229c464887711423ac40c9811d0cc60eec2ca81bf007e0bac1234ef1857e0b1416482470776092408e8705114621cc01f4eef812a02641274eed857e0b2412446998ffa16ec25886989dc717647714ee98bb220a431c863b104e3b3c0ea801b06063ba40ed81d503be006c18186171d6221fc56f87fd0f2e1e6c162869909620ecc19085ba9dd32bfc77485b71dd712c43fe4ee990ce21944528887023a3b9e16283ba9dcb17647678825104e18ec31c84391dc7220c4438adf10ee3ac425e8aff10c9394e2ec8e52897b12f42db4e57868e374472b80d89dc316dc76fc4b70d7d3b761e588189db7229c45488831d623b665c886589daf131435748c5823a23141394ed592d21ddc4ba4ed38402320a768c3cd031211ea767c30307ae3b3606183249d1b05cc253465f9d1a197a765c03b04993b2639c85410e7d3aae3b28e749cf7165473bc03b0a0539d638386b89c93077c3438cd70f363aaa6c9c1df1a912e0e0ef86ae8e630b145c14005800a292c51f894b131e272c5248a3d1b26290451f8a3d0c0a18d42fd85f9105220941d7878d0ffa39dc3988a449b27176430286350bf620a408b8439075e392246bc4c5147500160028aaf144e2a6475e8aa706f62ac418188d71cf6364c193832503a60f2c59e8aab0b7217745458e990b7a2aa425b87090d79364e54c863f0c7a289c75e8aa706f6278c4b189a7060602ec6c985dd15161ff47628aab1cee39d43c68709104e2aa421c8ec78d221a4c5704ec58c7e18f474e8ec49b27278c4b189a706061ff42db84b709623b14555876d167a364c35f4ec58d2e21847618ade9cf72a645138ebd154e235c1bd83031d8a0c9c19281d307962cf45558b37155239ec35e84b70b793b1655880c1141a20a467c841f1d7f109c52a8e8514f5399e2db85fb0bf220a441281170a7a15cc73348d7944e3a044f18963134e2ac4301860d0c222bdc75f863d0c7e235c56f8aab1d8710e4760c797104d3afe4f189a7156220a441288d7087610e4555879515bd3af61bd89e312c6269c18181df0ffa3a04193868b0d1a1a1c34480c301762aa4555885f10ee183426385b70bba2a2c5568ebb89ce1c34757c7a10dc9235e40a876715590016181800512f626fc4fd8a33159e2a94302837b0bb21ff461f85b90b6e3a0406180bb0962235c31b8e5315763abc62b8d4907962cf4564869710ce217c456887703263ae62a186629d5f12dc0e986bf0eee2b32729c1df1ca5235e25885f90cb214f42b3887711f2217c34b852e800b0c0c75780050c6a18ec31c895f1346277c55188d70bb22a6c75c8adf110e220c45387fd1d023ac461f85b70b7212c406180bb15ee21942a181bd0cc6315c0c94eb18c36185c57b4e8186f6397e1818e80800b1764412800511ae2a6c551878d1cee2a7c3c78aa11d622a7246bc5d91cbd00164148427087210ec73088250606181475b8e4d0ffa17e42db85b90cba001403a87310a7a030c46b4eb98872209c3c687971cee2a7a75bc605187d3ad630b8e8e9d671c0c5904eaf860628c45128635104a1e347578a291cee28b459b8a2b145e3ac63838b9b17f63a1c7444eaf8c6a20a421c843b0bb2262c4a389c71c913ab6071810a987f176c61f4eab8d5a2b7c2a58af69d53221c44d80dc9d4f1d8402a89209d4b12b42704ea393d626bc57c4ea18e0a2a3274fc19101f13a7634a87fc9d37064c3314e9986062cda74bc209040a2b8274ac1d318ad3a4e67d8aa89d23181c747c5950cb13a360c184a69d171af435b82b303f13a263bb87ee9d0f30ac2d64e8587223a0e07183569d030f5473fc1db064539f62c886589cf71c1c5564e79999e393273bc76d0e8a205440b8b111ce539d63b68815102e1adc2ae8e7382a618aa738c437160539be44888a29cdb10dc1a34e6b8b221e343f74e698876399e21c8af89ccb382c5554e5b83ba0f3c173826d1cb5398e08c8af09cc3026c04b866093c3278400888fe9cbf257c4d189df144a077c1bd8e52801b132400688ec9cbb1a1c3448a9d0f662a7a725ce4b0235396e3aa82a09cb3205440c840d0ee5395e44d88869cab064c43588ac91af064c29788d71159394e18187fd064e3524345868d018602ec1ea885f10ee394630b8e4f898e16da726c6050cb219745c8887d115a064c09585fa9c97228456f4e498c0a1ff42dc85fb0bf21a2c3468659014e159c5704e478cba2e4c30b8af89c8b39141c0837714353916510837b1471390e721836f06f628d2721ca1b06ce2872334c3cd0cd139062bf85890a3938fe21083d308f138f61418d829c7738ec50e8385140538ee1b8836f13fd38e652d875114ad38de0bc81229c6b0e1401d824e9c672ac43048aa49c632aec3808a329c5f0b6416e81d09c5b08a43774e2b8506379c3a34e299bce1d12713ca6f19f2296a641c68f190538965558609153d388e2138437149d387e70f8e2195921d4455d4e1f95922aec70ec6890d51386e5628751156d) (ReplayFast.packedGroup 6 0x17e408c81150c1a2bc27d6c3031cbe3b3c1938fab95ea21da7d4cb3d081a26727d3c3031f293e96565882912ea27d420f843714ba3e9450a81a90be20e44252840b16b235bc2d286849f4b20941bd8c611cbe27cc4b989b71f4a39a406085e11e0616e27d2c78d086e29744ba8799157e139c77886ee9f4706842534f9d9f3a3e6a488c87d15be24443208af71f4313047cfc60d0b6d3e761bd8303136e25cc4f98a83084e0f3472f8c57064a0ed41d98b85104e07540b280a7058a01f456f8861118e3a741394f9b97a62a0a7c8cb910aea1402663c1a9072217b46634f5d832e3d727c7c0051f223e3c7ccc3030ca626dc4f98a8306f6109c1e68f99064a0ed41d98b85104e11ec0998165058a3b9a7ccca83079a3e5e1818f369f2b03046974f93818216ea7c8c829084e2a0c7c7c84f15953e3630f8f8b87ba201a726cd731d1e21da002c0051c6639327c4c2bf059209327c3c29d10093e161ed88049f07176451f4f81849a092c14a82ea9eff1d644024cab8c0632aa7bec37f032211fa002ce331492292c51f80051efe28e47be8bd29eb7176418483471cae02940558f5b0b713dfe4268a469efb18d451e4f7b8d2608143694f5f8eda1c247af87469ca7109c7a04e3381b638cc7294f7790e621ea729c0db146627ec4df897b15620dec7bb8e5315753dde06d8acf156200147bb884d150e315c7bc81d30eee17647704f798c0a2a927bbc0db15993dd62ec85b89ee70c9c2df81d31dbd3dc60e98ee09edf21ec7b6c7fd0d2a21927b5c18f027619727b3c0a501b13ca615e824c9dcf3b9c0ca41c7838e3ca2592c87f118e0f641818b249e6f0de461a4b25964a3cdc7b34f698032006c1944f67877207541394f65821a043c0a481ae9e3b0de46308f1c9ec715f42d849b98eca1ada06dc0db1ec6289c1bd89b89ec73c5c06d4f618d7e26b43a54f5f935a1ae27aac7070eee1ae2305c60b1ea93d7601d8c1101f202d406e4f55822a17ea774c1931dcf21f445645458cc2151432e4ebf8e0a00ec7a64ebd844e0d5227dc57709f53a9601d85011d4a140a73cca4f109a29726e4c20b1715091e1818dc881b700141238aaf01b620a42138e7881b7289c1bd8303000a036c0608325079a39e653d884d1559036e51389e312c6269c1818a990c7a18fc75e8aa701b63c947408e790c1a17d457b8f4f15be3b9c41340db944e3af45538a0d06f6278c4b189a70606177454587fd1d7e209c3c68edb15521e6c34986cb0d222b7c443834510c2226c08c80bb01b602c276dc70917353afe20f84371d7d39e6513837b13c6258c4d3830315fe1ff42db8ec5096e2aac3b686bf03a626b46a4874b0e8e14843c685ff0756209a398c303064a0ed41d980bb02ca1cc234cc87d12221902123c005048e20a421d8439084e1a644e3898b144a18142ec8e788d333b6c34c8f54848f18d44d189df144a2a8c7748247084e29e4787c84d15412d5e3b6881c8d33186c30b80c10bb60de44148439087620941818e8116ae0c9c73081df03aa3c3c43f8bb50f2a1a626e4c3d71b913d6e1dd83b505220b147588ade9eb3153457b4efb89aa1402123c37b16ae3bec1234f55905210e421d8f549eaf07541934f558bb63b9476c8f0e9ea71db435f4c6186060f5c6304ee99ea603041bc86390c760c0c78780731dd20c9a7a9c4390c7218ec787c0c10bb60de41818e8116ae0c9c0ea8f0f005600a407b4edb8bb239844148427087210ec1bd8e811e4a2d5c76d89bb133621344db4ee58136025c331424786f63b941234f2586f63b3a002c0051e4a39367268a4a9ea30f6c402829307653d3e21d843915bd3d365c885770a013d2e3ae89a09cdb0c247364f49905210e421d88071006196476c83db0a8e2be27a3c3b3076e0c4408e4e4d947e28f44e5898f129639342ec86350c3216e405f8e6707b6201a726c6351052109c21c843b0bb2272c4c78e4c9e8b153c2d64f4387a63d060c8847a9e7f2734008892c9d373b644418f2b114e151c74d4f25800a3c94719ce3318993c960028f3f06f600147928f3f944e3cfc5124f25800a3c944dcc9b915323cd61ec8303189a3c8e1da85f5105126e61ec8d4903aa0c0c1928e5f1b262a644f18963134e0e9c4dc8c4d0a9a185443f88c7123e3cd47918e9d0ebd3cc63078c4c9e4b00147928f3f12be277c7984f259e7e277c4d1895f1e493cfe3048c4c9e7b0584055811c9e77059c0ae80f89e731a1c37b86ac9e6f058c78f4f35814e0ee43fe82c31e513cce0088912981330244a74f3186060f646268dd7076a20a430e863b1e3d3a3e30e8e8e9e572bdc7958ade9e5f0bdc3fc4f2d8b261982795c6391db22e4430e8e550cc13ca639682729e4f038c0864f25989a18746eb843908760c0c1ec8d491cbe3c7c0ea8af710fe0ee456f88c70c7209cc43c88249e47352472f8f2183aa2bc278fc3031cbe0c9443580a7114a047278ece5f15ed3c6e39982729e330dec18183d9189a20147408d491d9e0c942a681d5017621dc43d88650ffa227c45c8695023a09cc1dc4f178c32313276cc6391db13c364418f0d15bd3c563448a449e2702fc07d4f11898a13fa787c5d911062b7c75885b9017e02dc786c877097a2182785c70d17353c2627386ee90c73c1c3fe86ad061e218a783c68d0d162182782c78f15553c0e2a485ba9e03)) (q (ReplayFast.packedGroup 6 0x3f563fd83229fa305cc0d54fcd88ba0f027e0c1f50ee21dbc1988335029e01a24c1c9e50022260a577c1d915dd3eee1f48fb98eba20127dac68d060a1ff27b4c02f1ed13ea625684dc9ed32bdc7334f378ffa0d1c1a2869101a603545714f2587b20c9278cc39717893c0e32687bd10793b164248dde9ccf15d4592c16b15bd0f5e1a382c70691086605a83070649012610c800507ae0122431c01100650f5e1ec843908760c0c6268f691d8a3c9430785f1164a276c4cf8f18809308641ec8c2107ae3b0c00283a704321ffc431841510a219941ec8437083e295c78180491ccd0f5e7818ec3000a0e9c10c87ff10c610544288437083e0f5c7078b2514a23cdc5044f738352044279bc391035212a408882ad029e106a1ebc3a70ffe0f5c20a4bf78c7a2ed2431c21907b23b0c181800510c63cdc2138439086e10ec20f8f250be22fda792cc4d0c1e0c0c1ec8f69130e270c78c486384320f642138437083e3b0c0028f251d8a308453e885110c53c967818219084e10dc20f8ec3000a3dcc5fbcb2514ee21445fb4b2586f60f6421c843b06061c142ee8e811e4a31344028f69064a183c31085b50ffa2d4478f8b250e5a0ee27b9c219084e10e421d8f731e62255c4cd89d71e313dce10c83d7800a3b0c42886650b560f6462688050c061d3c34281a9008a0f5a781c2191d8b0f647cb4e679842283a669c7a10dcd30861bd8d9297ef29447d48a088e4b1c943af49618b462fda1ebc8510cca16ac389851d0d0a1fe43f786b90b16068417882f7002207e210ccec3060600141eb8219079625841bd8c350bda285a4b0c3cb06060dec6c98325018225842f68a0e92c30dec18183cb0baa0c94060842712c217b450349618eee0dec18183cb064a02ec792832303aa2d54740884b087210ec20588150c0634046b78937127e2584733863d1e192d4604d80950a06276a4bcc77710291cee31e8824843317542138439086e107c1818b51137627dc4bb8fd106f63a0463080c1186a086419383a91572333c4bc873b03a625dc4fb89bb0baa39d46108ac1176a1e642ba86d90bd608f46698a948e771d3c3b2873b158d334e28084ff17223ed239dc795104a15c439d4b51886e109c2ea8e811e4a0dec1818b551096107c7e086030ce6189c6808aff16a229e44ac89d71336399c6f287fd1d8a2a025a8cd010c06212c25382f71ade25447d48ccf1289207e0ef87011a110f5e7618005084e10dc20f8303074e0dec1eb83cb186a207c4fc8a5f150a285c428804983520e4425482ad0836054c0a78685022216ac024481f86060dec1e58c351b26109c21b881f1096199453e8969141e102c5a881a91ade2cce2d48684903f212c332830306f60f2c61a8427086e0e9c3bb8b330c4a054c5a88413054e207c540874b0e8e161c60e4b5196b2007c0108951128a06a41c8811087af0dec2138437083e0c0c1eb8d93186a3f444258b5110c729f452b8fa9141d207e3fe83230d1e074c73a8a7e87af0dec2138439086e107c1eb83d50432207c55c8fd10bc2333c301886292f33c0c7344863883e10dc2138fd101820c0c19381d3150a21444fc897910c639d45608cd3104a18c433d867f0b56060c6088a9499a725dc4fb89bb06061e647348f031ee5308637886b890c72144431877a903f10dc21c842707aa086440f4863834e3f3210cc37b06061a6c0ef870116aa0c9c7d980bb10c61ff445d88cb0d1a1a1c10c481f909619941d583d507ae109c669863116a229f44b389ab12d2279c7dc8c21175a2a6c40f863d0c063eea669c84b0756109c20f88190c0617ec54d877714f225846694fd38bd239da669c84b103e35bc17b84a70cee334a7e8ca5f150a285c4288fa89f9f0bdc3fa4fcd894e1f9c342421984320bac1244fc190962062761cec31f823f32147c3b303720a3c1394fcd989a183c5124fcb818203d27e4c1bd03c93f1e06080f69f870ab417e4fc19d863f041ec8303136e25cc4f9837b1b263a046268805048e153443f891f0ebe3f0c7e2c3b30e52209a7e1cc4d07b220142a6837b048e10ec21c8e690c7a3c627e0cec307b226dc4b989f306f6364c7408c4d100a20a441282470a9a39a443f8795123e1d7a756c1a907223ab27dfc37518693ee64b48e5915693ede31388189f3b22a40cb4ec39d8628ba7ccc4c51f25396672c86271f7d3e3e25b8c8a9d873e747cc8f8f1d8600127d9c029005a26ac0ef824a96df1e045b74fad9dde077c4f34fa983520e442524fa582b6065a7aecfa90eda008c01286be8ccb3ee404f80a30cca1a12761cacb15263d747618ab706f6077c38289f312e626dc55085dd19662c84306868b0d1a3eb2761c37b15263a044ba89f513e625cc4db86531f522b14550863d0c7e3e942ea85ed142a318476189109f4b27d44ba86311f6d3d761bd8a9313e626dc2378e0f0ca620a467c8825087610e452e8cc7142a31842f48ebf1106221c453889b1eb93e660028fa51f323e6a7d2c0051f663e9264dc68f19353efe72c8de5081635ba7dec303017604640584fbb9cd214942ff4fb9813e028c3414fb7984226727dac5431cd13ece3188acb06f625cc4db846f09da0c0c7408fb3156e077c3808327018202ec4318871119600fc127824b05760baa7d9c5eb184225d44fa899c9f4b3e3c7d280049f6301544854faf8c02) (ReplayFast.packedGroup 6 0x25644a88361199e180c18090830796207406085e11daa0c9a844c829170a1a6276ad0251da9420e1808c349fe316040484f1f87c630d271bce3701220b641e44d3581ea060c33f4af58bbe34d2160c2c10042008c57a894d07e60cda57ac9511e3e25f4160800f1fe2244c57a908312d1421e3ca8882a10700940078023210625b4842c6bd0e0e004a841cdbf004a003c011820b190624c435f8765002536fe01280230de21af257ac3a7001e36fc4c483f915ea236c0ef870106ce0c042378327064604e41f78297053e093c5c184c5210321bc060803e95eb077c1b38301126e00541939081201e1a343458af4a103003c4c4874f12ea3d6e42688169b7f077c380836706020e9c49f80151f760c9c19183eb20f621dc44f907f1eb602d408d8dbea0ff10fc1a3907d82d220a283dc75b17063fde2a488029eb73fdc7ad5021814e046a7adc301100625d47ad89650bb2406a7adc945035221447ad901a9fef0d9c0ef83010e020c8c40090209b7f0c0449b80150ffa3ed4345885f01a636fa7f8cff11fee003c83cc60f11fd41de2f68944a06710fc06a8346a05b003c5bf4ff9804a007c2d585eb0a3d3fde7f88f1f12fa25447fb82f91ff22594428902c9ff33fdc00790330bc6179c49789450e323fe2819cff706ce0c0449f8937002a201c4018dd71b9e3b641f4874f20de25a43ad9032a0eb30ec360502da05a25a461d906ea05b0c04007880710063eec1f5874f0eb61d44498902d0fe21c3c6d8891aa0df009401187150d813fc64a882c1001e26247f8906f124d41ce07d84f90b2d41be1d3846f20dd41c631a88290bf6107c08983c2a0df0d9c18080c1186a0c9c14d906d8182178449f8015199e16ec09e854907de41ae43588dea0d3180c6674ff187360b041fc895106ce0c0402e8021003e3fc4083819d20d2123c678506985820fe44a8805d003e008c12f8201068a107c678501d909a2f827f8c2c107f225441b3830100ba033c1a3841f07863c8e0ba81228583254478f895505823c8a7adc0250042007c00785d50bba40740844f239e4625144be800f1312416c49683671eb63fc44b2501d925e16ac80e85169ff30e6c8024ff18352003c82d892d06ce10dc1848021003e0d1c06785ed02113d6e21b893f126e00546e68827170a3d6a791c97d001e26241b8905b125a10dc18480250046178406083451fee3c8c4b487771cea1b0448d87151fe13fde00780129e470c9c100801f0046077c4a482f904c61c64642895c8583255416089511e3e3c8c4a6897d1fee0d7c1b889450bda3dca7fbc437061224fc49b882719f22e141a383451ba205a403e88c7061210dc7a88021001e008c19a8337072a0f2c48988050766080c7e282729e4725f41b383d9086e0c2449f8937189a209c67c8b851e46091c3984f738042007c7b942c192aa003c4b282c11e2e24b2160cf1f12fa25544a88437061224fc49b8021002a008c19a833706be0f2c4038f8d1ea20ecc6e78b85068a187443b82c111053c7e78f8ff71ff1418e19a8483066d41661ec8c90a0a312bc2964ff9801e3fe44c48f1f00ba41444249063125a41ac4808e3716fe313c1e15051a0a220da7fcd0511e3e210c7fc4f1fa0a2254441a800f20d224b482c8f1f107941ae78b89649e3f003c421898910922594180893f003e0054011841f089a12342488345068e255410083d9189a3e3412f83b50c3a182448981611e3d41a60108023066a0cdc83184831075419e1848348a0cb21ac46f83eca0c700840118335092e0cda828c00f20a2115c3278839108e004a830c64b107141566278336a0a3254482882d90f7e1eec82a505f8bc2249a82ac00f123625c482a8b36a0bb0fe41e0505b8042008c2048336a0b30d7c1b390579c2e253282ac00f061241542268900a0a302443dc8971001e1ef448d805f050e414482b8950a0ab003c82a5057801e2cdc82ac309060224044a6905387e60f02828c0910f721ef40078971123625442268955209f0c2459b504d85a60bf2825c63110793b462128ed09b9b10ec6e6504986fa30d2823c47f026a11e2822c8411069410e06185b8a083041c4a2503f8f7e024281ec84f103140ee1ec8804a073007c66350378442113c1ad503583c20f7c191503395ee40c656f902f887a3744413502d927e003c00a878d0f42209c412891b087a3da43798ba8a0570a043a340ef8306033c010801f0baa03bc0848944a05310b41a25027a036200a812c7fd20471a842dd50219706077c80fc5b5064d40762e88682a0371ff434e85b6a0330c9c35385bea02f165c0c68662a02b06a425450138eee40464028988a00b007c0119004a01f1c040ef86aaa01b1924587500b82f6041a804c183020d401e0c1847aa00b0be413450038eca1afa800c7b10f5e02427ffc6e7059e0bea7fec6e50dd61eb41174ffb8d161a3442f4ff9906e3fde327864d08aa02427fac021003e3c9a7f9c7670e893d8e012801f00c2146c7b1851e9fe3082c4894fef85962be27f6c4c7097e2bc27f5c173035d3fa63ae83e510153f9e0f08d088ee31dc43b780689fcb1bf436b4fe3881e10440344b23902e2054207841116452f8e40b88150d72054c5f14fe1828e0f1a7efc1df14653f761e182a707913f6e16081bf04e137861e183c705ae37827ecc1f50d713f5e1f3818b0901)))) (q (q (q (ReplayFast.packedGroup 6 0x38dc85884790cae42cc15d86ff08f624fc00a8d0f026e2bdc46582e904763b5a859c951001e3ebc71b8103129a2e2c48088052165195e37f82c112b23ebc71b895101de1754858847b08f2040c49f8937002a0a6468781370a9a21ec43b88b50cae0d2c1a2815b0ff60c34185886509761ab40f1824305ca140c27f85691105195e49f8d0f0a9a00547d782c112b238dc07785d5216211e414c847b026e2bdc48388cb0dfe0aec174823f098a140c27f8657216f15a42cc50b592a2003c7d78e37020625345c58901100e42ce85089889a1f343c07750b1820642be4a690ad8042008c84d50ab832232ec854c6630ad6165a853c4b915e138de081894d0042008c84d8e36a007009401190029c6f25d400782c112b22544081894d084224048508989085a25f4403902d108a38da83cc619100d41562de85e1018903be0078103129a25440778309120242844c4907920a942860108023213b0ffc19b505582062534010802320a9426e1e5833681df040c4a682c112b22544010800f004603bc210890121360cdc1e583ff131240b4403509b858225644a880ef085a25f4007909b108a004a84dc0ef12a20b044ac842d12fa107c6ef40ef81de3ebe160895906da25422fbc60f100d03be4a88347068a033c081894d0582256449f89370042007c007801500460cdc1e5847b08f2060c0778109124e03ac84d898907fe25542dc85bb11fe1ff41da83b3038612c42fa85f7051a3eba84dc00f211f23fc7f5c60f0b7139fe1ef8e7e9dab0f7c1918cef852a11e23a1c3e109c3063c23d4103858225644a8810312aa10841e68c5d03064272081c951001e3b544a287430baa0b044ac810312ca33bc2f7895d01160c5402f805d004a01840118feb02ee05e40b688ff0c5618142db84c512d21384216897d107220f4847841d101e1afa847c05f001e0f041438b57211b1e8c42d44e19daa25143a182c1020633bc07085d512a225641b0896515fe0c54010801f020e0e7411c83011d9a17bc4ae8157068e13841a24feb99de1d0c7f58461211e25f2270d09b07be13827f5ccef062a0b044ac895100be01741e183cb083a4234216897d0c9e3fac41c508d85823b540818cef12b225441b0830112ca0c9405d832302ae24fc00a908d068e11e40c180d9052a426c75888989fd7003c850474385823b544a2810319de0384045895912a2017c02e80250042007c00780230212060c7f5817102da174c26a90a712fa20f43c68c5d12020f2414387430f461ecc35f891b12d22b445d4508d858225644a88361001e11ec62e83cb2119429e160810312ca003c47f895112b2426631a8bdaa11f0b044ac8951085a040c4b28ed506c2373c4138b85211e4262852c70f0dcd423e160895912a20d841808dd1085a040c4b28ed5127e24dc00a8e5715be02ec75883df064933be160895912a2423c4be842d0206259476a830106c224fc49b801519de42646e78829104e2e1432a8dd108f62b7c1ef8eb099df0b044ac8951211e25f4216810300ba06bc76a8cef12894266180893f126e175457f8dcf104e2e1472b508f9daa2514160810300ba06bc84c908e990f0c041b08c86a1470a041e450998042007c2e085cd0211423e160810300ba06bc84c83cb211e0b044ac83e107be3b544a2810312ca25441808361062a008400f800f214611dc1a38345019e042408385ef073a257411c88ff0bb2181457f865d0c6e1382851c10312ca3b544a2895106020b044ac8361062a24fc010801f002a17641a3834508fe033c0c48109020e17bc1ce895d0472138400380bb15fe16ec1938617098a21ec43ac8b503c9138649f8937002a036444c889d1d622bdc43a88d50b2a3ad426084bd007a218427e820f0aea138284cd0990582040c02e81af001e427420f8839214320fc009509f8aea1b4284ec10312ca3b544a88301058225641b0893f002a0d1c191832508f611e484d8295014a0624758889901b1426e0818965058225644a8836108f6062423c8ed5128a0c0418a8021003e033c0778109020e17bc1ce895d04722bfc06c889906460d144598295036e32cc0f250998582040c4b28959001e262484ac619187133be18083610042007c67781088207017c02e83150582040c20e909912fa191476a89452136423c84a503f8f7a40fa847c2c112b2254402f800f083e108448083c1211e20f284dc5ed0042007c0cf80e1021142564a88301058225641b0800f0206262476a894519de0f8c2f68021003e425284cc2c112b2003c081898907c63b544a285ed12a20c041b08021003e10b41a380cf212b401c0844103858225644a8810312fa10b476a89450bda0c041b083150042007c1a380cf021204340c1839d08fe08e46db9094a12f0b543a35095927e24dc3fe8827170a0d1483f86cb110e070c45e82149fe30b7c23541039daa25142f68645108220d441c8e3705be425484b810301c23fc434150978bda2504010801f0212174c0cf8b14a12b254476a89450bda0c04160895906c2008400f8cef021938de160895912a20174007841f084220e441b89010c92192c71b50938c1e30e2848c3e308f13c860ed8f209d9b0f847664c5d86c2108462e508f85b202443dc8286a11b0f0c480508b8d16219276ac95106020b044ac8361001e3b5478f8988a10721046ef4ed58582) (ReplayFast.packedGroup 6 0x40e40778f73207e42fc12b844712aa001461ac7190025095e02e81ad20d2003c493905b125a03bc1aa8257186a255212bc05f07f20f0425284a105aa213412b82fc986b0c0c0028c3504ae337a85fc03d01de11440728356a0d303bc2298cf7217e05f41ab503f807a213c81c8f73020625a4007905b125a03bc69a845103420d5425284a907960fe412b89551b26244a69ad0770bd600f4427800f124e416c4969077207203bc81f906906ae033c0608ca31a6941a6427800f20b624b4077844f0122167c834867aa07f18c45be80ef004a007c1ab83550ba2190c28b80910cde0b3c2544f73a0ee00f47b9903ea17f03bc2298cf710860d5441b82dd218540fe01e80ef207e3a0a83bc95d001e03bc010802320ee3fd485f8926a0ef257400780ef20ee0d5c07189270042008c85fd0d7217d425e16e9096a1af040c7cc8968a0ef040c4b4895d098a003c01e80ef083e114c4be882921ae262482d892d11fe18d42dd8965018241da86bc00f11fe431e30785b6a0df129425087eb10a541060ef8d2f0ff62c82804c2e30fe5400625d868b0d593fe649b8015060e0c1442f447d840235a201ec00f00263fe44aa8959001e385c49683cd0606040c4b4903901de11f44979001007a0d5c1aa8669064a2524060822121ae251201ec95512b2003c70b892d079a00f408189692072007c011841f1842252413482e308f1400601e8025003e41027fcc03d004a008400f800f00464004197892d08fa24bc7fc896520123eac820c5a109c61462804c959207203bc83783569f5703bc22d8459012111f601e800f12b240e4081896901de007c01186ff098a3eac4a48265044a09a448d82e30d0e2c842dd80c10642251423e90c6a0030f2c07790dd201225f422e883f06ae20dc41c817d2001402600790a1125a00f4081896912b240e4077893f126e007c00a802320823fe44ae86ff1f562524132822504d225b410082e30d0e1b4c80487991ad211e4590879b124e135c21881d9110e086443250e189aa35a286fc5a30fdd410681c895912ca41bc4b2895901de0174010801f06ae107c22d8e07035e4102837c0ef001e033c071906f124d4376010802300be017419a841ca1b73fe44b250d99722166201ec021004600f485f50d781be024201ed039001e1bc4081896912b224dc00a89751df2252438c870f12ba246c26286870d522c8414e81d90b7602ec06080c321ae151c2a684bd0a06217c437803ca1af24fc49b801515ee21dc438885f007a420626b84fe9df31bc40818969127e24dc007801503be3eac497870d1236335c79c84c7097e435c183830510be219477c832b07be0f8443d4ef9820625a425f84c703be24fc49b80150182420477c8299049d435e081896903be24fc49b8015064e39fc0608ef89f57040c4b481df127e24dc00a84c5164232cc5c187fb0d1a1a2c2a685bb1d9a39fc7d550d58f6a37fa869c619187d43462188af8a19f0f8c70350cd907e20e2862c37d128a3fd4077503fa19a2592809c00f207e404a861c58d012140e61af80210046430c81c8965218a25141af90c7219b03bc007841f08a625f4865c829219318d447f50c79d0603ba862c35f0042003c011838306fa26444a6905b065e2624860c3cb20f140e61af8021001e008c86089912072249c1be90bea1830d7c010802321814026077801f004609a413282e31d0611f60778021003e107c1a9900908f9430e4ac90c186ee42fe19a894ca07340e40774f738be23dca85ec15d02be20a285dc83d0fa620e285cc0c11fd542d61c890b381c62e92858c45d1079421616d8230a0df06447e5501385ba08c2808c0ef0dde173c1ae4103801e040c4b68023004a4212801c1a909413ebe100835c9c6f210441b4103801e004c0818959001e009401080230d7e1d3c3bb8989100a2b9c1e58337129936fe1e5895901de017c02e841f08ba118c232847b083202440c8900d12c92f26118835c92a32b9c4c4453f81de0d541ae82c181c60e92081c00f0206244c6df8bc9125a25447bd8975004a008c35f86bd20061d3c3bb871312e226244ae868f10062014368873707d20fac26b853f058125464ba80ef004a008c3c686bf0d7a400c3ef89710f1e25444be4dc5908e2542687c3cb07f235244aa4bc981de008401183890669040e007810313222f240094c67834219f25e4c0ef071e1c54802495188a620da4a0c38b0669040e00780210046040c1e58337125a0f8c4c480130eee41ba466c1c10ff9040e01280231b8a040a15dc2c705750b0649f8937002a21ec633886485770aec23c4103801e004c007901320dd03be4a08021001e008c081894d12ea03bc4b4833707960b044a4906f0e9e2f2480842c1801e233448d8103129a008401180ef12d20cdc1e58e3712a23ebc1608959127e24dc00a8dbf08f211ec17382e504160d143fd834b0dae1b4c0ad90b5216615dc09b854d15f12336077896912ea009401184c38e0e1af2077c00f1c6e3ebc1608959216211ec261892f01de0b044ac800f0bde17ac493819112c9195e18687fc89873ebc16089591c6e42c423c86ff0cae42cc15d90b91a1e130c35786a9036e08ec343821505d222f446650b9a162195c85982010dfe3ebc16089591c6e11e41718975003e008c14a82e7163e25244b6870f04c5343e7d782c112b2)) (q (ReplayFast.packedGroup 6 0x24fc49b8015004625f42138b85104e11e415f886d15be24ac3ce8c8915ed149e01e80ef01e225341c4895900be42844aa813f207211ec213897d004725d402f80f1129a00840118337207200f40778389012225b43d48dbf077b20fc41b405f81e2253401080232136003c4c48e37207200f407780f1129a040c4b4838b12261c041c48959127e00546488931077a149c7eb89b1100a1d6c353805f15ee2574808c9071fff00ec73b90b709fd017e048896d01de00f4078894d07160e2402f874f12ea1e843868fff2081149e0078989020625a46488931012225b417189750f4220143a78527208224ba293c00f131200f407780f1129a040c4b4838b12261c041de82430d4e39dc27f8569020625a43ad8e37127e005440385270c463ec42cc43bd812225b40078989007a03bc078894d071240e408189690716244c3808c911262017c02e8021004620143a789750f4240fc171904112ba00ec1258201066e10643a383bd2021410601e80ef01e225341c48959012225b438687f30b2216ac4b281910a4e198a81fc10312d21c040078e35049224bc1008c0a9c6f003c01e80ef01e2253408189690712256471b8989205b1d7472dc3e5100938de00780ef007a03c44a6838b12260e244ac82e72072040c4b4809112da42844aa813f1cb626c423c893112ca107c213897d0f6638da812c7cf0d013fe63878ba281e3040c4b4803d207203bc00780c101e226441c789130e02077c193832b0ff60c0c35585b9053e200483640f18182040c4b49039202611bc18a80e9007a03c411c83a49b3b1c0c8204949820625a449f8015064e0cac1f085bb098e3672078c09112da40e44a480c1020625a449f8025003e003c00a8ff91d9a16ec26384c515ee24bc43887110082139c07d851b032217ac4b24091807a40e4081896901de003c048895901e208e41c9838b124e24b406090131ff20c9c00780ef007a03c41c5892d012225641c98927020625a481c82390182404c7fc8103204a25a27fcc0c1020625a449f80150b76131c26284bf1ff221bc43b8041031603ea809c3df03c20caa77cc2e703ba09225e4c4c51a41149e329902c84af040c4b481df19ae3ce41958327053e0f8470b40f18122256412b895501e204fe1e690ae81e3003c48988ff04ae25545e4874f020625a437b809112b200f481c80ef1df225341c6813f124e1d7414c829d12ea2624127848108f203c42138ca3193e25f209fc00f122623fc12b813f12aa2f2408189690dee02444ac86c3007a40e4077893f126e009400f8015071a249c79c81d70b7616dc05f80b70a9a181457b887712ca217c7b9892f0bd6149c26a85170a3616ac38d4527820625a4343893f126e35a425a82090476149c56f842508f13dce01d9080827f255408189690d0e40e477c894d027e3d8e18787fc9df3040c6c98968827f04fc4aa4bc9820625a437b868719ae253458f89a10d52075c856813f820625a4007803d01de0e34493809112b21a1c0818969127e24dc00a84c7097e1ff4188886510f6184408a818b017e04fa12bc00f11fe040c4b4891301221a1c077805f04ae107c22e8fab08b225f42b282fb179224b4807874f001e24b4489809112b240e44ba8829104e18d43c689650b463be43f94bc9812225640818969127e24dc00780152142262441488270c7e1e6c56f888317921d743ad88771e070f9c69ac615100d2f2608189690dee02444ac8687127e005440289a10d52200c1f3854915ed095e02e86c31792048c0078d3504ae24b269ac00f11fe428469a4257862a095a70bc10312d224fc00a854b1b3b12fc7fc887684af0244361800f0a7e36741184091820625a434386c3007a40e4077805d001e0e241c8838f125a249c489900f012223fc12b8901088e2f2409189951a6b0f0c4c48d0f879617da5e4c0ef001e022c0728bc884af25f45fb800f122624b402482570b9318fc414432f81ca0d72048c0ef08a6040c4b4800f012226243a889751262211c3d188368123210c04842579042003c08189690de6244c496893f126e00540248c611d0239244134091820625a40ef8cd70e9e343c40b403d807a03bc83b825712fa114c1ab8355065e02442e48837107205f480945c9840203bc229810312d2009400f800f00c2211c42485c9123608c46b4808f09aa34d22e4cf63004a007c03085c9107a1b8c3de8d358b621462048c03d01de095c4be8453065e0d5c1aa81031a6a211c38d822d0dbe20f40be8f03012134d601e80ef04ae25f4229800f20ee0cbc1aa89750e1a08c416e8836865f003c01e832f20ed095e83b803d001e095c197cc351a69095e0078013001e244c12b9077007a11bc81c810312d203bc197870d12361a1c70b892d1382403c480874f088e0d5410082311ee60b74167896510a216ac3fa4cdfa12e08c2197c25720ee00f4237903901de003c66f8901088e0d54100832f125a3dcc86d5005834212a2197c02100460fcc1974f73820625a4380893f002a077c83d8fbb1bae092443f88d105d60afc15e882699bf095c08189692072270482b4257807a40e40818969001e262482d892d04ae3dcc4938cdf12aa0c0c69a8f95122534d600790050025337e007803d20d225f47b980ef088e2e944ca83f902ea34d46c784a5109a004a12bc03d20d225f4007905b20ee) (ReplayFast.packedGroup 6 0x10bc2188adea23707bc19b506d885e2e62466c9c5119a27a42f085c113f22604049808100fe24f4041911b0c6219144fe89e10c1e16e42db8825097e41b288dc5e11a0217044fc80a3013e020403f80830cfa17ac4ee84c5218e27827f7c68b0d1a31f42dd48cd938a178468085c113f22604051809f0126020403f893d010623342f5867d0c6219144fe89e10c1e16e405f85b70bee200c2fd85f9104a20a429e8fee919b23344ee511780aa2452466c9c52246446c03f80810106445c4f085c113f2183c2f085b9018227342db85f7100612dc26084b9053e1adc35f8c7d0de2074c0fa89c90076092c0e188cc9fdf0a7c0b185731fdd448e1e585c113f24406040807f01064402890c1f515dd445e3a79116a23f0f4c402511d81920cda88dc9c506be0df41c289cd1692272288cc3e508f1445e2e0911593f234c6040807f0106200c30789e08b8334c4051809f1a021a042e086649a17342c4f84ad78e162b5a889cba3139144465ed89d09a7b077c79f4cbf86da32fc1c18d3ca21f061c32e510d909a2dea885c29908f144260c2847aa20f02cc7f54f2586063c92882c75b1005440e3098802a20317dc4f050ff8ea21aaa87ec5f90e4e20927d8cfb10b2d43ee4838596a1f3183c4014ce5814602843a7875119c943de3d189f0a1eb02cc07d50f386022cda66ec301060633744e850f1813e02741c6810e9eaf0c147ab50ef9b4a2d2c11750ed8e9e1fca875c385007603da697c37b1a5d43a635687fb064d3606050809f1b01439e22390e502862baa872c3890665438e1e98a4ca1bb0be43f850db87fe0f0286bc5dd196543165268a751a8229ba861c359210a0d5a85fc2830e95428619a8331029e428285bc331215f0fec1fe8068a15b0cd419886b90d7a053c2af90a1856a01a2840c6090c6a17f283bc56102a601a26f9c14102451bb62d5870d09ce17ac6f990772102134420b855f0dda425c7fa86470cfa05bc2e950978f56190c2c746ed8f5a1bb416787f2a10341dc38685ab182e37ca83bc9d10e1a139c2f585ab0a3a3b6c5fd86eb0f5a3fd432385d301c2011410f8030a0db17e42fd88290ae6058c053812d059621f44438adf114a21947838f630235365e31a85d91a2616dc26384c50bf620a476c865902c60b2c6cb4e4ba0da189c58e899d0802205a098c6010bf2058c0988e4aa0db206440a8403133941a63b984111031417e38782230dcd30f63ad8c3ca0b73a3c32c865d0b2604d457c505788ae20e2820c843207f1efc81cc455106d3fd64e8801113193f8e4268fd785f21fe27e0c8071f57195423d4f01904e2e1485e82bf15bd35765428a731aba297a778c5dd190939662d588510d0938f600e801b0d5d38de4a189c310fd38ae32b830b10c938a602a89210ebd385e34f8fd49c0310dc57483450f1a2fc2493c9c50022249a6f3c30106c20d126f2c18f0c3619726dfc513183132f665e89f496471ecc5cd400f801e2c8a6c1c00f1fc5218e007886296df003c5b74771801e1dc26b7c00f1bc9359e0078fc097c7003c5f14c6d801e3bc260dc00f1c552eb60078e3c810f003c0434b8f801e38a2042c00f010900ce00780328113003c0444035801e00d201bc00f006d2d1e0078b4696b3003c5c74b25801e38023bdc00f0ef52c760078d6e95fb003c6c14afb801e379a577c00f1acd26c60078c1a933b003c5d6497d801e26724bac00f16b125c60078b1c80d3003c034496d801e2bea3b9c00f0ee525a60078afc92cb03040c8901301f63c04438804092bb154429a495987063d024aac78d15d125461528284929b0c24705493780261024426893712931dfc40b4937909a102440c800f126e0e54636884d0812205c5d6877702a225160fd8336927f05340d6493798da21342048817001e2eb41998151103124b61b38cda8ad715ac59249138ece004a081c00f020514fe1dd8215837e0852293c841102903c626384bf15dd03be34380f101de095c29340ef963e268407745279d2e2b7c124829915ed095e1048eed0da504fe0c186808207213c72c40f183ba03be0eb8af081230e3c2238d7c80bb003c01a803306020c0c4c68d47120100f60ec8305064d00962298021871e0d6a00fc3031c1500560608d9c801f03bc0078015003e2534010838d20bd008682b801f802a007c1af85d52189007e00a85d501de0094010801f001e17742f085d9125e25144b280e3021200f44b684e70ba619bc28b403d820625a400780150bc2251407785d51fea0e4c48981df003e17644b28cc712b2095c2d98f38802b040c4b480ef001e40e401e8015128a0e341c98391125a244c4ac81df0e0201744b88689201e1d5408189690d5a25240618e170ff90176007810312d203bc01e8015128a0e3449683931226077c1c8895918ae2404048896d00ba0d3c7d587b50dde1b9c2728583027e1c82030c7b720550176007810312d203bc01e8015128a0e3449683931226077c1c8895918ae2404048896d00ba018407883c30246023429a89750f4204fe3a2874f0ece2542078c00f01de00f400a89452072040c4b4839312261c041c6892d03be0e444ac83cb06560c8c3fd900f0d5a14fc0618e1700bf080477c40238f6620da00ac03d01de03c44a6838912b2149c0c5818500be42844aa813f1c6e40e4007810312d20e2c48987010122))) (q (q (ReplayFast.packedGroup 6 0x2764050809d09192f962e089e50142027431c8bb519f227b44e8848d98ea30ba03dc083010201fc3328f3f032627142e089e50bce13ec4ec80a1013e024c49e89d5091a27e46eb8fbb17ca01e403d8639170a2e4c76c8bb5104a107c30e89ed0f1a21fc4fa88e50e1e1104695880507962e6c25086e713ba08047a680ed18b52f96041808100fe199479f85c113ca064c4e285e706fa12344fc8fbb1bae08e427d89d91302024c49e8cdd0eb6015443f8af7121622fc5f289d1071e111c64e8d7d079627b470b8ce715be061c31d86611052165c79d84f909ea1ab436b81d90425339e3cd8827058e45225f2c37d1302024c5f24cdd8b8227946eb837d1302024c49e880510060f2c30e8c9d15ee27445f2c301206640c2246c083010201fc3328f3f032627141be84fb13b2028404f83f919ba2f9468084fb13b2123440c4cdd8106020403f8f3f07f232744e883010142027c04e84a1083e0d14100825f03a6332a64ec0a1013e0e3c22384a0832713ec4ec8083010201fc3328f3f1df2330c07485c113ca2604049893d19ba27441b38dcf193a0e6c4e481df064e030c05d87fd1e0e226445480d903260f5c5c98ade993b020c040807f0cca3cfc1b384fb13b2330c050809f013a32740e981df1392097c10083450692107c06784a11b5a041a66ec66509f6276404f809d00ae0e4407180cd020d330e66e83011d0a274264ec3010142027c04e892d064e0f2c05984a11a86041a649c66509f6276434d80590de21c044e4839b22763272640c3db1f712efe27d89d90142027437887010de6339a332c5c113ca32044fc861913ea13ec4ec809f19260fcc33289d11d6a2efc4e48701100631043a789f115d63ae43a2878d0f42330c4f64eb9822617044f2808100fe020c290908113c13ad62e089e5010201fc0418ddb883e391a332c3890cc9324e2e08c8113f2279430c85d913aa17044f289810126020403f893d01063e346ed8f48990313ec4ec809f081202846408be597ca129a640cc8109f627642048d0100ae2dec24680c90665320627d89d90812028404f839709562f9642689f495db340464944fb8b8227942ec85c113ca13ec4f686f30d0e2f944e2819122261aa457685491d712bb62e089e509f627b43798be5138a0e0c0c89113163e31a48a3879b0f322604049893d15da18ec411807d110611fc23d88d110ee0ba409c8c8095db17044f284fb13da1bcc5f289c5070606448898b1f18d2451c3cd87991302024c49e8aed1d6a21da576c4fb13da1a1c2e089e50de6444c3548be5138a0e0c8a3879b0f322604049915315da06443308f6b20e5444e2e089e509f627b45f289c503220e0c8a389f50f361e643c7878d08de20844c080a30142024c3a78cbf0fea215c3ff8d3d0ec2246475ad153110534f614c829f090132fe2a685470cc52f968a384fb13da1e3c89e80e31a7a32fc5f24d3da27a038c2e089e509f627b437991470f361e643438093127a17bc4ee8caf188a455414e88232246379475a8af697cb1a1c04f809d0126020403f893d0106042408790f101660e4c79f90131392077c8078f390656152c1f083e31d4d13ee8a3878d227a17044f2846f1042020403f808322262f9465f8ef909f610bc3cb82bf13ea27c423f913703221c3c4e289c901c63bb48788d3c9df317042ec89e489f717044f2808100fe020c27d8e479052376e31a89e09a170a5c17444fb8862451c41185c113ca44f43c691130d862604049893d1bca342c8a689dd098a3ad427d886d110624ac43b829d1bb6311227dc59309f5342e685914b13b9342e2e089e5010201fc0418b211dae1fec80d860513c12f962e089e5227a451c3c691131302024c040807f127a020c2ea914d13ba2f944e280e31a16455420f8823086237941ab835d06be0e341c982011e7e272477c81df1c8e11cc12451559de213142e089e5227a260404f809d0126020403f893d010602cc083838d07263cfc4e481df01761ab4800868d10522e14432863b110d342e5f289c5227a451c3c6911308de208421782bf13ea342c38789c907023bb423c81d303be0f2c4e68ea9871a0cc25f2d14d13ba17542e089e5227a451c3c69113067611bc4108191070627d4685870f139200ec07d80f9014a454c7968ea9085e2f92796c6391e59454e2e089e522a318ec8a7c43110513aa64c080931d5145368a3878d22973c2c4fa4d0b814602843f991370e9e342a889c6f10e02444a89dd13b03f9452634386d2a28f17044f2808100fe020c8a2cd1313c13f2e0c883831f95450e3a886891922450635583cb03a60cc289fc1cb03f544f64e8808100fe17044f280832132278289dc0a1013a09a40e58266a27309a413381cb03f944de2e080a301421fdc3f9876710ad44d63b38814a26706dc355512d826e11ea6c0c5f30e6d23361f18301064919962238d808b8317044ec88cd13ea21442f686648b8323342f685c0a2230f9c666c623100d33161f2880505321202458c621098216da2e0d12d13fa170423788cd0146027c04e805900ae340433e8631198a2f6c41489d101c60e34084841d11623332662c631013e0274088810f198a4442898c0cd022144b689688cca25f0db41a5512d8bda028c04f8d010c8a19f2895d027099144a60e783c8a24f03041955125871e35f2891c9810126) (ReplayFast.packedGroup 6 0x1fc02c893d01061afc0fc81b50396278468e860513e22bfc66785b90b6e1a3c4e280c3098212e43fe80e310ca330c18d835d10f6276420f82e708f1027e02b89e913ea1c1c4f686f10e2a2724105830106920d140b3841f1a0217044f280a113b231d44fc8619013e211c0518836813f17044f289f91a62276420f833b062a260404f8093127a27f421e8dd7100e0f2c14f906f1d3603a41d04c7598d62cfc4268c9713f931ae02b89e90e9e1ddc88a40a180ae27a44fa86f10e0e27b438a89c904160c041a2841f205227f405188370fbe0282051c78d19c61b4a050c5c113ca27d405180a10fea20fc84a89f898c317bc28f4c5b8c722ed2625c1f5072a0cc2595c42d1bcd275614d8297049102760e681fa80f70ffc40e405780f627f404e8057107e27d24a2c86f007e093229fd06b07e1110e0718baa80af312c4fa89f900ae110c04e807b13fa211c4ec8d310ea227c45958ef90a7e1f4c3ef87470d3601644038b710796275414189448a7f17044f280b30c3216e202bc057138a312c77c89f913ea2cac29f870f0e320e644f689dd0d0e110c40383cb164213140e985bf01660ce2625c9f9010201fc0418f3f13ea01ec4fe809d108e27641f1910098270a0c3a34b2b9a6201ec4fe80a301421d3c3a890f70fe514fe03d89fd0d361bc437986ff13da27744fa8c6b09ce3aba04ec07b13fa02743788cbd0a7d027604e89f9165634c2605c0e306b92f9610e8354965f108464c409d93ea02744f6807b13fa2cbc38689dd0142028c3d487f50e9e32d44f886d58d12311204ec07b13fa32d44f886891a02015c4e280a3013a2f944ee88150e9e1aa435584b70daa145c28f84d50e321b5c4e48cd7041627344e880e321e12f9603d89fd196a27c43448d01102a2efe3a78c448a7f14fc4fa4b2b80f627f467289f495db182465d49c188f6120415e82e8912f1e8c4238665889a20da25dc6f3163d015e68085c113ca176c4fa807b13fa12ec41f805713da1a1c59586f3196a27c464480a3013a225c4ee8665163e1aa436a84b7097e147c28b871909aa272436b8cd71342075c11e89cd18fa03ec10b8c7a8ccb01ec33289fc912f27d403d89fd0976015c4f68687188a19963a78c9e897712ec4fc453f80f627f434d80a301421fdc3d18c12897717044f286190bb627d403d89fd012624f4698875d0eb6339442389d922222bdc4838cb32155110e2e08c8c842f210c5bd405780ae277410b8442891b072c577444380ae277403d89fd1a9a2e6a10bc70d13e90636180834880af27d402b807b13fa20fc4fc85c113ca179430c8cb280af01ec4fe87a90dfe17044f285e500ae028c05087f70fea1c3c3a789c9070a00ec12581dd188a131473d8fee80af01ec4fe820100ae1bc46a686e680af015c4e883710b82279424689dd0bca080410b86ef0dce13544fa870f1392080c103803b0a0213fc2c985950976110c0c680f888872604049893d01aa034c570418d8b8227942f2803b00f62604049893d0322061c0c68adf00fa2bdc43088e503ba034c1868e3501ee0d1c14b828d014e0ee422144fb8d1a44ca10bc07b1a9a27f202bc0570106020403f821713b2080403d89fd08a60d541c48f3f09f6340429f89d50cca125c5b589f48ccb01ec4fe845319e514fe0ef807b13fa27046a489f90796210c40c4217891a277402b803b00f627f427d85c113ca17941008d01032203e4067835d083e117423d89d507960f4c4fc89f5107e206202bc9c9040201ec4fe805713b202d62298c2480af020c040807f139214fc79f807b13fa13ec24689dd067617044f285e504021b0c4c0893d032219941ae80cf01ea03e463980b500ae0b1c10b88bb112e22f478388c911c22bb40b58445079a315c2408c6905d12bb637f85c113ca024c49e86610a8a13e443d81e10d59015e03d89fd0cca17044f2819100fe015c77a847b13aa0f2c67846658b82279420f845d1dea275229fc07b13fa13ec2e089e5091a27742f2820116a60e2c0678355083e114c4ec819101ea11ec05983cb066513ee1af8385070627244ec84531af9123603d89fd040227d40c9c7a9181501ee040807f0106199479f807b0de21bcc5df8c9313da27444e28c4b0602332c03d89f50dfe277437989ed0de2028c04e8b9b09ce1e8436a851c80f712344f68083010201fc3328f3f00f627240ef85c113ca2604049893d09f627e46eb8fbb20f63ed443d81930ff60c1c8078865200227d46a589dc832724f40498083010201fc3328f3f0b8227940c989c506fa13ec4fc8fbb1bae01ec4e4907b10f63ed40ef8981064e1ff405a908a89f7020c040807f0cca3cfc03d89c903be064c4e2837d199613ec4ec8083010201fc3328f3f0b82208403d8e3313aa0fe44e487fb15da403a246c083010201fc3328f3f0b82208403d8e3313aa272427d89d919ae1d3c24689f91a020fe440e448d8106020403f86651e7e01ec4e48cd703be3ce42a58687032627142e089e50bce2604049893d1bae3eec7da87fd10ee0154183885f121612b480086d10f3239242cb81870c76198203dc083010201fc3328f3f00f60c0c6d884fb13b217044f2807b17ca064c4e28083010201fc3328f3f06fa31846e683030472260404989ed091a274421b8cf915d20d1c5c586351ba22b7c44388a1117a3cf429f448d89f6)) (q (ReplayFast.packedGroup 6 0x46ce3d891b2a3b3011428e51d78f7220f28eac38b1b59474e7008806a3a32bbc064806303f5349e1c28d2693db1b9c11689ec85570aac17e51cf8e221ba28e6c60316e1472e2318354a3931ef43df8862a38f216c41a51c59c1e043a8e1c5d91949314e25b8c52a3831e9c8dfc2ef0fe546f616782fca10f1e5c84351bb8e1e3f8a8dcc457106d46de6ac883723671ebc4314813902646ca8dac0c7066546ce19980c7133946c62f8809301c63a0c6d48bff13c946be30785fea35b101c2028068a1230804105809314ad3d661f1909108f62b9c61c82991e0204dc7ac51ab8e9a26d64da89f49bc710046f150a1871642828d4d1a7140e0db450151a787060dc452751a594260e0c5404fd18d0a3f4433d51a387960f345d08a6c85130a9c14451a183d61af28cfc3cb233b07a4198519b903220543be8d82a3330f4c2138b71223e11ec23c86130c2a442c57b8f00a323185457c5061908e46443d887af0022115c830519788420eca8cac27f0021464e24388330d01464641a883702fe192422a8010a31f107c5b1518d884e2d8a8c5c7bf106d4626115821d0e3d1fa63f4867ea30f0fdc1fa8068a30b1c244f65183880610040345181903220542018b6ea2ff149457c4e4b9096392a8bec7bd107a1624377517b888e0d52618c827170a30c2885c29f221533be14d8ceea2f30da41858203205145de3c68d14a2eb45d451486fb156545d63798701145541de55c87011461015e02b9076a143015c85050b780ae42da725c0571c9542b602b90ac8207015c081400f80ae003a6c1c0571b052dbe02b8b6e8ee3015c3b84d6f80ae35ba7aec0571eb9359e02b8d6697c7015c5f14c1b80ae306a5d6c05717592e3e02b8b8e8023015c0084b2580ae2c923bdc0570ef535c602b8d70963b015c58e4afd80ae2bf257dc05715f526c602b89b0933b015c4ce497d80ae25f24bac05712e925c602b8970808b015c022404780ae011a58ac057162901a602b806892db015c4b6477380ae1dca4b4c05712d145ce14f9064a2e31bcc0f08b1f053e0c8a8b7c4e50dd145b634386f30d5145ae19a81e9006543fe34490fea2d30ac40fe5167879245960a28122a2c70e4c741421986ea08628b0c8451bbd31d64308af7060a31d28afc05703ea3f6435e855f21414576566842d1505456e3fd8348a2b329541058aa88b5f19fc34185590b5d42be02b90aea2af054c20c5155818e0e5c19951538c3231028a6c5f71449409602b87730e8d1f363e690249e67015c799514b80ae360c3bb8d849a03015c1ac86eb1a021b9a8a3c45f07820b6441e4deb82fe37aa89ec2dd045d44ee3a5874505b20a1289bc05700222402834c05720d22052899c0570eee36145f14fe584163f92891c5830a692cee3888b3aa22b07ac71751138f7e20f2880c67f0d0217ac2d74d978c0a365a3f1c67f0fc619f284bc4e90b46425a87bc7070dcd34e62ee86ff1a7143c638486e6a117107c5c450818de6290a839c78f148933c638c8cf0a0df0dc451a506b90a2437282fc3d30bed40de23284631e7d40c6105820f03c540860d486829fdf18645b84fe7a15603127dcc5ff0bf205948104f958c923e3e3d788349e9b1c643fc4f4b85ee12aa78fce1d14893bf602b87f10fde0bdc2d48b1d12ea206a77cc57b1e890d3621b830906993ba615182fa9d87015c33781a715f61fd275cc22118493ad6057811a9d4b087c1324ea3845a1b9a74dc58913c93a5e15883c0838b07141394e7f905220942fc82cb0ae630c273dca37061228d2733ca6b03be287a71ac17b08cd38ce61c8a8290c7015c4314e2ba1a62842700c6190c1e2a622d8c57b0a9e16c26d6c22106a935362318d309a9719346a1c7b9106934c63dd88369a570b7c3e24d1d80ae00444c4451b8a3614742ab84d09a2f0b441334d0182f62c52679c04304d133c6021826699cb0b744eec05713b9338e02b864f00223fd401a8cdd80660d7266dc3091c01012618a804899870de47ca4c979042325a06dc31501b51f0e3aa8fe68f83015c0a180688c5b1f0404787c28c5318a4032862c997b1fec71540498472012265ac5df1d4932762f08f9281e3006c0784c998df62de264bc3151d85036e41080da992700b474b4c8d812e3ba263ec96b1d4531ee1ba8f1e98eb0dcc73f49a18dee2682637c7051c6931ae37b8f4a972f1eb482f456b813615aa5adc02f1ccd27f63d986ee93f30e3c81b41c78526071a4fac2d51df925460e689509237015c008891a93e3015c008899093db2d6c4f4c05700222d1a4f2c057172d2776008803493b307e435f49d18c3616e24e6c3e306ea449a2e0c1d3014312dc36040839a2e1ada03fc38908a60d5202cc4371715015e77c805713d201644ee807f0e2627d2040cf8f0d7d01fe2e089e500ae27a4040807f0106278430285b7096e02824e4c1ef15dd27161b08cda930b02cc2df49818416379a49ec18918dd059e2048f5a814718d402dc6090cb1016602c84ed00b6133202cc05713d20164050c6b718d627d204fc45d06a9016602b89e913ea1c5438389c918d601641af837b070a0dbc4e689c513a2038c04986bf0396430a02cc9f518d6015c4f48059130a2732049c0e3071a0d6202cc9f518d6015c4f487070b8227942f18715013e274418a85c113ca178c4f689c900ae27a44c080930102) (ReplayFast.packedGroup 6 0x4d9e1e082cd09454d9617884a69da73b4c1aa47e98fd219f29b1c82510521e3c9a35361a69220a29afca7d17b6295a9aec5dd15152b5656a836d06de28829adc57f0b1a1fd29acca8117b6296a9abca2b0f1e28b2969c7b1108e4b4a9aac30120914d4e52d842d15014d462c4858d0ddd4d3e1148010a69b09dc0e84b6d96da19ea96ad2d514614d2e4139349a2ba29729a3ca7f085a29629a2c28307914d0e53e875115014d06008822725034a04008533f8e8a4c043e4533d845a0d5299dca1b16f228d299cca8114b62af44d48a2ca66f2b2c30c8aaca60b4c145605313900e4aee95d9313146d4cd606f8862a66729c45b88a82a663345451c532f950a0e0451852d9955229a496c8a7aa6570d54080835ca5af2094414932b25ad4cb64ee886306b54cae3c7931ea65329b481d8a42a64f02cc19b532594c62b9c51b532394e2325c5235321800a29a2779cef314e926964d28a72a63f29b42138a7ea63b10b4531531b8cde129a975d2eb104d39c6184836f1ce10086019803500414c661bb8f58a62f0e2c1985315957e2cdc562427387720ed41618272a6270f8c53153118f4620ea442c14511094c3e113835ca61b39844f1530ba3d6078a984c5bb027616da983cd530ff92d1e4f48e2d168d4c1630c8aa8a6070e5419a53018e8a0b643a552ff86ce0df450152fd94d62ba452b52fb94ba33e453852f994da33e452c52f78436074297ac08b0f914bce0f88330a5e34aec40252efa59e2092976ca6325d710b452652e9894e128c1cb893ea5cf068472c52e5a32a1d1a73dc42114bd354e6a98e7aa5c70d5c1aa8033044e218a970c7ad05e249e296fca650bc629a2289ca73086e297a288c5130a2219ea96eca6b084e29f296dca73084e2a1296cc78f1a294b5e537842715014b560ef8a48a5a70bc43fa4dc994e628c452f8a8506de10846e452d1a572201c6208d62a59f2afc3c78ac4a59b295c1b38a40a597176451352c98f461d1a963c17b10c54b164138a5b0f1e2962961c36f16054b061819048a57f05440a98336a563023495852bda35a3eda810c84920414ab61c68334a19f433c5398aaf150a292477a8a16a19f4ab45348a63140a433c51b52ada55a4aee1ec83d3147137265398a5f1582372451852b994d62dc453e52b7a4f611b295ad1ad06654ace9418803159547ee16f91faa563023c23652af8dde353a956c807155e2a144ac8a16a5570bdc94352a9a506200a953d0af066d4a9601985d2a5472b1c52f8ac11a8228c2950cb3714d9431653690c5143d4a7e3e389e8a53b1544266529ba35a0cda7f7ca75150e3fbc5585299911a250a660c30319814a5e0028a74a52b0c0c949c3cd20914a4653a8a87149628641818c7aa51f023c2334e679cce28da839d07314854a3653083671495207e3a8881ea5172b1c3c78ac0a5130e641995287909a1fd2942c5dd1521134e288855709a5141e03280670831133e28384cea507386c565528184fa074293fc45f08c2004293ec17b0ba549ee16f82d70e8d49e642887f4a4ef11942318010977b0c0c5de5275821a043c0a480cca4e729c45418a47155a3bd450a4c998d1e3262938d159144d471e22991c6a4df46b4936c389066149ae5678ac719062b0270fce1f159d49a655a878f1565499e5669265957e320c5624d4f9a9e2ad43478ab2a4c72b145178ab7103e291a930c81d102a0fe442c525f86620cdc1cc80c8a4bb1a24356525b86022c0a92ccae724af200c30c8a7aa4ab155c2664f3786be0d9c1ac8ff49d8f3cdc3fe843d1d8d494e3ad829f15f149460bd81750791493e4289020886b1bcc8a44433886610d456f4fb783ea0e5419c497d909e3edc4be524d830e19740b480f8a4970824924c7930da5491e3238643126b004449a4b3390a22cca922c44f0951490e17c870f04cd25262078948a48301a48d691b4a47f07a47524bdd8b562f7291ec71522bd48ee326864f1fe948e610f9208a46f1c2c91ac1eb163548ce25b8d18888b239422252318e161b9a731c1151cc5473e27391cea45f0b6c117522d882e1462915c64f0c9a2772913c6451a5947960bc83c91bd60a9c1434833a3ca19344198831105a338c907c22d06ba33742e88e2c90674794326864f106620dc23189e89067479432687bf1066338a8f2d1e5106a1ea491351e5a3ca20f490792299aee00d41ae51e588c6119441791e5011227a2913c83908c611948f28012a44b038c2f685d31bbe20d42328b14967f2cfc40c840d16dd488e071922187220d6a1dec7b10779487e46889c0a43b08841ae521b84420d6a90cc6492089485e176825ea42b17847e5516f8f7a45ba909c2251675484606f835aa14b1ea48524f258182298c7928a84a41f03948e4520d8bc21774504432f88ca0cba905c4e91ae2116422d89e8a4131c2c37552078dde1eac3d68010a40b0394228835ca3df13a4228844f23dd480e1c78c02a403111c1e151ff844a0e3c38791fd9a0244928fdc2d10fe947e60a481ac977f2efc3fa51f78b1a05fc16f8010a3eb33bc173824ea3e7062c78951f188a227941c4844f10c60d628f7c011006d47b63db87b510c547ae45a887aa3d303942328d770109479e3d48847107535f61c58d7ca3cb08ac0088dff8f7a37fa8f1c14b035547863028cbaa3bf0e2c60151dd814a03728edc4070359))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0604c8f009e6f277479b4049904201229c4c38927cd4d9e04c9388a41f11249b35193905e464a8f2c7bf241d3b0e04591e48ce319c47614ce38c9a338aa71c6f319cd3dce37e8f72a86b19c4a1a53e18dee4f82996c0892659492e347924aa3630e348d84efd90a23bf2a47c64b291d50ae179942aa70f1a4c9c352ab8efe4aaa756c5ed1d59489632292249eaf0dec7ab4e23874e388aa19c84d286552064239480a0a314f482854e187122d9a923c645248d3d764278f5c9be705b46f94057856a015a679c39b19e5537e04b8099090153763b686b8a9b7062432e54d98f2608445b95037961e40dc86654c98eda1adca6486b8a9af353c3fe54d58ff237dc2d654d3913e0472a68d0ad03ea09a413282ed046d533e0fa9316a15b07bc85654cd8aba1adaa65c1ef1635532694e94c7a60225443a5401586f20052a62c2b100d1530e3fc82d30f9553060a180c8a97f1bdc87f54bd96120ccaa5dc0c115e952e62b085590ff152de0028a6ca943528453854b5800a28daa59d323159952c616d8236a5eb023497a478b8ac21e2a97ed2fd157552be0088012a95b131454b54ab8612293aa18d431066152a60e58034a94f41cc52554a595221e3c54b54a3a4d22aeaa4fc3091b61519e06194668d6320745b786b1293d528655f8a8314ba26a4517549f82860cdaa4ec1f512813f2e5568a83148e3f2c50a528f811a4a3aa4dc4631079526679f89f118ae44da462c47908f60ae40ac88c4a7bf15249ef549794821a1c521549593e210847fa5493811a022c3e2549190922fe2a47c84920ad471e8e3883ca91b05c40bd810ea91704e42dc5489872a07a419c52b5872a4ad2a43c3950665521622a84571a39520e17984a0a6534ca456054818f62115441d547f9e7e0f6489b547da4f61d1c4a886bea8f7004448b54798dae0d043fe54779c4a2b1aa3ac669145951ce1719422a8e3118c41b546f834e1a02992c39b09514bc69789324a8db0f64610546b931226464808b71132151a61e588071a3949d6021839b0bde49d2a33c0bb01e151960ad8194a8c71a1c58f80f10d5151862ec8a0ca8bf28fc2f38a00a8bb0b540e78236a8b717bc6f852eb90522e143984d799af24bac53154598ee62072a2bca7f06ee290a674c74f19d151562f88399018e06946f85453903a4a240638772a8a30c643fe4daf883e36baa27caaf0bce285aa26c31d0d59512e05b80b0a893178450752178436485aa23c28303a1511630e8802a88705240a58332a88328145038b71142d15a62b68568a87f213440d84ab03462672102c2051ef62e9c2bb84dca87b2c0442f543b8bd61a0aa1ccabb1586335c5194e8d82fe3a32a1bc2d7078550d617887a71d8550ce3bf840b103550c60e98b20a85f074c195542da30e1124253542b872a07c412f5429898a2d42a13c8c111863f6c6315425871e2f940105423879a0ddc23c542194d20c0c51f541f826e2702a0ec75d0d560a6c402541b8aee15b469c54198ffa505e18e85baa82b0be41ca8851235a128aa09ca4507b229baa08c5dd14ed1fa62f687e8a81f21445e54f4187963d02a06c39b035212aaa05ca6d16e229faa04c15100d1501e1008434a80b360c40c5403817e03d2a00cf5921a310bc86853ffa16a28da9fec097013211fa2b4c5690da14fee6c1881ca7f324142cb4f8b8c463e2a986d30d0bb2278a9fbc7a705e2112476184a6a7eb06442f38cbf0cc6150c8b653f3815a03d29f8ceed104e0af41638248a7df33b43405017920a405a9f6c5970cc54fae06780f4a7d30e2427193e7a3e24b8a9f2c6390c762b7c57b93e38c3e0f9c40353e184121e6c8a453df8a9a1aa29eec74f0d5544b61f3912d100d3fde3ad8ff722d94f6e017802d0dad4f664e5837b1f5944661739118999b0fac66651058c3a441204ec2a50139434688890d0a7af033c2e953d5898e1d6c35450518ae241429e9cec90966137429688c311e14f462f380faa79f21449e6c1a917b94f2e00484dca7930fe440d53c782da05040d553c58b5617ac33d53c39fb61cfa724c7991c914f060ef90fea77f21441c485a90fda168c8d691f109454ef68f88356a777177453250a1a142141c98b53b987020e0c4ff53b794da1e3c5375331a66228da9daca7127672ba452e53b187022a026b3c1f51ace1afa9d7ca3b06ce2942996c0851322021c1c4932ca74b21b448593a4a74f05a49d353ad87b24eae18183b2a7530dec1c28a009e53082479453a782be03e29d2c4ff0a02150c2cc53a3943e0dbc52643f587ea0aa41e053a1a59e209a9cfc61915154e7617882e0a7371ebc3fa53998f5e20ea9cbc9ad0e8d4e5622d84590021126e33d849b0cf94dee4d6937b03f14e4e1cb9240a7230d744c6538fa4f636ca9c6c5ed249d3a5e74b81f8a443111c910536588924d927bfc3e91efd4e2e5188385142d4e2644188c905d54e1e0ea8305040a07229aec5d926b94e16558938394964254543538187860f1c16b8286a6ff0c04665537d93de26cc4b78f59158d26065608a31150a297c4c08a48a6f70ac41e24e239c463bca9bcc677094d4dde5228c39150139ee73d8a72a6eb1a3c36b53739522178c55553638ea229f29acd36326b14a9601b92a4a6e329a45b88a7aa6df1774547536d84ee0f229b5c58d0f8d4da630c8a549e3f3c7c70e8b831459) (q (ReplayFast.packedGroup 6 0x38438c839b008600ccb0181e909a6133c20b921710c6584c326902124be0f2cb0756138c5a163c3219337256558461cd80c7034637c28b5c0e10bde0e6c021916b2c05583e8e98acaac0700cc0f4921710c6138c28b859b235a0cc28b5c39b2c0603f48b5560da85601a2b01d6090e2e133c25b80e10e3217bc1cd80431be202cc0639603006607a490b88632c1a2fb65f68aacac1b190c2d28517182e19f2b05c1e90812497ab04c0e10bde0e6c02180332c0f07a48568c070022138c28d56058736010c388923f0065580e8d6948300d158064238bcaabff023c04582ed04ce2794250426583d20874132442385ca108c7be55fd8e121adaafdc5810b1a1a0a578c0a902722bc2afcc6251b0557de533903b147957d6416882f030157ce3b886bf03ee07bc89d855300d157c63448c76abdf05740ad8346abdb178c54954ada95a2aea60fc76b183e1fc2ad4c1f70d71526e43189dd2b513b9e3dd949a82b31c2c7ec412b82b204ac77355eb8eae1d6443d55e988ba20e2498c0111261579e5108385140d4aa63ff92a8abcb0f3476794e4abc7377c16f8834abc31efc41a5325833a4c92aefc7b128e139be73780c4abbb1c1c37255db9186318aa30c5e128c1576610f90a4aa5354a455455d79b4e4ae2a82d5050b6d423641e908d10714c464239310abab073c11755d38416093211bccf3039608daae8ca5d06ce291aae7c11d077157363d488471069572e37d8b72ab9307d436055c781664c0a152c2a5050d57160fa83990661570e1cc94feab830894918557b81be55eaadfca6f0842296aadec75519de1aaaaddc1d32b7302cc84e558dab1a2adaadbcab70dfe2a4a572cae5154d56d62ec8a68ab6729a452a842114f556c602194feab5f25c40f98068ab5b0c24a6b522d8b6248b2ad5c3cf15ed56a679f8b531e65249643289248837128c2549187235a0ad40a5841aab4f186498955a594c6317c51c55a3aae62a3cad0c6ff1565567ea1087fca8eb51d4522559d94ca399c3448cae854334f41738c690541566e1e589c4aacf1c44ab355999526311455b5579aaf22afaacbcc4d149956563f282cd0e8d564e07c89c2927f24fc253516f844a45baac8c463261d563e1c980432a553eb64e58fad138d56363808a2eab172ae45d48ac0a3431c5c8d0521d88c64872837d2ff20de2802ac4cac72afe1ce2ac3d49302ee20f2701c39b1c0556160f786beab070a8c250556faade29b2ac0c5490a861962abfcac70d122ae2abec4550f7620eaabdc38d06ad55e637c8a929ba70bcc6e9557785ea07c41344cb18b2232c2abad56b149155ce37986f9151955c61cc915eaadf290c1ec8ac0aadb211c81f556b94e6330454255698dfe1c04511556784461ba2a4ac191141d47461b989fea26f525489b4d17a51e119c4f28d16937b47444de55658f6e1d32ab1ca7117162972ab0c7bf1c59444e22f9112aabf309c008555d950a10b452f555b8b1216343724fdd9fba0f22aacc2d3059e1b9aaabc2d505b21b9aaaac4c503be288aaa9c27b0ed61d1a76bd0ff1dad38160328e04aaa3161c2c18ca8aa9f09dc1e3554daa86279458a86e6aa970b7c3e35549806a00dc3754ed79dae2a42aa3ca410602295aaa2c6eb0dca0b743e355438dd6339437255418dce162c375553f8996460aa52d4a5151d54f655f8ac52a771a3c39c53639b821dea57ec28115f94d4e71c9353085a4d8aa9cc2fb05460ab41e041fd856607f2a9ad5350d6e15540345537a17a11eaa9ac6bd05661adaa99c44d107154c60608328aa3f0bc4227951eaa5f25bc4d989ef15f154b64b389ab13ce2be23c3c5610f0d0d961b28ccaaa570bbc1108266aa5329a453d8a551352289a37acac115721a1c37a5437a86e0f1aa93c7f90fde0b4c17d4cc38602330aa92ca31002a2a52a91c75114894c7607288628deb1bd45904e11818203ea2ebc5d71c2136b61a38e6d263925965348a7b141a4a4c51f45db8bb625921b4c4591b590d861b08369143531661b08c58980b038c6025521806600d41ac551f8952128c0a581acaa3b107c13590daaa37169c3fc55198ef23612a8bc06500c61e1aa8ac1ef288d544e03181f712e1544685790b7066607dc06380689a8f27744318d471fe93f767ee8286aa1f21bc43b803f03b6093aa86c4611071542e26a8514aa1320a4412841f0f1a2eb2a83c42d06c23d62a82d4670645540e5588acf1c42311aa80c4ab05a21292a7fc1f5215a09a413282cf046d53f60c8818f018953ee62794bca9f3223c0625257a23e495aa7bc85105e21d943d387f0a4370e4c90d54f5950e3efc50c54f38fee35866b087f09a63115469854f18f6220da497c011125d53be3b2927aa8c72bfca3154ed8b0220d2a75c2f303e633caa74c5f1033e19faa73c4cb00d137d62f885ab1be9539643b887b10be22d405d832506520dcc0f253e7884a33025d8c5a71761274606189d09c931bdc72448798f2e21e279bc8631e6d479623191e4a1d717a48754d278e0a349a8aac65301b53b0e0bf8ec2a2671c4c899514b8e26452a873c40722a93d261fe90e698471ecc0118b9f106a193c4f482d70e9a49ec2aa89e522461bba4a4c84b12922c748cd497d909e25f4611897481df1bdc0774e619cc23d224b2c37512c91cc62bc8730a0b7398482d4ebf8bd23afa9b0c82126c1) (ReplayFast.packedGroup 6 0x2e3c48989830c0a16dc25b85b90022017447d8027064654140e9947b0d7e2dbc3c1876d0806368a865c021083e218c4ee835d226d244e79f801121962dd44898123028e01ea4b4c969242d491e48d96510ff9449e42e891aa197004479f8fdd0246018c1fe8da29a23184c2ff8541100519ae01089f10022218c4ee8ddb0cd524462a68877053a449a335c0110026004401388e711f600844f88d111a3a4c6441082390cd6526c235466b804227c46888d1d21963fd41b6912d104e19ac48d879b1a2234744148b85004a260c5c7801111f6239c0139655125e278487c85f70c7e0a7c48850cb9a22347401089f1002223ec473802710c627741ad835f07163d6479f4ddb883e10b49c84d118022004c0128983004227c40088ddb180234426edc4271c962402688c0251306212c335891b166a24c43b38d1096ff1b1c36586cf28f119ae008803713ba1c3c60086e8804b008400890c913e2004443189dd17b620a4638898c8043004401289830cd624d486480111bb6432c4808b4b122e00944c1866b126a24dc68e802116fe3fd2865c025130619ac49a801100423fd421b90ca9be727a448d4ddb80223cfc6ed8367004226326edcf3f002237cc47f4021804a260c33589350022376c0104df3804a260c3358935171e11bc0088031004e218c31a8b63104a107c16580211fea0c0483f8cf912023adc493839b248e26241fc83c31be6048c0a18106a48f18d43048dd71e6f3b64646865c9973593c79f466b8cd632e44f080251306249c0d6806502924ad475b8f3e8cd719ac49789e1004a260c0088f37124e3adc79f89371a3a17dc00983cb2c013cde4318e038bde380a65cc66b125e218c24492748cd727840128983171e004401888630cd6249c1cd86050b7216dc05984b7098a041ca3d81a31be6278401289830c0a004465c8f3f00ba3cdc923832303a61afc3a78b6f10163472923c01107965924a3f898910862dbc40b4cb983ea4c0a335c9e1004a260c5c786051d6e16e42db8f3f01661314b239302830f061c82d402590c600444ee94af10a2595c48d866b126a491c01295331fea240441a83090f462cdc498466b8cd6004495285ed124e5954497965712361be4a5782f9171e4dfc38a89170d0e13145908f930b76074cae38f3e97d7201c3018b328cd752bc17c866b28f61c549bf466b93c22084a5788512caa24bc11c8b8f17d617b43358927098a3e4c79f949b281e32e45e64bebacae246c3439655125e1be45c780110062218c5f58927098a3e4c79f8937072a50c46878d1cacaf52bc008803713ba1c3c3754d1f8c1e347ab2ac011006e00c42f580132ca716ac38c851caca3004401b89dd13fa1bac498870b0d12245ab27c05d0ff9583e17c87191b0d4dfe008803113ba099c131835f072a0e3c1cd81d31e7e3fd49bf892692d325a4b07564d88a60d6a5c7c011171e004ab24c44d07852e3e2ea8011006e00c4b2485d90bba260c49792a50e1a1c4cb258631248e246c268841700ca2e3ab25c5ab0a2d2e3e412878d0f1e2e3c4985649ac92177449756498baa004401b80310a3a16ac2ec8982ac8f07d4a3d52538eee327a747c06304f640926fec84d1bf939367478d731c9a3cac75f888296ff194c00888fb11ce009c5bf85d91052373c21e8d73188e201c76c9252ac8b17ac27385d2ac87054c31756418aae157434056078bde010c1cc80e12c0e00da6aecd5d14e60c2452f4d61982a55643d68d60ac7f02fc2dc55498556128289ed13d0dd54456112870b2a825704aa48d77222a4c72b1ec4090eee3d6ab1dc55d257e18aab1cc67b0d0606ae0a681aaac6f14a43c88736ac6b1c0487f563394a629e45508a9f0f463712895c5f7100616dc14f81390a9621dc4358055112623b449096352256031418d963322d61ff2895c009015244aab1ac5b70a96131425c875f2c66031405480a70ffa1cac8d756338b6e152c57f8cf310bd58c600480a7235e17ecb17c5710a5d56ae1e895aaac5b2b3c31a8aa2ac57448c3a25629a6d2297ab13c68915014bb6172847ea1c7293c8718a5e9fe30f1c1e081771fe13bce7798e2325d938e671c8a5e9c433884567562595362a8c3a88a9eac473fac2dd9621952a131455c561f94a610b453c561d8c1e2a12b0dce2317153056aac8c14ac33023c17d56178c8a19ea05ac221016958560a5816d035d584e40188070a8204bc8b9561194aa18d452952f3a5e601a2b07c8190eea2c72b05cfd51641582606085df0b7558160fb806895c3135c26c8ae0ac0752a419854d19c022a8c3028aaea4bf143c7075217902e20542008b1ca33b1ff47da832b060e217c1f08876a2d73fec34a875e99e73ed41828d030ebd30d65d18ad708a22c525fec06916de36125f6c04305f20e6c92194a919e512262f7848889a7380440142378736010c11b8266891312241cd80431c0606742698bed186a4a925f6c4d309122ff2269c48900860e6c08680b317d6134c72085890afe1c6428b84b717d9134e2448e03033a010c1cd8c35006e010c1cd84891c0606742698c3583d2485c00844d380860e6c01a8b3b012630d4a68851a891317bcb0884892c1600ca267c5610c5512268b584cf01c20e6c021848901c2038c1cd803303d2485c78c846c891311544318d4b0912467401944cf8bde5844b0496050e2e))) (q (q (ReplayFast.packedGroup 6 0x4447d8027120251fc0248f3525d6209a29ec05d126a11bc00888fb004e14f402e893500623ccc37d801111f6009c20f932d1fea082c21e843f041a221a395c05d126a004447d80270a7b209c4148b850f36221c31f88fe841b2ed43cc85750db105863fd8305060e219464988870f361b4a0afc44706b90176008815f122e1a1c4f081611a3a1ff402e8f3f104200c479988e7004e218c10694bf1e7214f44c68d471756183ca35453d8d0e1bec1b7820b16f20c341858257174e15dc25689250f3d0836008815f122e1a1c4f081611a3a1ff40188f3318d61bec5c788fb11ce009c0eb860f1fd64f542db84bf0d4e2bc440441618022057c48b8687197200440af891700623ccc37d81610e9e2c7c0e994af107e466c95f899c82c31b0c0b0820d0a7a260c335c8410a4e57e440b453d802200c443190c3071a249c4ee835d083e3ccc49b89f1070252bc7a08ca0841b00c47998011126e27c45c78ff51352240484e807b0166328a0b0c01102be00c40fd840f1942004a0afc01102be26240b0820d07fe33fca57420d971e00444f08031041a260c30285b7096e057c4c48f3f00ba2cdc498876d09621afc29a806703f112c63b68f60841b0584008815f1312392c00941618022057c4c48b8f00623ccc4f0869b11f6239c013890102c2263410689f1070214f44c1866b1e7e5264258805d1cbe075425b87fd0b6e1a4430695e48cd700444a480128a7b00c47998011171e057c4c48161131a08344f8838113c21b0c43189dd0c0a16dc25b84b106ba430c20f838d124e0644a57847b107e2d3a258c01102be26240b0898d041a3cfca4c805d03a61ff434786bf0eda24c2106c9e110c600444ee893712fa593479f898307223adc4934161802224040af898900623ccc4d4830913e21ff4421868f183a24c43b68b3d081644ea0afcb8f00623ccc00889e111f6239c013886313ba183c7f585f7100616dc09c829f0a962bdc1068901132205840af8ff504162e2c1d58da30865083600889e1171e17dc7f581390c1e200c14f88e711f616dc2a5887f123e21dc44f887b0d36009c1d38d471f7212bc65e8b370ebd0586008890110c631344c88bab1e7d057e1af836f2c9a2632018c66b126a00444f080310c1e262430289831082180c0af81611e7e41a4293881912620ffc6c189010f020c24705891682c32e3c01089f102be0db4335893513c200c430289830c2218344898239002223ec473805d1bce3b5443d88b502c20c9c2dd81b703ca1314b2a892e82c319ac49a89e10062184400888e711f61834489802113e2057c1b6805d1daa2bdc4548d3f0c1e262430289831082180c06094651dba11ea0afc66b126a244c01089f104720044013886313ba26346a3890129362d4c1bb805d079a1ff4a4c83251daa594405d9126806319ac49a89e1122600844f88239171e004447d88e7004e218c4ee803102be26346a3890129362d4c1bb805d079a16e406187fd2a0a16dca4c8ed50bf212c40de853d29c9057e008815f12020c24335893513c200844f8836d0062244c5c788fb11ce009c3fe85b728d617ec2fc965109622e2c290853d1236070c343868f1cc651ec498828b0eda44ea0afc02113e20db4018866b126a278411c8b8f0022239c01383a702be0174186830b0b7202cc2db820d0bf617e448b812d095e131465e886710be228c449886f02360314020818502c203e20afc15f1e7e00844f88031171e00442dc80b30b6e083448b84c5125e409c4c483ff2512249c65d9274841b3cfc0fa909d28d20cda0afc02113e2057c61c8d1c82bf19ac49a92470ffe19ac49a83a7004227c41b6803113c2244c5c7801111f6239c0138ecd0b6e1ff42fc84b10d261a1c76a853d21965392018c66b126a244c01089f104722e3c008803110c6057c4c68d471202526c1bb805d079a41242dc892701660e4c803810682bf004439589890cd624d44f08913004227c45c788fb11ce0cec1b685b90b6e057c4808467165e0c245c58169014a1ff4b2884b112362b8c31990831305057e5c7802113e20db42dc80b300221cac4c48913074e44dc23d84790266057c1068cef138a52bc79f83ff12924a244c18191124d08364f08b8f0b6e00844f8836d1226004447d88e7004e4a94106887710f6227c4418fb91b6e12bc65e52a593c2004447d88e70ae218cc7dc8983114a595443584c1125d44de1d38b8f004227c41b685b9016600443958989226e2e3c335893513c200844f8836d0b7204e42db872b1226004447d88e7004e432c260820d125e18cc93ad655130544de1e5866b126a244c01089f105160f7c14b8f3f08fe4a2449381911306210458e8818841b16dc25e853d0bfe3ee40538165114622844328adf197a08341a250cb8b7204e42db88fb11ce009c29f887700ba379c57f87fd038612c442f472b8cd624d44f0802113e22e3c00888fb11ce009c7f585b7222226445b88803100e351c14f854b10ee21ec44f88f91f7212bc2b88cbd0a5e1cac3fe49138cd624d44f0802113e22e3c00888fb11ce009c20f89131a3a183c2fb91111322200c2db83cb07ca351c2a583c310ee10a421581131106368e2fd8571235d244e01089f10cd624d420f9083171e260c4f08605122611c432e8631219a52ba489c66b126a278401089f12196351c1b6841f2106) (ReplayFast.packedGroup 6 0x14d29bfc835106e3564996c17f00214c0e1c78ba4a147116485152eb811a023c234446b9526355455b4177878e0f040bb846aa56b35d440b52a588c2117c008529f8c9e00421fac3c307ea051c034436586020d9293ad1bd095106b6a2181aca14f177c7f585b7116202fc05b90a6a3233fdc402880729c61d748c8524785060f1a91dc79b0872209a91cca5519f229a2910c85128dd485e34887fc82bf115c22a815e9f2b21147ca51f5890e478a8c9c6451416180c3078a1710824114af1881900221604340919323c5319e3238c669c5f08a471786e6a26f175489b920d010e47d438481ef24723b6c35c80450a3a1f3c8b751f5a41a175489b8087228a1c348b7c5e11429451628d86eb043e01123c2cb1d0cf641a440a855b0f0944eeaad9542a26f139c9065127a76a2b323a0c55522461d02865cabb154e18d454d50c99c7a259a847c805154540fe22583c0a00f1ed43db80109ffb112c00842f380d218ac179940c8f8f1b9caa087c69feb28641b88a609ec307a40434f4194ba0dc450a4f3f8e1e0be41304089a3e235f2043c0850112021c00847418e821b9279ac803159d3cce10f80369e531e843b487f30a9e1d1276ecbfb0021397e3878df29c8f1c3c3d08df38dce00d610f80349bcf461c22584a69bb708943878cd29b47183c5524d478f5a1eac0084d43946a286c4dac20b1ad1225e3d588471a6e225c2c29351136a2c5a68ec70f045d32e6424903e9927193432784e72ace0042638c2a305f930f61c68e8297c729fc37d8a2096ef1ea47854b4f908a191441d4b15ac4e29f24f8c5f10086594a0d5c1ab0cf526463bb8bd8931b072c117498988c611948b7801093071c5cab84937ab8244541128ad7162a05ec1ac453da476193c326853c926b00ac016818d132524be41282cb1051249e1cd8b76924b00443248d429237485c5b786270806206248bc55d17c5244e7df9355149d23ee232801091cf20643138d6e83634a3c41b858d1071055609381b102a9218e047846a8e57131450445e587fe0f1c9c0806300ce0aa4315807a80630ffc40b8819167a2dbc3c18147257e07bc9c040278322179433140138c8a578a008c011002600c449a802712361ea44f44031804e246c008886313ba1cac4898d1d104200c479988e711f624c440f947b004e246c00880372a861c1c94f49018c4223fe3ab880291f7009c48d801111f627a2473c027123623fc4898d1d124a004420f89011042009c48d88e711f71e8400948e79e7e004499683a7004e246c0188f33006e23ec47389310f8e3ff437887070e1a245c4978c91188243fc3448c3d027a0774832490180623ccc0088901124e107c02484371e7e4cb44c64927804e246c47fc8ff104d244e48989f1126e24c44938103228a260a49bc92700623ccc008891313e224dc79f8827104a012448083f9131251ec4be90c9130526260188f33002224dc79f8689201e1d3c7ad94ae924f1e34492c0271be5244e4ee801110c6009c48d872b8e5623fe3c689e88e57376c41340278022218c4ee853d131a31c401346c9ab0216da013c05d126a20a44138b851c8e1cac4c1805d126a1e6c318801100623ccc37d8b8f006e23ec01388630ba617ac2f6892f124e1ff44f0803b0d9218fc9d2472b80ba24d400880311e661bec5c78e471306209c3cd88290c622e1401b88fb004e218c39586cf0ba617ac2f6892f124e278431f88e180764e92395c7fb00623ccc37d815f13e20e045c7805d126a1b5c008853d131a391c4c188290c6252bc01b88fb11ce009c43189dd0ba60d742f585ed08d224bc4938e4b13c2135c01d8d271a3a3fac2fb91f5037622c4578453d80623ccc0af89f107021bec5c7805d126a004401b88fb11ce009c431820b085a45e41a590290ff60c345ed820d104e1b5c31881690f362b7c43e85d310c2227426b84ad01b224bc2f589830b6e3df41738eb082bf1cac008815f131214f448083f91bfa52ba395c0110a7a24040188f330df6017449a89311a82238229ec0311e6600440af8989126e3cfc02e893522aa0c0c4c1853d1262012402e8b35126914f67ae8db1122d057e02e893500623ccc008815f1202244c73893891319057e29e8011171e00c479986fb00ba24d447d88e7004e057c4138829170a1e6c470836f04164b0c1a587fb197a51e40b484ad10da16dc48a860f1249057e008886313ba057c5c780311e661cac008820b06de0e9c29e899100623ccc37d805d126a004432b820b0dae20943cd8bb511f6239c01387fd197a12cc09888fe9323239c01387fb0d261a441a48865014a423a395c53d00222e3c0188f330df6017449a88fb11ce009c411816b1ef61cac470836f04162de410687fb0d2221b41a48865122a02947f585b9124b186432048e18022218c4ee815e8e572e3c0188f330df6017449a8f7b083e14f4475801108de239c013886313ba4f84104843d0da62634348932d2442219479f8927275202ec57f8f290b76188401d84c88a7b00440188f330df6017449a846f11f6239c013886313ba14f479f837b199a244c1d3872b124a20940b588e1041210f415e898d049248840ed892710f6188466748e191c2221c220820b0419249602e8935002214f4489872b11f6009c43189dd0f321e6c443843f02bf057c4c649139e7e33340188f3306f6)) (q (ReplayFast.packedGroup 6 0x40dc7a18a488ee32aac5098a6f148a3bd454046298ee24e22065c1ab06ae119422e8359010e5644915927708a6107ca5480651d320cc47e5969509c6174c2f780cb02aa18a458792729f972c6c26691890d7e1f7c7c74e9983560d64043959124560d5c93b845d08a652a40e7822b029e0cd420a87ff161e3a6478b4f25a3122c6a78bca4714e20c0c98a4e99ad624e220d5c08701ca06ac22e809f039e459c6d241ab810e038c4e4869b1d32281451b8ccf14ce038c2e680e50b8a021c307860514e629a44be81ab24ee420a74cc0e5024e038c2e685c5019e021c0da8f17107a2f9497191c923661ee45238e9906063c948d1904919ee55ba792c303166e26cc54f8a2d12de485c7de80c1199e3274875860d00193a665008a111d32284a78bc087083e114c93b8f251402281c1e68f170356464c4038a169e2f2804a308a0d1e2e3f2c50b4f258bc23c9451c8383258228fc7a18a491f972c3c7e552c1947a06ac5249045a57617da792c30306fa4b040d592931e4906ae42081ab20894b0694a8a791d6e29ea8d1ca43142229fc8d192c114d95ae60f5825f04c21c5c02356b78ba65ad6327864d23295ace0c1867cad631db43b28acaad5f167c2718514ad5b07bc04356abaa2a021aa6dc60529b55aa630685430b6d5a9e8c39652ad4b491c04353ab879a4eaa324c8491a9a192256dc04315b505060a58141248d5576aae8acead475a0c51a56a1955e2a140c88a16924b3534232892483a307bc0e842ab89560aac2525257a4ae2692b4fd0ad010d5a760f592f6ad37074c49656998c420f8ca0088831a7a229c4888194ad2f06a42f8867cad2b17ac5ff553daa7a291c2049695207a54f45238b6701662ab47ba860515415a56a9e8a472d2e2d9c2048331109e5a52b4bd53d148e2d9c30180b31eea2ab2a9ec303060229c452e899502265a5c4278843155a2b34a9e8603154218d42fd553d860629c41808a5d2d2e210c566844720ba0fe440e953d2ca73654043553d85521d3c135830114ba594c967953cad2f111c1fc8bb92d22205ab4ac40916f6205c0a88b6f05661dcc2b089b10c555a4e1aa82cf0c915a462b084a5094605341578068ad1f085c2b08816ad1b031ca7042ab85a20aaa6ecc3e91bb22012b45c1cb04655a262088332ad0f1134252568582fe5532782caa91e0a2ac2b41ca39085a292aa49c45d2bd220dc2c694930f8a0b647e683c90806048ab40c2db046959fe00891d181c2174a395c6451069175e2eb8c3f0b6e1cac5075165810e46548fb934522ca36520d5d5fb0b0206aa1bcc1710b5d0dd61ba8a0723a228021bad67f06f20dd4510567f94720dfc50d4f8f8c9a3e3ab3bd67715553c965038f251471465604391950aa959f63dc87bb00212d1e2e5864f105a2d1ab3dd27709d232a2b3cc0b3293959de5098a9f1d6e291293ec1211bd649f41e15675843e2ceab39ca67140a3adc51b536ba4564daa8bfc52922fd59c64ff9609898a5822339c6731e9559be3128974acdb0bc49434d659aca0042a90d2772a4146de0be91b6acd71d9c3a35669811a022c3e5500da01a0ef4aef88faaccf287c1818a1aaccb29e42138a66877b0ef4a3790cc9e2b3c545205663906e05fc41a566188ae129a828ca750606292a48bc4d10a2923d648b881484e315c413888c711ea01f431f9050acbf20e422b8010acbb06a442884aaaa3f022ca8f55198e265462b2dd5df0c91596617884550951595e873899c81bf037c50d837d13fe39147219657143e00142298e84acaf286c1be89ff1c8a390c1af90b2acab201c2fd83cb02260f12b29d33d06aa08ac14351c5945a1d4451443f58ac2015c1fa40df94360df44ff8e451c860d7c06f8851238a3a0a8dec4a1237a0a8c1e051bd85fa0b341e040df93fe06a450d80df238a12a425282ad237a0d548e2c453088e28cc64b8a1e81bf27fc0d480df238a3d2e7a58b1ca38b27fc0d480df0c06286c518914d094a111c6268a1ea29b28c41e5914c81bf06a492296530022114406f84a5238a17c47078107029e03328e2c1a91cb24712b29c1a90b4617b43424f4b88163d2ab28c81b090a4d6ab27c77d1029491617892448c932fe4a478648ac9b06a44268397081212ac87382f7133a2c74b135649835217c434256478d261ff40e086d6ac771db4aa08f52a27b44f43725627881257ce427881aabcb04541da55e39032133c40b52b588224ad2324c649002135466a58d4d1aa20042ae3cbad010d56a62088b6eab030bec3f9440fab02103c2088b6f2ae1560642094beaacf031cab35571963a149aab3c38d06655506b1d881ca9cb2104315400f80621db48348b3d001e054caf954bf902e20643c18b1ca95f1e0cad44c2b9856549a92ac50524a951be324946ea93753041995499ac0a0cc2a3fc4a509560b4417e547b96221574258546f8c9600426b8c70f044a35c41ae86e701ca351a6b8d46f1576292c6ed8ac90d12089438786eb0dce35c462f8a74a8df0894387838b1a0235f2908c393242151ae441946991922702a32c95d0b0e1d1aa18c2830d6e4e249dac95d217d1b7ea5486df0d714e963d287a7002146768098327007a0cac18383e11fd90dce1b981df0dee1a1c66b86ad2026152c25f919c90c70234431539186120c0453983fd14914e263a385870e9515563a3874d0aaa) (ReplayFast.packedGroup 6 0x2c9e2f1806f00ea18e459388251c9a1e543ae8ab4826f1ffc70d870f1a460bc415b870d2dce47141168e3919c61d3c42892e10b5204dc9c581291b9601a4a9184052dc6129c1cb81832dca17a401d8f12826f386c3a792e10b521ffc387870d2dce47141168e39026e18f4b1241379c3621441788cf9104a3afc3ca96e514de06a4a1640bd87d602f440381371821338e3ad8757156908b6b838e1b0ffe08b4b798e21169e58949d8860919c6479c85892d099c70cec8f28ce2ade708b4b6b9713045a5c4427484d52e06386c636801106ba0d5415b80cf2de6038c1af86f10e1e5b948e285e9007643ac28080f91e76151c5c89714ae2708b4b8884e909aa5c0c70d971318da00441ae8355056e033cb7980e306be1bc438796e5238a17a401d90eb0a022e1441480f90a8e4e9cb8ac13327155c4e11696d781ca48a2116d71109d25c1c70d87ff083e47bc9a1822d0022119422d8e212e2a1c3c37091c51a465c4c17296d7100211e2b8acc6d2e0e1b9a116d71123de107cb8387ff056e08b423184591c421b9cb89ce1b0e1e1ffc69193432e0e44b4b6b8b8510021534a9b938aae235c1cb86570f8c621ffc008864d10523882b86cca9010d5c2e38782250dd15c26497938aae0f386c3d58d4701ca5c1c043962d1aed5c1e70d8d470ffe0394b1280871aee183c22d92d0ae075c0cb735705982e19eab81ce1b2e031c34b7fc4e72dfb329c04351458ffe589468993b10bda5b9430785b7098a4512ad0d5732b414e6e423939aadf71fc46fb87caadf32acc3a88abcadef596c71c4fd78de23f5c8ba51458bbe2acc6a787ff2c4a2ad43ab875913ce259c4d586f90ffa429c7f581c1061e02fc369886b0e4e22947dc500b872e46b4063900b0949437e4288d4721be5bd2699ce1b0e9e21448a284e92dea5bec699506188ae479a699c1a102ae386c4288ab50eae1d644f3896713561ffc04385c30b9e4184341867f1c4216a43178129028e21dc0c090871a6545163a78e1b2df61ffc0438ca71c724514b2285d32dce17b4b7b51459c362fec043955f194e171407096f9228a5b9ab7dc8510c86191cb7a56f98ffe38e4b7bd6f12dc95bd66a3801105e21fc2b79c4e901ca557c04356f1956a1d644f3896713561ffcb12860f214e340e1858d02addf07a479f4c038726300a56ccad9010d5ba62ac85ac9807038c60153b1adde2a9a9c5d35b156a1d74a97535b8eb21d44a964d23a7624e2cb7491c506de38e4691932f98da024a691d6e9276247141b78e39265e4e2c1af92830e9e30f404990850396348c0498c3d210a072c8f880e326b61214198535b9bee4d6c093871caddf1d4455556ed8be23962b75c7510eba27bc57c8abcadd34ec48e2837b2a455b9e548875115194ec651893b106f629229d8ca3127620dbc71c53b1a65e4e2c94193b1108e21447108aaf187a107c5b18aa2a7634e2c99793b123e158b62278451002147c68f88c3ca76358b49d89283271641dc3a796e70126049c100858d2db649aab73c0e3271558b69c58443265d4ec69c5932f1c1e2b1c61e8cc708a62abcb1294d12c5a43f4710532fa65e47149d8838114f94ec68e287512761548ea918a40a7174e2c8e283852dcb284c3a88a0eadc721448d684a50946069c17b8068adc351bc41d56df8c9a479ab6ec8470f521fbc2bf95ccadb71c342d087ee8ccb211c3d48664adb35ab435f4ba58c6a33e2575cf490712111c5d28f2315d55b5e99990f725a159860d09660adab493cb69d2d328dd0bd617a8f4c927b196432e85471279427e5da8799213d5b465fb9190ad9f34041aa56cd86ce5b2e180907ead931e645a156c787225972b62c70f05f243743f988511df1453e31f914ead8706a44288926a03f0db4531833b06ce0dc49d18a3709122812350c6a1203d5b063079332ad7f107c88a46cd8ff61b341a454ff8e2e53fab5ec1a9072212a2b5dc7191aad59ceb39894914e159ce5378a71108219148068d2d1aa64a82b1bd3df1c9d586e2bc82bf1105580e2fd85f92c62046c03c852ea3b70be4423845317561dfc5e6816f23b51dfe229838f0945008617c85ab0e32583c3fc87670eee1dfc4ce89b12442069c2c68e8d094e0b7c0105595975e1ddc4ba8e75103607ce0f98b1cab0f191c0709644aadf188cb1f5469a222240443b90d1210e209a971c13728d12be67fb94e315f14b062178826a4ef18ec85e865c88fb11f41ae510f8c76443a939c70b186a4492895d12b1fd5495e0e78746a3670dec7ab832706563fb43fd829f201d468e1bd870117061ab492e8ea7053e385a6a6c30701760c9a492c841124a35348c9d46f10714626424964889e707dc265939289df13bc27985b68e633b3c398516b8ffe495a001c00322d52bc600c8af09017186440550378676586a7e5c1792b0d2596a10896490670cec4194fa18bba3e827a1c6fb1a813c9634796369d330b4caca47718f661d121baca311a4e2a520d7ca0b0bee285a0d5d61d14f1032e04381ab06b20d5cac894a908a6117493b922b01962bbcb0190ad024e3f2c8c48b0f0a0d049e27185ef0ba5032e04381ab06b2073c1ab9277019618a4232845d024e56449158453083e087411580cd0ee206bc1ba8107021617bc7074771a952021c7ca96951e490dd63b8837523461a3cad287fd284259cc62f92731402)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4a0a96e700220a2ca9195a1056e4f6c84f90d913de2ad41b483cb07d6128cb75838f2d9a38e21b4c05b1a9e1ffc7109097213e4f6c5f39625232217243ff8e21212e2f9c8c8843f087638e475f838f06d143663a88cfb166a326c4f3816b1ed21a646eac6151ba9425e02d96f8a0c3386c17c87ff1c42372cb72885100b6338c3a792790ff21e3438c88252c4a5b9c31e863f0bd2209c8a2867b0c06201c1e584a3071e0e5471c9523087a0fac9c54e7d9c360be442887ff1cfa129c2548bcd1f8b0e3ca918e391b965b941e593549cfb107c70d82f90ffe3884428805b1a9e2f9c3a78829104e1e3493492790ea2168c4d989ef157a5894b16863f1c725b4463b83cb1796548a6e5cdcb0c6203a470d874f0ffe58946dc85ab0be25b547108e638c1e338c4128829125e17ec2fc81630ae63f149c54dcb81d2386c42893cd1b735b9c699c5dd0ffe016c6a78be72c4a17dc3078feb0ffa16dc09c80a9063613140628ab513ce2244af5447184165bda076c5a32735016e02d8e1b08e21ffc0768e210f52386c9d887ff2c4a27a430792d093d321146ac822da8de20d2076c05b26861ffc1168e3906da4d4c89680ec8bfb0ba423f40ed80b608b49a98ce3170a03b4035806d271503b602d822d26a64d0c3ff8e3906da17f488580ec8bfb016c1169353104e1e3470d85dd1e165b9a076cce300b64d0c2388be715ee241c86c88a910ee243444f87ff045a38e45ed863126a62e1441393b106da17f403b8073205e1e5c16482bf06120c341858ab5225e11e423f885f0236033c400819501da1904b2285ff2dce12bc3eec6ff0a0517f63ff822d1c72016c9a18bdb26a62e146718b27271514de88b864088e31ffc1168e390bb214dc02d93430ffe08b471c85d92c4a182440383e71a66386c3ee8d4706da338c3a784710c6218cc31b883d2716107c2fe819108fe198c17182e50b221fcc38791c48bfb338c3ff962508e218dc02d9343045a38e42ec8609100e0f9c319938b00e6386c69987dd1a8e0f2c318914713d213a441e841f1dca1b9438791c5040e44bc5a0912a88e334cc3ff805b26861764b128609100e0f9c1e58e1b0fba351c32c865d0b22062423885fd00225c3c274858f0a4217e22fecce3056e50dc9c581130ace17f2699c7ff00b64b4430496248fbb1ffc1168e390bb2386c09b85378a6e388209bc7a91609016e09b93b10bb204dc9d887ff1c36016c3d48e21045a38e43ff85378a6e589209bc7ff1c36016c3d48e21026e08b471c81a11c3621443c6815719c61ffc5748825104e3afc318843d0e5e1a0434186030baa201cb128feb0c7a04e49c5472f834221443ee85a91bcd016e09b815700b61ffc1168e390d86386c3a78dcb2762214486e87ef0fe2471469185ab1a6616a417b96e70ea21bfc03489b313de192c710872f1862107c21b8ebf230e36e2325c64b20c1372e09b805b1c361d3c3ff85d91b96388442390612c4a1fbc31886091cf9372e3ff96250bb21ffc1168e390a6f18d43048d731db2398a09bc1370022386c02d8bfa826f386c6a3874f00b6437c9d885d90ffe04dc710962505e21fcc2c880a2826f211cb6e96f480b704dc70d87ff00b614dc0088dcb1c42193c8f34dcb9b96016c29b801102ae1ffcb128e1b0e1a5b9c671892f104a3f149c58b910aee1e5469c8ab49f8b1854403812f0bf5372e02d85370022055c3ff9625026e1bc470d870f238a348c38696e7045a38e4671863123ce388431a863d276221440d0872f2716372c30a9523100e0f2c09a8139094e12943f683970d065b942ea8c0e8e5f40bc21e8309104e3afc3cb872e8a6f1ffcb1281371c3614dc9d88fc50c6218d48f38e209f8b14dc9d887ff1c361c34b7385e30aca04dc1168e391ae6398cb6f8e209cc7338c6e797088a6f386c3d585650ffe589409b870d2dce016c1168e3919c62144b708e210a6e24bc414843f27161854403812f0bfa148484b45379c36168c3ff9625045a38e431890970a6e154c33d85d50bda5b94b788e4d898a431a09bce1b0ffe016c3a7841f026e19942258e211a8e004441486311c9a1d4486588510b46425c3fa8537091e154c3404e4d8de2386c38791c50ffe348c38681370cca388420f88291cc6209c1168e390d8627bc3978e4c9cc71ffc593472f956a5b9c817820727e20afc180824d03a61a9ca91803b07e65b941cb8339250a322a09bc41f1c361c3c8e287ff1a46016c1168e390d863afc1848137136627bc3978b8b040e398c6188e209cc72ad43ae841f19c61ffc22b962500221594a9783dd2bc91cbe75f841f0ffe38e4b12811706120ed41a3880102d217ea09bc7ff1c723afc184841f19c604dc71084572c4a00442b28e63022e0d1c1da83bb02d2200439785fc9cc71d444f3896713561d641848e9d1716081c101935b1cc60f741da41378612107c410846d02ae3f145c2902f07ba4d6a02dc7ff1c361c3c691822d1c721b0c67182b700b6107c22484551c422e1475f830920fe4e2c02583dd1f8a393202dc7ff00b604dc710405b9c361eb438696e70ffe1d3c8f392d32c4a18c42c88b4f2762178c02d41378ffe08b471c8137087e5bce4148b278c7e589209bc7ff1c361c3c37882b70e1a5b9c8e2846f19c604dc9d885e3164e4e2c6b98f138c6a589275fca6f0ea229aa726c9b31861) (ReplayFast.packedGroup 6 0x97426a87fd01f20d6c36d83411c7109963ff82091c42386c42280272dce16ac2ea85e10d06067cb724209817a4d0c01396e7212e016c6a78e1b0ffe09943788719213e58948e2914f1e060822132c0272dce386c2b893b10b5602f49a1909700b6353c3a787ff04ca471469191750cbe427c1048431217a209c23f878d2011099605e934304ca0e0c27796e48ae3425c05e934320da338c62d915127c64e2a132d097017a4d0c836805b1a9e2f9c67182650de62ad44f392690eb22cd467d8d150862197c43b938b1ed222e42b893c31719197e05e91112685099611c9097017a4d0c836805b1a9e338c9ed909f0cbe10c4132938b2dca014402583e7031651aa32fd097017a4d0c8368be719c64ff4896910b15ee4e2c46585fda17a17f2132c65f04721dfca9180bd004e5b9c13293528eff02f49a1805b1a9e425c84f93db20da2f9c67183e31872537c98c84312716220c02892e28cbf02f49a190970ffe0e4c1cc8e3926a6548c632937c8b17138c02185d52c0e043c043819f03d2301c5c744ef804e5b9c05e93430ffe0d7c1b683771c72548c132c04304ca021a238c58b0f95009e01387ff1c4202f49a1847108625bca238d097017a4d0c3ff80271c4241b4276805b2b42353cb648ce322224e2a013ce1b004e4ec442287ff09da016cad080bd2686425c6a78ce30c8a34cc1c19161106a004c7c7841f0f1a004489686d10da6055c23284d92716084471c40278ffe5894276805b2b4202f49a190971a9e2f9c2f18609100e4f6c77283e7225602f49a184ed00b6568430490971a9e338c0138cbb0b2618dc9c584ef06d31b5c16486d0858710c4a9b418780ca16a42ae8fd0817b02f41618db8817b016c6a79097058655cc3ff80bd27625b9c2f193db17ce061c3a8847106d2388432f8d732dd63894887465f8ffe02f49d883691e2638821b4c0bd05865b9c84b95732762178c3ff81870ea211c43ae8ce31c36211cb1283690c6218dca998ebf1f1a197ca9787af1076107c2298e3906e208445c5436980b602f49d882c32dce178c71288070796386c423874f0cba19640c1859106d254cca09865f2c021ebc38e87ee88e34ec484b805b1a9e13642c986d10af2389432c418780b6353c84b82c32ae61ffc05e93b12dce178c9ed8be7156a1d64b128609100e11c40c380790c66416a238cab5212e0b0cab987ff017a4ec4b7384711c42589430488070796386c423924b29b2471471c82f90efd061e55a9097058655cc3ff80bd27625b9c2f196250c12201c3ac805b1a9e4f6c5f38dcb030e19726e5c7ff017a4ec416196e7212e55cc2388e2119c6589470d88470c6218dca99938b1f1a3afa238cab50eb2279c84b805b1a9e2f9c67196c924d2320c64d8cfb166a344c16384d71ed22d6c7c69426858702f49d8909700b6353c3ff84ed08e238846e586f3156a26ac4f394a318b633ec59a86350c763f14b728e0d1fae0b1c1618b8d27a61cfa7ebcce32716220c30f90169f8b02f49d887ff08e2388484b8dcb0de62ad467d863b18b6016c8ba8ce3091239f4a9192cd2a8e38e46eb902f26b539f61c78e63980a021a6e5c4710ffe388405e93b108de425c02d8d4f17ce338c9ed8c5b1b962ad44f3875919f6320c59a8c9b0c760b1c7b48f8d1b22238a6e5c0bd27621ffc2388e21212e316c2768be719c61d443ae89ef1cc6372c85e8af90c3e04d44034e63817a17649d84dcba9c6316c6e5863b15f2220c30f890527d9372e6b98fb10cc111c670d884708e23e3c32fce1b108e425c0af883888e302f49d887ff2c4a182470d8847212e18c41b485910afe057c0db82f1100e0f2c32f43699c361d3c96981b78c9a4a7a05ece1b0e9e06dc05e85ab2da61ffc0db86311cc6388205ec1b71c365b9c32280bd05f206dc31896e70ffe19147108829083e20943c680bd1c3621443a792790b5219bca0a84a71f8a12a20dbce1b10a21d3c3ff8369290258940db80ed0022343cb3041b7a12e06dcab987ff1b965b94b738e1b06d2214417182f9238a348c01d8471049906de3ff83692c4a372cb728e1b10a211bc84b805b1a9e2f9c671874f0b563f5c59391c51a4639f417185e10bee183c0db8ccf0ffa596c71c820b0612093404a91729cfb520442880ed002206849f79660964f214417c8f4c86d30da402d91750ffe353c7109097213e47146e596e50bc206dc1048b271cc7398cb124b018eb233ec59a8f691935082602d8d4f212e4f6c5f38ce327165bac9258ab4836f1ffc05f8feb2c4902f602d91750ffe348c6a78e21212e427c9ed91c51b965b9470d885108de2f9c671874f09da17a401d871d017a0b8c17b82f118de09340db820b041239f43f7878d104a209c368816b2716012c5708b0111c539f614e85910b52168c73b806900221a9c09481572a5902f66e596e50bd2016c6a787ff1c42425c84f8e1b10a2338c3a787f90fe25bec2d4878d056e0b7c412882716f205ac71c938b017a548c1c496e286d3386c42890970e9e0be473e81a1034e0da47a696e72ae641827a6c5ab1e99418620f8e1b05f21ffc7108dcb212e016c6a78be70e9e13b402393db104e20a459a878d24d227bc93c85a90b465894034801113ca18fc224942b28265b421b4ce7d034e068470d82f90ffe38844288653212e016c6a78be719c641842d485ab0b46)) (q (ReplayFast.packedGroup 6 0xbe438a80ed0fe21ec4008845720094026b2c946e84af40241ec8807207615348e98845189a0c0c1bb8c570ffa2d541928247180e385c0de887b1c521c8c59b86950e5a009c1d983b9083e10840538865135e264c3d4870704ad40261ec88070ffe06aa6dfc68f0d0e40243b2860f153524c6422965a8fab474c18187d512622ad4a368a2d29ae1c3c32590de9263474c42287a3045b3b1422a822c8fab474c42283d9062a1f540e98d4927162114498837d0352284a498c31506f60d9c1be80df14b6284c22989268fab474c42287d508ae1154008946f01da168c3d7848f0fde1a043418dbf0d7d1f568e988450ffe4ec4a40931110761ebc49886bf0d7221140d096410fae1f54b3096430d014ec632291d2a7171e8c3a389ad23d71c5486e51d387b2474a7e4c29d23d63f229bfd55b2d094df603b811ca6b71c3c86e4c4d989a4d5630789de9f931a7c7e453538e0a13fa9a7c2f110a206a4b2e84a900ae47ea9a1c06700c618ba99acaf70a82152c98ccfb90b794bb604990851d0541d625b9074a5c7201c0fa83cb262d4b1e2f08a18a53f1bec519526986f628ca8feca6106de28ca8fbc31b1ee9425e57f8fbb1006425c80d51e1a236021a8e2cf791561466611291fca32352b42db5145a8321ab289ec1330b71445e0da808681071d3c041510f89ce2b62880c63729b5436626e856f0aea17e2853c68d1ec5425e1828fed0b6d4236435887b114a21942578fb8a0c3038c914505ba67a4cd41ab4b018eae2c0281bd2b52bc5405e5508635155940263078a9e9faf1694265851e9f8b53743b689ad0d6e51943a54fb1a9ba1db4a6386b712ba132c04789511d813e1e0c8837f01f13c4e0d08de69d831d1c3a585870a693afe37581cf227938e61e08ff102ee0b6c3734e258782388622d84590021386e03385612a4d26264c48d7c9bff021c37286e709d24d3a235c60508d5377e53c86091509372e6478ae914e136e60718e8321860a0c9ca812723ee16143a64d9f8f421d1a699c4bf0d59338e34d8e310de6391c561421b811e086c9404c0787d23e1c7ea4be788122e3e1558330961b10bc76049d9a29e220c843873a8eff1c445d146cdaaae3ba43f9465f8c8a4402291c0670f0227621b0ca351436148c521865f149228f41b08a4b2d462e3c52392c319c628fa1b0ca3d0cbe292450d85231486280451a8a3906c21dfc366445f906a20dc22f81b68eff1e3450d8a43147226a451b877f1c96291a3bfca39147e181465d8631161a291a366c6fb146a082c5008a391396252c4c78b790db2366c3fd86910d9a0d14069841f085221848418b5b23c228fa32fca1b0a46290c51a8a0114720d8451e8a390cbe18c46038bdb1495197e32f80d501a6033c51c87ff0df6082c4e5894b131e1dfc89683450ff60c2c36b8b7909aa15dc2e985d52232183c7f58f0d01d64bb23bfca391396252c4c7841f2d0610a441e878d0db2366c5b984d515c229142e98a3b0bd6423232fca390df6082c1a58349083e5a0c3fd8c071b3e2de2291ca01146a28e41b08a1b1396252c4c78a3d0cbe29243bf8a4b2d4645e48cc8bdb2132453c5c2912d223218c451f8be7019e0d1c1a5830d040e21f456f88a515ee218408d86130a4617fa5f3c9cb1296263cb228d328eff28f432f8a49208a28e45008a3d0cbe29246038a01222628d41b08a1b1396252c4c78be7107a2c1420f8011223237fc11781b50efe34ce12a8a3a9a2f0d2c10090d4980f18c43228aed147d2f9e3d48a468f9751bca8680108cbf291c51e8a3514720d843e58a4b0cbe2e3c51a878d147e2f9c5208a3914965a8c36189cb131e453c60382c91862382c671ce4b1aa5301e51f90371c9628da5f3c84b21ee246c1009037146d2e3e84c8a388f9734b43d4883f173e2dac3278c2326fe27945228a3721ee2534520477f9e16291a32fc8212d46209a1bcc08d06f115c63078a5289df0b7c963435b8c8a1ec43d787d500221a0c0b88dde868320dc41a845f28dd0bd641a947128dd097690c966328e2004212bcea32dc1095630790a68413030450541879b9e21e2013c027017a4d0c84b805b1a9e2f9c67187ff0412589432f8187238a348c8ba93db04ba095430785e10bee2dc42db85b90ffa0a7c43b8055113e248c4768fb9095e2bc426481bb1ef61d4412b85730f3d095632f825d00b6353c84b818722ea1ffc9ed962517ce0954132c60f22550976671806b00da01bc9c542558ffe08247108e1b0bb24ec4422864500263e3c132801083370b8c3fa4187830e4ec42ec87ff2c4a061c9d886090cbe2f9c671819b04aa097431b8633271601b4039912a84ab02f43ff82091c4258940c393b10c12095422e92d084ab02f49a187ff04123884b1281872762182461c952303365b941cc8255004e5b9c021948d1c361c6468b845f00221684271851c84bb02f43ff9625030e4ec4304880725a20f2c1e181130bf509560c393b103360954b72419b8ffe589430480bd268632ec31b819a84ab009c2f796e683371ffcb1286090cbe02f49a1802717ce338c1c18191197618cc9c5806d0cc634f47d84187804e5b9c2f587ff0412388470d80272dce1c6442285ab1aae51bc3a787ef0f5e004417a82650f1a3d3405e9343212e016c6a786830306066c0cf817102de01a4b7281870706147c28a803904aa) (ReplayFast.packedGroup 6 0x390c7d651b793f646dc4e593b106de0e041c29354a76346dc4e589f313f601ac036804d00de012c027833f18fa1bec04c8095012e0934100820b139e01fc4eb847f083e0d541ae838d019e270c8b080f90bce278a8dbc9f313f601ac036804d00de012c027833f18fa1bec04c809506f603b41b1824d13a6273c100845d06ba31344eb8847236e54ca9d6c5d90c063b929c5c337066202cc1c693d113854df63ff96b11ea658ec3a285511b0544ee30286628bbf03042ef8c10a13731344eb436380d601b4026806f0096013c19f8c7d013202541b195d2989b0f8ca6f46dd989a274a19fc9f3009a013c035806d00de012c84d952d0e024f6436e89f721360cfc0e9804d009e01ac036806f009654b43808eef06de0e041c289cf13ae270ca70964d016644ec4ef8ca513c51b76026804f00d601b4037804b213654b4380833f03a61b7487f952ea6ab273c4eb84431385426e84d89db0e0a0cfc0e98eef06f65ab44e5509b89ce0cfc3848ecfa9521baa19fc04d00de013c036804b00d61b74a97833f1396426c4fb881f13ce27cc73a874f21363b3c4fb509b867e272c4f9837b009a01bc027806d009601ac7aa952d03be1c047774d9f812a025c1c280fa867f426c4fb8d9f067e02cc7f589dea1374bfc6cf80b3067e0134037804f00da012c03586dd2a5e026404a8097213654b43808689049a03ec4e190a906620e5c1c689d7139e36449fe52ff86be0e04198840913ad426e0598095012e03ec4e180c716de1afc35c84b70de21c245a84d9fa136270c1c28d9ea1374bfc84d89d6a66f0f2ca6f509b8702426ca6f52ff872e0cd219fc33f06de0e041c289cf13ae270c89dc5d913c617748d889da867f0134037804f00da012c03586dd2a5e026404a8d9f0bba276c89d89f725fe54b43808689049a44dc1008099012e024c4e787fd06120cfc4e9847f1e32275a97fd1370e1249a606394af17f944ee2ee89db0dba44dc2ec89e32b0e277c3078bbd1db6351c4f94d9f8dba367c4fb833721530f2c20494df13ad367e026806f009e01b4025806b2a5e0cdc1e58c91100a279c3a78e7513e52ef601388028dbb2ef44fb86dd1b3e42a404a809b207644ec93484d50a02139c4ed52699d5e27ca89dd13b248b17744ed513b8baa44dc2738b9b2b0e44ec8f685d2a077278c2ec903aa1531c144f98ebb13b5367e4f98d9f21523aac4f350a9939608e434d870106f63eb26cfc239135a42a40ff82b31b3e27ca854c239135a27cc77dc7651b3d2ef65de89e70dba1db435b8efb295e3f141ff807b0aba2c74315815123c13f16a6e876d0d6e531c7d8929c9df708e436e8bbd1f8a279a5dec9f30dba08e43808bbd109a275c1c086dd01320254126820119a52ef63d087670e8e1d143f887ef183e0b342a782fb16ab25d46fe46dd9df62ef41af8b5504720e041c2836f06f6275c4e189cf1396102487383311b52027463688690dba409277dcefb13c617644fb903b93c63dbe7728f6d8c12277a77dcbbd06be0134027806b00da01bc0258b552a5a1bc404a809b07020e141b7837b13ae270c4e789cb1df617542f889db0a0713142814efb9b5206a44f98851277e4914927801118da4d42767d355100535261538b1c99c703948f64bbd96aa1bc411c8099012a3eb41268eef0402074c5de8ce313e61bc404a809b0f421c343778efb13b5338e19b83350796537c4eb8397226d2ef65aa804d009e01ac036806f009654b40598ef113b61c344f94b558e0e27ca434c6ef23da0d623e6cacf2516562a396c805163e0f741ed90a7261510e66718acc877342a432e4247872e59720eac5d9156106be53a80ed1495047608e86150c2621fa08ec80710060f9c3ad887e81db03b4024824724d23b3c08e4003803621fc48f887701761ff40018f20823b03b4024824707b20c0c9348325023a28cc0ea8e8128da26fc00d8c4d2076201c2a68e29017606ba123c239199a091a194c5a3249d01266668049048f0c0c626811d00360f64403903b0a9a2d52024c11d20760a741ec88070a9a006c626946d06f6091c0248e28835f00643108f6e835706a4b2e813b8b4637dc3fb8df900ae1f3208ec30307b20ca400c8c4d2076201c2a6813b023a1a6c0d5886b1c5222943fe872d07660ee40b180a71ed9012681d83030ffa012439693ac83570c0c1ec88071ea254c430c841f087235243ff831506f6315c06f8273035e107c3ff8e01038e06aa139c31506f6037c1b38a55149e5b0c97f41c785f22144b5e411d86061ff481d80270e460f6419488070276153421c80191a9203b46268315023a26ac55d8e2906f64b341498f5101be376c1dc8ab3014e1a4c348886710d2229446385f7038d04761ec8807027640ec2a68019189a0c0c7dd8fb510d621fc45288c704e6183c08e443987b235241be8a1506ce297462b8a8306060ca43ff880701663ab499b411d999a40ec18180bb0ffa04740b18bbc838f10e421d81c72b9d2ef69d68bbd26fa071a076c3d901da33ca7b6c5f7023933ce2fb8aa096ab3f243fe42578c8a2124abe82568fab21243d9822c84af21246a5948f002103b68e98c4d07b20c0c81d88070e9e153412b87d50e461d6401380ed16aa0c9412395eb00aa24846798f6d200b17dc4d14f6d860602ec7b64cf38eb2153467940ed908a0c541af837b01be))) (q (q (ReplayFast.packedGroup 6 0x275c0f189cb004a03cc4e38099012a025c23f841f22c624ea0f8c6dd03e2278a36ec0f3138e0e3c36e89f712fe2d4c07989c7004a025404b835722c6033cac94b538dba27dc5a9897f83c6272c223845313a601244fd46dd92fa1b744bf8b5381e6271c8b18ede92ff1b740f889e32c5a27cc2d186430baa493c76f46dd809a013c035806d00de012ca9681f113c6009407989c7012a025c4bf8b5313d61b749014b5383c6272c2238d9f13a525fe0f189cb004a27cc07989c7012a025c0e3893b9c22270a36ec0cf01f2038c4e141f18dba07c44e146dd83c6272c0128095012e179c70841e381e6271c1c586dd1ace03cc4e38025012a025c4e18ee51ace078c46ac7dd13b5078e4e18d67004a0254037806d00d6013c04b804b009a13b446a8c7d0de603ec07c80a503c5235607989c7071608946be87111a01078e035806d009a01bc025804f01e6271c06791df18fa0c5419d897f127603745a98899113a08044598f0711aa2e9c26e800b095a078c3564f6d9ec22bba3eec095013613143ee4ee593ce43d4a4e4d679ace3b7e2f089c29acf03cc4e38cfd8716398a012c02513ae0db44e783831dbe270a32dcee50c0a277a012c02513e516761af8e6286c718d44ef4025804a272c1be89c306ce273c0f8c0f31cfa271a012c36313c603cc4e385d9004a277c2ce81f113ed1676423840916b258020f8c6091dc9009607989c706be0d8c01289c306e2273c0f889f713c617647b683631dca278a0f8c2f929c21024426901d095611448fc402593f60d8c4f180f3138e0be41af8025139e196c4fb8bff08125a34426901d03e22674b1693930b3a33f232dc5d91edd00964fd836313c6196c07989c7091217641af833b1ace46b40128f6f13ed009617c884d203a12ac95881a3033a16b4012899d23f5359e4fd836313c6196c19d80f3138e176417c835f1ede27dc204884d0efa128c255943f256206742ac91fb0049196e07989c70912276c2ec806f00da01ac027804b009a2d2c32d952c99fb1fd43c68d1313bd0d8e1af80f3138e0d8c4e7836706e20db44e589c313ae06a44f982f910a25b0c123841f235a16a45d989fb18fe2e243404c7f8ac233f44134bb38b522144b2c845728de0044340856127350d8e1b1835f1dbe270c1be83831396275c4f98d6701e6271c428965b18fe27ec4fb8bcd176502263d58088979b214417c8827083e2f34b7184a303420f2c9d28805017a3bbe38a8bae9767214407989c72cb627ec63f89f705f2359c413841f2dc6128c2d483cb17661fd26b3c0f3138e1e344f982f92c1e276c0238d670de21be461789ea9acf03cc4e389f30f1a583c4ed8eef13f60254037806d00d6013c025809b009a2d4428084b709aa5c2c63e878f13de359c262952c98ff214417c8bff081207c463f8b1d034e2674b134eef9092114c05a96e09dbf0d7c36e4d9f8d0e317a36ec0f31cc6271a32dc6ff28510d8e1af80f3138e0d8c4eb838306da270c73189ce86c7491407989c706c6273c1b38371139612244e1436381e6271c2f089c30086331a19fcf4b1cb10ca631893ce81e703cc1c289c30702275c1b789cf06f6272c1af865b067e08e40498c3d23e24bb420f81cb25fe27dc4148631207627cc2f6832881e7196c035806d009a01bc025804f067e31f404c809713e60d8c4fb8d9f0f1a1e3c4f780f313ae537c23f83d3083e571c4e940f38cb601ac036804d00de012c027833f18fa367c3c789ef0f1a026404a86fb13e60d8c4fb824d0416273c0798389139603b44e984472b8d03ce36e89c300d601b4026806f0096013c19f8c7d0132025437d89f306c627dc126820b139e080477781d3012e45ec4e980ed13960d541ac80cf01e602cc83146dd80d601b4026806f0096013c19f8c7d0132025437d89f306c627dc126820b139e080404b8edf08fe275c1c8809321661b744e54edf80d601b4026806f0096013c19f8c7d0132025437d89f306c627dc126820b139e080420f8ede9b3f196c035806d009a01bc025804f067e31f437d89f306c627dc413841f01320254126820b139e080476f89c30bc2367a76fc0932446426c4e54d9f80d601b4026806f0096013c19f8c7d0132025437d824d0416273c100809701f2033c1ae436386c6272c6cf894913c5367e1b189cb215201ac036804d00de012c027833f18fa026404a86fb049a082c4e78eef03a6025c9c54bff881249b21b1c06b00da0134037804b009e0cfc63e86fb0472025c04d83151dde3eb41b181d30eee273c5ff884d1096275c4f194df0796207430185d90cc52ffe32d8bff13c6277c31a930c97ff46dc5ff89c30182367a5ffc7770cb62084035806d009a01bc025804f067e31f437d85ed01c62ffc76f8b50a36f17844e185d50cb6208419f80e3248a2ffe3bb85ab0e262ffc74494dd2985196e9aa865b13ae0e044fd89f3236e27dc035806d009a01bc025804f067e31f437d82391f5a1ddc99b8ca0a6ab27ec4f991b713ee20fc4a4919b275a278a32dc9fb13e646dc4fb883f0cb60d7c1bd83851396270c5bd84091026205a32dd1b713ee27ec4ef935513c618142ec806b00da0134037804b009e0cfc63e86fb0132025404b809b049a196c105863119ee273a9aad1b713ee27cc4fd883f00d601b4026806f0096013c19f8c7d0df608e44a4900d12fa) (ReplayFast.packedGroup 6 0x264a42ac9ab133600b401789e3132621544eb89a30c1e201c1e993db0db2265c347878d21622c144d9864d22c9215601089c7131e26ac4f189930ffe266c0168029126600bc4df885513ce44445c689b30eca2f644d1898b0c1e17dc87c824b13aa0f2c71481d3066e152c66449e7938e263c37d898b03ea0e2c7318aee93c7266c016802b13b6275c4df89df885a44ba4edc02d0056456c9ed49d79346183c4e3898f0de21bec4db898b108a07d44d385d9139741d42db49c7938e26fc4d189cb1336424c4dd89d3907e26da4e5c9c7137e211c4db49c79396266c016802f136e214442689a7137601244cb8b8d138e26ca4e5c9cb134e26dc42589cf93760f8c80249cb86ee24d423788210ca600bc0168d691356215c18a802b171a48544d9898712fe262c00286fb132e1b643c68087050635fa4e3c0872a1218d44d149c3930e30f44c948e9926a263a46acb8d13651f766b489aa8dbb2e9c4d5465b8e12139c37594a90d79078e25788e9118613243a8852e81e7008431e863f21f217dc14f860f110e2b7c47588c303c6014c1f38ccd027204bc07985bd0bfe1774257852f188213220f1c02111424cd2079c021053e16dc2dc854b02722bdc83280f30c7e18f456f40f38bf602661d58828812f17b4810409588aa211ca78406f94e617dc533406d88c2594a035c6f10d6e2b42027c283010d0136045808d1c4a05da025c71921b900d6a79857d0fed00963108e4e802f008400b8f770081008601080f3138e0134027806b00da01bc02580952a5a00943798034804b008407989c704020134027806b00da01bc02580992a5e00946418035806a27aa012c9f30132078c4fd865b13ae1b7420f80250f52025a012c021004a537c1e587dc8cb727ec026804f00d601b4037804b012a54b40108201108e19942268c7d19b210d20f1c04d009e01ac036806f00960254a96952f0d12078c4e78add13a502664f98025009a013c035806d00de012c04a952d004208040f189cf013231f421a878d0cb6275c46a89d300b22e2c4fd841f108e20da46ac65b13ae0134027806b00da01bc02580952a5a00940108201013231f421a878d03c651744f989cf01e6271c46a841f29620d1460d830107ee272c1e38143291124ee1fc8dfc91ab0134027806b00da01bc02580952a5a0084100809918fa10d43c681e30cb6275ca2e88d507ee25b246ac02101321f760f1945d0781196e0128021040202640f1945d139e357ca6f86dd1b5e274a04cc9f301e6271c3878eaf1e66008204bc02101e6271c111820103c6273c0128099012e196c20f847f1716275c22689d28cb70084915883c812b02544f943bd9886201204ac93b01e6271c38a80210402078c4e78025012a025c1de89d705f221445d7865b00b2274c5a59187139650344e180c10bc203ea32dc93b01e6271c38a83bd13ae214417c8baf13f6277c1b1897d13b627dc2ee8feb0bee02cc1e592bd281a272c06089c2877b008410081e3139e00946af83bd13dd13f604381cb0d71026e0f580868043026c4e188d50cb6278c01089db03c6273c07989c70bba1f744f392310f1a27cc8528b3b104e27ea04dc8d50042276c01280f3138e025404b809b0bd21f744f3920901f6135406084fd2466272a5a6c5a30021235601089db0bba235259dc41f01e6271cb6189d7085a10844f7c9fb0f96274a46ac06b00da0134037804b009e31f432d89e303c6273c4f98b3b11aa27ec3e589d313de107c2108b4d13ad27be32d89e313e623544fd802527fa275c5a68f9502bd23564f9865b13c603cc4e3806f00da01ac027804b009a0ef44eb8851169a107c59a89ef104e1e3486e876511aa54b25a6c021004a025432d89e301e6271c04b96c305f2270c02380fb04ce0e5406089ca967701ac036804d00de012c0278c7d0042276c37c8b5101e6271c26289e70e2a27ca32dc02113b6178c32d48d591aa008601089eb01e62cec4e349e9908223d4afe43638e3216ac6ab946f2c1e2c9c17c87af00220684b3080570d01008601083631277278c4ef80970136176489d43bd83c6273c01283bc86c7275c0f189cf004a0d8c4fd83bd885a4ff21b1c9d713e60d8c4fb802512760ef23e5c84513d235643d787ca86c7078c4e780250132025c23f8e3f083e10b44e989fb108a35648c9402193e60d8c4e9802501e6271c04a8097013630344e18b4d13ee0fe4426802113c6178407d86630182180c5bd89ca969b2d344e580f3138e30344e185e11386009404a80971c21303617c8c4c969b03cc4e382f90e320d8c4e9806f00da01ac027804b009a2d2c1ca952d04c21bcc0e98b1f0e9e2c9c81d436381e6271c04b809b181a27dc4f98719169a214442389e313f617641b18660969b03cc4e382f903c6273c037806d00d6013c025804d01da272c1ca8b4d04c254b40e986f3163e1d3c05e90dd0f1a1e8c57489fa981b3dbc6068975081a3b927b7c84d13e53b9607989c713e61c6417c899d2a35303607989c71dca27ec4f988430e320be45ac8c0d02be129a772c1e3139e10dc184802515d22e2c36587fc9dbf2c9c0108d678efa25d2626c39b19e10fd61fa881696a70fcca4346dd804a4ff20f8cb112305078e4f981f113ae078c4e5802529be0f344e98c4d13ee392c36e497f8726398a49dc41f27f91b764f185d903e2)) (q (ReplayFast.packedGroup 6 0x1c40158933134e30f489b898701ee03e405f80b3213a26ec42a899b1f0e11cc23b8829100a201c2fb854d0a6d269e03989af08b2116c00884e9136e351cb864855871231b48bd46dd805200b4125824d05c613fc4df8073135e00ac1a6818d0696265c4c7841f085a266c1f986dd0bb244dc4d3839720051b760e9899713360fcc014802b066e3c6405980f7130d13fe0168029005621544c589b3131e13fc36e899306de274c4cf85dd0e0a092c0e985b70b720d2425b84c501660c244d589970d7e42744e149d380e626bc5bb89b68dbb01cc4d786dd133e274c38689b693a701ccb7f89ae8dbb21544c589b3131e1b7427f8073135e00b401485dd0e0a274c12589a703a626dc2db8d55096e130c4d546dd8dba0e04229899a93a726cc4c784ff10aa262c01680290bba1c1412581d30b6e16e425b84c5016626ac35f840f13870cdc3a78d45137526ce42a898b00e626bc1bd88331269215603989af0db6267c2ee8029005e021c91b95d9135656dc78847dd86fa3f1a36dc711221d13fe4d18073135e180c302860f134e26ec322884121062054af08b9f280a00442ad81710d010bae37f8f1080e713fc3ee89bf136e01cc4c386db05d626cc34789c3138e274c4c5839b132613fc016802b126a0d244c7830910aa265a4e9c6fb27b5271e5fc95df036d270e4e1898b06de0dec4c98443131d270e27f82eb13661a3c4e1899306ce263c24489eb2ae64f6a4e1c0e313862fe236dc073130e26dc3ee89bf09fe266c36d835f06da0ddc1c08993131e262c0719225187a487422e9521036e265c58789bb11ab53445b846db80e6261c3ee89bf09fe00b40178d6913561b6c4c988d513161bec9ed868f1aa226ca46ac39301951b6e361802d00560cec4ed86f10df21bec0c6899f1316263c02195c280e726dc3ee89bf09fe271c039899b11aa1b6c4d348d5805200ac2f38e9e8db71f744df89b722c201cc4cd87dd137e26dc4d1841f0db6264c232845d08c6265c0db8011161e417c4dd46db89fe1f744df89b7138e00b4015834a80e713fc3ee89bf136e271c016802b00e61b6c20f84530696264a36dc4ff05d626cc347802d005e1b6c5a7407389fe1f744df89b705d626cc347846f138e00b401580731316274c4c988d513ae06dc6ac9067132d275e3ee89bf09fe00b4017883b0db71e3436d49238c9a4e6246ac02d0056107c1a542eb8f462352039c7dd00ea01cc0168029005e1bec125824d0dae1b6414a82eb0d1e1e7c49188c893a71f744df8453134e179c27f89b7138e00a4015838f05f212a40c180f8938f03a41b8837d07060e144c9898f1336262cb2d91da938727e40db48d59a96057c41b485587e654cc90781b68fbb26dc3ee899310aa261c1b888d513161bec4ed48d593ae26ac016802f11aa1d945ec89c690ab1f744c9802d005e21544d389c306ce0db41b7898f1336262c24489eb135655cc5d349c39386262c2ec89d2938700bc0168d6913561f744c9802b0696063421689c3131d21563ee89930d8600b4015885513de1be437d86f3133e262c4d5804313ee0d2c20f842d2d86266a4fbc99306be0d9ca7f898e93df13fc0168029005e2e345d386d9136626ac3c687650fea1fbc171871513160dbc12648558b2216ac4cf86f9005200bc2ee85008fbb215407187dd13de021c4f9898b1c1e274c1af838106ae266c20f8cc7134e2d8c4d149ef8fba2154071808713e6262c37d89d313de0d7c1ac8127010e00b464185850b1a26cc58c91aa93e70e4c60249ef8fba21544e9835f07023a0cb16899a8fbb1f742ec89a68fbb21544f780e309fe5a543ee8011033e191c5ee89b68fbb21543ee80e3005a00bc0438b8d261e26dca7789b293df17744cf47dd805a00bc3ee49e38c8e53a242ac98710aa262c1c285e113a71bec27f802d005200bc1268b8d174e1b6417189b7136626ac3c687650fe21fd4389899f0b22140242ac98710aa271e4c785e106fa00a40158fc690ab178442a49c393d6266a42ac02d005e26dc42a8383133627ac3ee4855805a00a4015802f1ad203dcb3c89aa8dbb0e141b789c289ff278c016802f0dba21544db89e3138e263c016802913d6262c4f984ff03a65a7c1af824a89ff13fc4cf8855138e263c4e989ee93e7008434d8855136e21344dd8847137e21444d389e3005a24cc389899f1346178c31a8609190635cc40188071d220a7c71449ef938e263c42a89e309fe267c35e84cb24de0cc44c9835f13b513fe42a8851134e211c4df89e3005a00a401785e309fe2e3425b89b9136527ae1ca8b4913cf1c540fa840712e1278e42a89c7131e1bc437c86fb0de626dc4cf898b135607d41ca8b4913a746b44c8c7790d7521564e3898f005a00bc42a89bb1ad226ac4e986fb136e26444c549d39336274c4c9836d13b5274e42a89bb13a627ac4f3898b0df6271c4c788551376275c4d589e3005a00a401789bf13de265c1ff824b03a62e34b1d89b293df27ac42c89bf13ce262c37d89d71356271c4c78855137600bc1d38c9b13663f1404387d303de4df24f5c85513d626ea4f3c8551376279c4d389eb909626da4f3c9c7131e275c4d58cfd130e527405989e3005200ac2f380f693c7266c1af83830702261c731898a93af00b40178d6890ab00b40178d69133621541af838307020db44c3898b1cc6) (ReplayFast.packedGroup 6 0x115c070903f024a060207fc5ef055600bc38d8abf01fe057c46384a081ff17bc271812701fe146a017c8471f1e00ba155c4e70dde47242e94105839607340da8065020a048c1e3857f09ce481c42982aa8aff17bc074857f093e13542e980ff0a361c6c3f58769256d04162f780e901c240fc2e984d509ce127a04ac087039607340da80e9020a02543a6817f207e129425088530fca1f6c78587470afd1d360da8123078e1d3204ad4d10c9a06dc3278095055620b48ca92b2820b172c04381b50bde03a40ce81050246146c1e3874d0c9a06dc04a84550e362d1c8c5474d8ca216142c693510e9a15fa4c3c397010e0cc40f69392918f413441e47eb894a1fac25046b3a36a01a22bfd175218a0a44a81449f804200a48ba8c8f05c20c245748cf9086e0a4483f8579000e395a170ca6d14d626d450f4291804200a41848ae919f210dc736902f20fe15e472b807d0156231c3fe8d7b07760a4478d40fd8bde174c07e8332855f10244c38997081217bc244839716ce0cc408280fd055e023c2718127131a39042bf858d0a2e1acc4cf42af932e0e5c5b380fd08120cc40ce81a309120abc2f780990ca200442e995e309aa139c249849f2d16021c0f781cd22ea436c170878d1b95265e4cb89ba935f023c9589548932f12241cb8be7101a265c3a782af08122d9c19880c705662dbc9c9913f0abe156c4d789bf09ce26dc37749bf83a645d46a789bf09aa1aac64790cb25dd26ee24482af08120e5c40e8b670662031c31580670ab215742a989af13762ab4244806b267e26fc26a808703de323c4e1d2ef0c6a2a824dfc5ef0a2a5ab438d49bb881212241cb865b09ce44fc04e86ef0e9626de82689b3aa9612824d7c5ef011e138c4c685150a2e03fc093858d2d5a267e377871a855f10241cb82ae910b211c1cb8b65089a267c44289ab833a048a4d3c2cd18e1267e1f9968693371ff4403957e932f102487394589327241c1dc4987909a439caf14675805224bc6b98f368ae30ecc1dd812f1e79026652986750042264c4c38a5f0ae2201c4a7831508de18c44cb85f90bf6298404c96128ceb264c2f8898714be0e5c2b88807079606a4244899b268619d49278a5c8ceb16ac33a947e9337264c2f881a91cb229722b8c9870ae2297a4c9c9872c52261c52f8807079629541cb898714be17644cd4987872e294c5b380b32386295419fc5f1067d0abe42195e3102e068cb2b82ae80e70e5c039836f1326297c5b380b3130e29542ec8ca514a5264e039836f130e29544c985d9072e266e5298feb01660cca4c9c07306de102452f8987079658a4403498780e60dbc4c3885114b9261e039836f0be20cfc52f898714c20e5c0d489930c62297472c8ced16fa12924c9c5f1035212241cb8683279a16948d68b8e930f01cc1b785f1067e297c0d48489072e21244c989972042261c33f499790920e5c0d4946f08aa12941e591ad0b4a33ac8c44993909206a480493cc931f1d3c6c442af89560abca3f45378be206a429b8e58926b4d0ca3f4073891201cc2ea85d9144e06a449a8e59145d262e0d483970cfe278cb2486430b4a00448d69500930f4d0c2d291ad28fd24d624480730baa17645138397145e14de2d5924f269e13fe321864700210cfe0d48489072e213c19f8be680e712241cb8073010e24d45188b670662439c05981ed00d2122429b84ff0ab61584513884f2c9124de75d8026926b122407480210052251c1328a248a6f289427f8feb0b72289c51886032c4d13fe6528a2488e70e5c175d6ad066101ce2448409229901260d496ec805f5204008402d804e3622015c41f18025c32014c073135e00a4015804913160bac4c385e10a6e266c1c180f708e602cc4c7802d132652744d5802f0db6267a016c4ff137e14dc4cd802d0056277a29bc9350a6e26aa49ac2eb130e1784024898b09fe26fc03989af005a00a4015802f133e484c4c98371069a24d407b8997131e02cc5a945378092262c03989af24e614da474c2f90e1e5652175c049131613fc4df8073135e00b401582eb1806266c4ef899285d701cc4d7804913161b6c4cf802f13560e6c49b8536805f1774014802f05d514de01584ff137e00b44c9834d132e01244c58537169623a24d1c70f044a3fe461a92111a8d14de024898b09fe26fc016802b069a0d9c4cb8b4b131d012627f89bf0a6e266c024870113561c144cf86f100e626bc2738edb010e1e346538827085a264a29bc0490de21c144cf8701135626dc29b82391346261c03989af2a321784014802b01ee11cc2738edb0166263c37587ad235a4a6c19983891319268e03989af00921bc4382899f0e0226ac4db8071131e14dc42a893492671b7c37548559b521b766a389ec8a6f0e141bd8381130e263c4cd8071aa32544c9c9404980e626bc024836f070a0dec4c98987265e263a024c23900e626bc01680290496074c36e899300e2263c7d98473130e01244cd89b71eaa273a024d0b5132e13fc4df8073135e012464b8f55137511ce014802b0bc23f1a038c6dd132600a4016824b03a601c44cd838917fe26ec4d1807598f217da038c4ff137e01c44cb8029005a092c0e98073135e00bc21389b7104e1e34785899f0bba4d4c26289ab0e0e2c6a038c0210dba264c014802d0496074c126829509fe26fc03989af00ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d44164e6987ce146a730c2010f1a43da72bc9ad1d2d266e4cd87ea9cab20b466c4e4982a25a226b7d0692bf235ba71fc7db117a084a716cb8f093d38a64ba95f286ff06441bf8f8723ba03ea476c05511d9387e0bf8e9a9c23116475e441582de10540a5841d02464d341a9936c9b5f36bc2974dcb811e1ebcac0494183d2250219ac1cb066936f6204903c9b5f230c3f54da9aa4e5354b0c85ac9b47581493748fb88c623ea6cbd4c70d7d35fe5fd8d471d4600426bdc47f052e14fa6abca3d21b6299a6a2c78d2b824b3a5e3c08f071e58b45e3499183ea0e2c4c890b699fb076c1f4892c92df25ec4b5878f12dd33ce522836714b500ce1c68033218533b64238453107533663ac8757093d33260f78f18997b063c0c494d3093d32968169111093d2d665ac8bca992f21743ed4c8d90c2229263ccb0309352bde2fd85f919f22bda63ac82d093d1cb62628b210d520a74579411d8f16127a010c0210e5900a6010811c800700a4010800298e300847e44c67804238a2626c0290042425a621c0211ca930d6014802121190996014802104c92c060108b00986300a40109088927b00a4010893c93b300a401089d8830f00a40108186980b0084014969898070084014917e97f300848d14be7804200a48d94b8f804200a4b0d48e3805200844714af9804200a457c4b7b805200848954b6780520084a344271805200841384b5b804256aa5a9c0290042518a5a8c02100523c821b9c02900420dca570c02900422b8259dc0210052467212ac02900420952578c02900422bc20b0c02100520582596c02900423fb2488c02112212bde010961291c300a401088e0825700a4010812a95e700849854ae38052008477f4adf804200a4a8249fb804257aa006c029001927e60108ea693ef0084a8749ef804200a4a8349ed805250f24f1c0210052519a4efc02120c9176e01085da93b700a49b349d780520084a004699804200a434c49d38052008486849cf804200a49f249bf804200a46184433804200a421949bb804200a47ac49b780523fea4dac0290042421a4d9c02900423b1a4d7c02122e5267e01480211cfd14fe010853e933700840148c74932f00840148d96826300a40108130931700a465e498780523c02078c029004203c2077c021005203ba2b5c0290ad525b60108b5a926b00847b448c780423ac2443c0211e39220e0148f068e630084014873090ff00840148e4890fb00a40108ee290f700a40108f4e90f300840148e6890ef00a40108f2a90db00a4646486b80520084786486780523982432c0290042395a430c02910cd217e014886090bb00a4432482d8052217a3f5c02900422b7a3edc0290042221a3c5c0210052220a3a6c029004221b2359c029004221f203ec029004201f2333c02110d51696010887e80ab008402a457f804221ea28dc02115ed127e0108876893700a442e4473804200a443c440580422b8a1d5c3f3207d0cfe8b5880285fb55a47508a2885c31774546405b80b6200a157c3ff1fc2578a155d2f9158503f638c851481e70e548af40998812210c81b4095904a0254b088ae914d102564128d132c222ba4533406f80de0254ac380730c8a2124b2291c9106901ce03785ef012a561c1cb8537067e026403980f3079646b41f985a501fa591424d80cf0c062b344038e6d14e503f627380fc81e701bc04a84e72b0e0e5c29b80f301fb190c0088acd0c62021c5fa8e2c81e7139cac383970a6e06a4244964508e6021c19890e703da048c04e913f078e1bbc4d7904d23da26ca04ac39700de14dc19f81a90bde122404a83f3055e21240798603268611cc38d8acd0f164acc9c782fd0942107c225882700221e34b5784170e8903ce037833f072e14dc04a83f3055e21240d485ef091203cc2d28c670cfa18c43218011089203f42508aa5159e368c4d3965481e701bc19f83970a6e02541f982af10920e9c0d484892a222b341558acb005225cc5178aa1157e2adc9f080f285570fcc1cb8829083e1accac183c081fb18c4323864325de20a4008828115e5025603785ef013201cc24480e9012a46b407e82ab08e60abc4248acd14e2127c6de8e6c855f0cfc0d485ef09120e5c49a898a855717bc333866d131503f604c806f067e06a45968acb012a46b42448397055603f4318969726861aca155ccf315950256037833f035217bc04c84890b4a2cb456580950cfa18c407e880725f6368a07ed2fb14662a9453a8ac31b4617ec18483ab25850256039809900de0cfc0d485a5165a2b2c2f7848901d2180c2ae8807079611cc38d950b093d01be04c8073091213b41578095079646b41f98407080a14ec037869b0996196c07e40ff8df62afa07ec02929a2201c5518977155e29cc56091c30bb20c2490b87fd0b6e03fc34980a5001901be1e580e9055601bc18480fd09ce0c241e594d1100e2abc55c85d91336429c80d82911e6a27f43d989f512d90aae2f785a70556139c3868ebb0a2a12dc5bb8f0b0f1a351c07085d30c6220947188e1e85575344403806f15820416a4f8ab881ff201c1a48a3104162b0207ed4d1157e201c6d88ab8812b261c03282af013201cc244839701d2021c198833303de073404a80ff033a03f409184d509ce138c1e38011093e115441e82e10f7656b207fc1cb039a019c032810501fe) (q (ReplayFast.packedGroup 6 0xc442d950a9a31651ba852d24d06fd426e3438ba706d238fa84bcd8914bd219e6b986591006201c4338547135d4236383937e9d1322847994d599f1e356400881b72a1917963d487071d110abe1ff95e3055e4afc0a381cd0bc9204e8cd803107fe3284af18813055e4afc1cc809c9eb34ee4af34001801200047ac4fa58a96319a778c21108520d1263dc60f12be188428d4c71885657bc23d4c11a17e021a0aec47902ba12025ebc6230c42257c3fe8c71100921d631186210b760c9c19286a1037a0fa443a857e92231784060837d0b72188c31090d30b760f8c18c87fd0d4206f45eb84c8916b03041be85dd0b7216ec25c862321a622c44af8ef112221fec0de8c7b064a0fa428d857f115222d45ebc1e518223e9487549118c460df44af87fd03760c64183882d1222201257ac5a30b522144a0a91ad179605c40d389e52c1919de17c8a0b06fa08242d58a890b4616a44288975211238a43018677094e58b4529830115122bd46658a9b03a62f5a844c74f0ece1ddc54f86d515351b3677d87a10d99421e3ed830d11360362842c20b225d3b2e1c28ecaa0eb06a41c683f3088e129442891bca0cb282c5338371086e0c248198c30a0c70db42168fab17b52f9e0ef861b17f216d45f3504d8f7606da22bc45508ae00442428057273540f603e88d0a077317c5364f5b818e25c20f9d18316ae07cca6e4dfb8a4a18342fc4d8d873637ea5aec3890b52168cb1696e2924f4b3c4938d8d16ba3d6a6c6cb5d259e1e34410840912ea0fe483985590c4a4edc9438f0505f24552493d2cf109a1e34410903d0f1e40ec40d8975209a0be402587f50b2216a454f8f0526e6249c31a8d8ca07740f43c792cf109a26740d1840d124e4014b26935720e60dec81d503da59e50cc4268821207a4d5c826897500d2206c3a787772946353c80790e714854136967884d10421df440d840907f241cc9db91551e0a06a42f68b32a07b4b3c42682f9073650fcb278974924f4b3c4108f05109a40f49ab8927083e2d8c54f503da59e20844268239207a1df440d840907f241cc06d93b6a07b50cc426897500d2206c3a787772946353c80790e7148940ee967878d104206a42f69037294a40ec5998e290e9e1ddca518d4f188940ee0d492cf109a1e3c3128b1d1e9625d417b83970722129c8398a5b083e496a81bc5ab1cb240869558b1ca01316dc2dc8eeb0982108c34b86931579401617c940c8407016410182908fcb12843f284a496bb4b3c4108777133a528c3138f05200a1e3c8048b5d1421402641092cf133a189c7828777294640143c78a9d0c6a054402b860320124edc67c8a5929c230fc8394b5d90424b3c4ce86271e0a1ddca5190050f1e2a7431a814d00ae2d749db900996fa37b25aec821109a33e452c968d07222d740025005932e2a7a801c6f3221633bc58f4ffb90a21c5417c936321b93fb65158cfb145923fe30e88fe9f930a3424f4fc7a29e2fdc3c54fc3948a03045094fb390ba23f21a3c0a5068d3eb600886432c713e5600885a30c864e327c3c4c50e063872119c233046a5a0416e8bac9eef007400c85bc9edf14bc7dc4f6991221f6a7acc8ed09913d3e8f281b69b431ecc6d08f3dacf6021a79bca3b018228224c2c4b713093cce053812d02350f164d683c496932d2468c84cb23593cae3028cb29e4359c451145b38ffa1cdc39c830f0a5614941368c7486e73ce42d983729e3b453c49787ea9e370874a234f19955e53446aa4f0d9e1a0652788cb911e213c4e4db86ac9e231e2c9fc4f0d8d6622b2783c2d52ba93c060e582309dff3f0c2524ee58ef25332771c8c10fd53b1e0a28f22884702ec0618c7486ff1e2c66c42438076108c121837e9d6320e441a87af02bd00d617c870f006a1b926fac457264936fe541836d14b922be1c791988e4b03b453442458b4a2342121c89b0fb5090627285a10a3905b60b68175021d01e64578aa5070201e421890bd0e4a20a4413847f08f620040b4878d04860d2c1a382010482082c11d87fb153a1aac87b8a9a84870e0455284312232257c88880790e4a188433388930a3623c485e847b07a6299c2d283cb08fe0b8c413878d105205a431889bb147a2004237823914a637d450593a701ea091401d82430b6a3ac454486af0ffa16ac7858a9b153a1c4c6df87f29beb17b40718c3d071a024c2e9920b066242140f78e908e4b0e04218911912be44444dd882902d242f423d83d3122a199c449847f104e200c6fa895f0cce224c02a89210a3623c42d2878d0b723ac481387250ff93ac63fd80a91102031400581c103764e9c69382451512137436b8ea79e162a726fac38108fe0d2c1a3823f061a16e407c80c4922b1884401890f8a9616da457c3812222194c552895f1bea190434c8915121e0b94836842f115e23cc54e9119104e11fc02a878d032a188478588031512151c3828cb49beb0e04552895f17a620a4412892f14ce107c3c68c05147a37d429d8901215e3a7eb298a9e9beb107c552895f13a60f9440287592b8e2a7a602d111187230145734adb81c617c438c8df52b1e2b6c0cf84e30021322e53c81a9072e3a7c0378a891c1e13142ee85ed1916044274fca791d3e3a867078cc69d3f14dc53c4e9b828a428a74bd2790b4616a478980109d230ccc198809d078e01340a181229cff) (ReplayFast.packedGroup 6 0x10fc4148169104e1e340ab802120fe39b41a587fb14ce080469d8cb900221124140939c9a77209c3c68a9f166a2a7478590f71512345e54d8027188932e65948aa1087e20a431885a3271a282c0478169004239b453383f30696209c3c6885119722a741058a2505f2503c74b81a715f532e606a8d16991753049004c5d953a08b64248cb9291e08b43de801096532a8c4a48aa09363213c0818b291b7a0acc4d84c5596422a22627c3890d3e2bbc0438bb503d228925f0c9eb14492f365339065061240ba5dac08707122bbc4e4848d03a6073454d835906aa481438096350b9e58b454f88692712315454e459d86a62ed4587859d1c1e1ffc66394d0976b167470790c1198e2a622cec59d189e0d4c2ce8b0f8b72244605990e48b3b1ffc8d894d086a717642ce8a9882df0e24b1684a1035a05bc9de42eb976646b2010c2eb10ea0d7c1a98a5306da0dc41b78a7914162894037912b03522a2455096c305f2503c4f391ad153616a45d986ff00422a921a9c2eb10ea24442ce835315362c3c1c28a2513d62a82587c91105d60d7c5058b0f1cc63a82587c87505d646c4488459d8bba1784544869f14150d4e48882eb10ea16741c28a251542214417c8b5d2cb62a9401086f10de61fdc0448a9c8043289417c82eb10a20d4c5338875062a0d7c4af89852c1e1fdc3fa8a890e1e1d3c4588021153926163c68bcc8b3b2444175887514161674550846f191516762ce8a0a922329e4467c3832276282a23ace6314150d4e43a82eb06a60d7c23a8a0b07060dc453c8a5307e6111c550885117c111d643a82eb06a611d4529836d14f206a41f9940f154111d643a82eb0b3a0d4e512838507020dbc5058a7920ea294a175c35f06a628941c2838106de282c53c8a5321660bac54d887506a628941c2836f14a60d7c3ff94d1153217642db84c51512200c34e84bf0eb6009c3ae8aa11416257c5338f8d093e27b40da8ebb25d90bae54c90c110ea0d7c1754353953221d43ff94d10bb20d4c54d81f508ea294c1b68a79100e200c1e5874f1f6e261435f447590ea0d4c54d81f50ffe5344627931686a721d41af84750de21bfc3798a89153a233c5298d7d06a6477a467c36d06e229e42448a0a88eb2a642ec87ff29a2257c4678fe910061d6c40383e708ea23ae2db8055098a242c1dc48cf8ffe534453c880315421d6c3ae8a990bb2454c54f87ff29a221d44af88070b6e1a742628a890912282c1b88a531bb6476c54e8aa529c6427c93b8f1115f204d433148b58d0e427c57c45638c06158a43ac87514790c7e355831f100921d61be8a0b06ce294c1bb8a7906be42cc435c0ed14cd200617c965c8f331f2c55241f9862a30e40fc8a7905f221449b28de71bee0042398c4fb06160d12352c3990e2e56c234fd1b100dd19c609c89de8ae70b6416e90a307823b1c1ae45319d8e0f0211dc841124a0d04a4988390f7e51ba075c3cd074e0ddc23780eb154a599468a873117a503ae55083a701d618c42b98645153103ae55083cd06060ddc338869f14a610846388c57064a357c5978ed508f20aec11d80a501d614c234fc4d101da2a8a338c0ed154631742688a528ae7299c1e68377060603b462b832515462f4c7688aa50a22294c2108d5f165e3b5423c8ef504760aec052853181b20ba4467889c8a2320fcaef81b709a3433458788fa83cf1c043798a251bb62a72050ca791416074c0f388b515ce2a2464e874f0e2602820f3c69b14f22454888895f09a20a6c2d288b7222e079a268c69b03a6257c402874f053a39d42d28c67153a22dc34781e703761ff2190c95f053a199c449851b120e127c47c86a70d4a1a6c3ff96250d3e1d445508a3d03a62bcc11c85b70b761ff430186191c0202cc05490d1105a03a47ff8045151217ac2d58ebb153a0c8426a84db0a3a592c26880650a62214472c92e70a2215cc9d286708ae7126424e83388a6329e47e8884500f10c8625a8ba90ae614c218cc0ed14ce33341f1832114f216e43108c7b11520c6485a8a0a8633257c666857f11d6169445b8321063216ec7758910847b294c0768a67047a200485a82090b711b16349885c847b294c4038e01065602cc7568208831b2a741808f811bb22a94180902f2d9a29e4666895f031a083c11e87eb18f62bfc435423d94f20634362895f154a45945128301205e5b34666909f18b62e1443a8a99083e08f48ad8a0a8d8b0c0436287fc831b257c5529165144a0c0481796cd199a063469d8bb50f32083462d8575086a1be454c8b8d15362a845448851153e0be43b28f4c9a771e2c3f586b3093e31ec44e880315fe152c69d80d8a2cb0c0481796cd199a03b437d8cfd0416350410687eb118231ec13a8aff270e21aa7c0caa5060240bcb668a79153a17742f09165144a1bec105820d0f1621bc464803f1f01459655296cd060240bc2ec8c31083e17845058a9922b75b0c550514d8de62a6a89dc35f07020db45128e6314a544ae2ee85e1151201bc50550f5889a3b12873c97d1545434e3338c6711be200c1f750d18b764c2406248758686070c4148b8510fa1a6211ec30101820d942dc80f7047a21d2865ca351406293c9498a4c9a03351c8c2435386a63402752c1eb0e163a92862d2771db2238a33ad2770ce942de17c84a3179643740b88d46888b01f422245b38ffa))) (q (q (ReplayFast.packedGroup 6 0x257c1e28a9d0f521c1c86f8aa502ae0684412863101da3dfc533872f0d021a0c3fc860305f2200c4038a250eae0fac28d88a9032e177c2454499860240ba1e2c68f01621e340448a3d0ca603b45338b730da213643cc8825104e05ac163869883f31a6c42880b10f1a022451e846f12be1c8c7ae87a3274a2a8c55281a1104a18c40768a6708961cbc3408603100e0f2c1f583e921a6129c6ca853b0fae0bdc0fc86b88163022451e80b10a922a8c24c83c5153e03b4b298a668cdf16ac38987ee878b19cc1e28a9d01622a8424c86771ff628942a48aa310a2022451e846f01da299c3578aa510765b84969866f26c91abe37d924b0d1e427c6a08b3519f605ac47143c581622a8424c86771ff615245518851011228f438390df0fde1fc42d482f700d203b45338121078a39d2339c549154602c45508851093219dc3bd81a7094e1f9c178874f0ce6200a33bc54915462a6c33b8a890d5e0d0e1a18a9e8d5f022451e8549154602c40768a670932594a33bc67709322a842a48aa30162022451e960f144a03b49e08e9f14cd19de55086ff0e022a24b078a24893315245518aa1011228f424c85a9230e21aa24cc3cb09321d3c2a4908e89330f2c5508549154621443fa849905e2201c339c60309fe1a022a4c54912fa2a6a2a4c0b11542192c42886730cee152433787e7094d19de3398aa110a202c40448a3d2042206c3a78767133a2a7c0d38689094e0be48078a248ce72a844288089147a0f2c1fc897514ce16a43be87f505f23084512464b90a2192c4ba86250b521df434084990fe9192e42884910a9226743f38dc08a9316a44288efd1c521fb49bc449190a2408440d92211339122e2f68a0a890b087404340b1811228f4058887506ce0dec1be8aa314a62894505962d090a2a82179c84f0c4e2c74312840b05e5121642782f90b4649e46b390048163022451e8485154602c455085a3091e21aa058caa109162a942428aa30162107c0448a3d0ca649e43a795f7104e111c529830120fe3744618448589162a94058841f090a2a8493c9021133a2e249104485883e1214b168a53092225d42d48aa089232a840448a3d0602213c2d58a8921123bf440d860309222a745818a25200a19da248c5dd0e0e32cc54d448f88923ff2245c8490e5512162d18aa0816302c41688089147a2a842d187ed0fce004477e844b10d62a8a058caa101620b44a378363a1162a92058c48f091612440448a3d08de257c34186810baa19cc3018aa3016203b44018ccd14ce1d3c62684470fde2a6c5298707031902c6226886a81132a844288b2900420224552965b14a602c45128363153a1bec10584850c8a20ec988878d16e62a7a242c41f089a2e2c533436381622a844288089154a596c59487d50f52192c123836305e251bcb70848b090a123c1988681131a180c87b805a86c72a840448aa50c96091c3ea8a9f0f52214459487f70e1a1c1c5448a9b06871a2468b424790a2168c2d48011235a520422a82f1263502c60448aa518ba2a844288089154a0d8c54482f9165227ac54d86871a2e1e8c05883430b46057c33c40b196522a844288089154a0d8c54486f913d62a6c343839505f21e8c93c834319d20cc2044caa110a22ca40588a5316ba022417c824724f21fdc1a1870f0cf2503c54e841f034e2cd457d8a9e81132ca40588a53071216740448a9b06a727240434089965202c452980890ca60d4c6278a8886a70d4c2ce8a0b144a257c26288b10b764c247ff80b7120a241c4db851b188a0a74356408995422d741c488510de2022451287050df61c045448a9d1536546460a8d0108a25b8a044caa105f234ec0448a9d13d6453208fca9b0de62a72058caa110a202c43c6882715d2107c53383f30cf2289408f86fb0a922a743e88fa31a8d19e617c8395094515263788a250e022a6c099d6ad0d71047e058878d15d2299c1f98b291542209c20f8851048e289408f81330342282c1cb84a4848f0e544c24133954202c43c68827087a20943188cb910a2194c0998a890b56047c0d0943a823f4e946a3811e826717a401d8f910d3102c665c8aa110a22ca4010831508de194c4af8d8702660d0c1238a0b179a0e9c05885910b562a2402385e915ea289401d8fd30a0213542a4874f1d2e4d940c186790cde4f5c07c4549900620142a4813d13be0a6c6de40b1965200846c38aa10ca60d0c1238bcd074e282c428846f0fee49e43a78803100a02c454d8b4b0e0e1d94512811f953a350454f40b1827a0c544af86af03a60a6c4ef83ed27be236c3fd868d0d16227c416811f01a64c9c05846af827a257c58f86af153a1524386870f13be2a245128dbd852e31ba1a1c3cb235a20142d4874f24f104ce0998aa105f236f470782f105ee2ca401088510ca6168c2d48011235a01a40d0900b179a048422583c282672a8417884ff1b7a2a2417c8a2505c62ca40108d8719722144237865312be4e3450585e918de00ec7658201040e082c6188a9d068603e487590f7030604cc54d8681032e077430188a91006370e3ad851a9b7b2a8417c8a2505e20bdc6c388510b5613fc2f58f0b0d062a740d381a11a8201a40088a9f0a66138c2c74d87954234ec17c8a250e0a1bec7538a889a771bc455088510fee370c6c391ad1512091c382804715ea289265ccb291542) (ReplayFast.packedGroup 6 0x1dc550800314a601e455287cb14ce0f4c422802106862dc4301805d083e23ec23d85a3027d017655080890006294c03c807714f22a94422922514161f4454487cb14ce0f4c2f088050e9e079c54d80a101d628f45a7892317b21ea43d88a25153a01746938201065d01e655080890006294c53c865302ba2a7c23e807915125c0454e868f20da2cd467d909f08621a6203cc32b144a000c529807708fa057454f88211542022453c85dd00f22e145c88795083e20942ba8c9b0a022a7401d87d7a0c2282a195c00314a601dc550808914f2079c54d871512fe0cac505920d0142273451e86cd8716457a23ec1e71536000c5298aa108fa2a74b808a890e0a289488a8ad724161b3223ec6f10df21bec5448a250657079c54d807701122a840018a5314f225fc50585e10d9a02844c889cd147905760448aa10006294c0f38a9b08fa2a743b2872300ee008453c865312be44443eb8bd9147a0f8c61c8ae70c42319c14e815d0df22a2456d820906550576573829907c6301c836815d213e30123ebc00314a6022455081e7153611f454e8a250df61b3453c906d0ca61f5c20f84312b8e1e349d288250d3203947d7820c8faf2a840f38a9b0d9a1d943ccc8270f1a1cbe02787468d9b01dc0448a7922220084533966507a61f5a23ec7650f421c1c6ed95dd0d9a16a4b154321804e447a0f3caa10006294c03b872f0ca6257c48a847d14161e6454e97011512131437f81e70d1216ec54f80b71bb6220c8088a2483cf000c5298aa10f322a74b808a8900ee1cbc0448a79122a44440f3869b195e311468b83211bb6075c512479980ee1cbc0448a79122a44440f386870f322a246578c45222e0c823ccc6870de611f450580770e5e022453c891515420084888895f09da1f44410902d194a427c83689d30f1601e44148017274d11f60f38a3d0006294c1a1809301c617b410080870ba608ac23e472f83ce28f4550800314a60d0c2ea85e10bba282c544809301c65c0410085d308fb438454e41e781122a840018a53068629e40758a6703ce17542f085dd14162a240719701010e5a542e98a9d272a135423e41e7811229e403b83e30d362a84010800314a6257c61c88050c461d7401381e71c2e3ed433bc7fd060e2cb4320d44d0b7501de03b8aa286c716ac2f5963880ef2a84044836314f1000e5508003147a01dc33b45fd8d122a6a03bc08914f20db45508003147a1cbc3cc842d22221f5c1f28b8517b62084329895f00f2245424f851b121a232c32080770bf91f5e23d880508f2201c8858c7b130d1e660448a7906da1cbc4af8949154644443cc891514ce0f4c2108309165e3d441da8c71093e02aca6947d18b562a94422808914f217ac3cc87d08e5f022453c85d50bba2a242d5894915461cbc5528799108a1f46b0b91cd14cd1cbe2ee8a89011229e42f08a0b06da194c216882717b61e347858a9d20da30c485e816908fe421489782e3144a08041cc8cf08cef25245514003811229e455080eb14ce000c7258aa28007022453c83e306020db461c88050c46188446689c5053a000c5eb46738bd2303a1b1ce4b14ce03ac1b1466d9f5e10d2321c38d16ea530484e44878fe219b43f943438c8a2a94044864309fe0d0c31888292c3e599424385498a9209f404345499c4a136676383c8890f19145528089068613fc31888292c3e0d74241c227010d0d8e4a48a3c868719141b141f98e021bcc37f8a25153a473c544408981122a820e3c39120b5047e1e596528163289454486db153902260588089147a21440e3874f0f9e0bcc55181f90c060d0c34092210342047c57d877b1a8e2a6c6a7880528a21aaa1a1c0b10c620d0c55287b128dd0d0e5fa80b085e71f3c3e888510efa26744ba8627034e129c34082df02fe163400841f99876071a08fc1c70162069c0d0877b1a8e047a0e3c1f90c06022451e82f3038e2a242d580b10f1a4f3c2f896d50c62209455242f3999e282a0fcc1f91546022451e80ed14ce071c54485ab10a202c43c685eb16da1e620fcc089147a071c5448b27144a16ac42881f9103659241e583f914163e5c53341f9838e2a245938a250b5621443018b1d08160bdc3fc86f10e261c3454d8a9d0d0e022451e80b10f1a333c5bc8a0b2d8e294a0e3c089147a07e454d86ff0a922a7434381c7144a077c59041c783f20d0c55181c7153621440448a3d05e6206c1e583f914ce120c18196c304120c92241c1f906862a8c4288a9b05e6206c1fc8e2905f202c416f8673090e0f142418bb302fe11b2179c089147a180c17994bb1415121e0fc834315462a6c428848709b2206a339c1f906862a8c54d8851016258b42c684d91036121c1e241c790a2022451e836706f60df45298a251416071c0d482f32c5a59441e245498162022451e8d470a920d9c1bd837d14a628945058451038d15260fc834315462a6c4288089147a136440d8e2907960fe42d48a672376364c51244d98c06435a1e2c8511bd238a21a1ca9b0dfe02c43c68653078a2a9441284d9153a1e841a144d9904e05ac37f868729c6427c34c43c581621ea43d18a9d078a2a7a0fcc8510162022451e81f90de21c1437c8a25153a0be44748d470ff22a8c397886a83f307e4873448b85f23bba1f5ce6d2066034c20241f983f22a7c42880b10f1a022451e846f0ca6)) (q (ReplayFast.packedGroup 6 0x14f611290d52c5a4492280c3f90632294c223965286330fe40c68a9d012a28f418083672ca6107c2478be921a9063604a8a3d00062a644af818d15460c641fc85d90a02107c2268447091e2a94529856506020d9c59a8d3f068a2a7c107821116fa18ec3ed89d1113621f48b88a9b16ae180c57f8ccf01b10b1e54f868f058d14062808aa08a5b0fe4b294501831a2a8c18c800309ad0b1e5528003153218e454f878f104e3b2439f8c9b16e60b1c259852d118625b226bc84d07f2578c6f68bb886330c6454d868714ce025462f8a3c86330c640178aa0863306345518095147a299c1818003000a0c6454487171f622cdc54f4319812a000c5338005031a2a8c2768319153e532438a8aa08633000c54c86f90d1e2a9400296c90f1e320c64d8b352476373411c887b15d238fc0df84d72bb50b4e4218b3e859f0b1c471423d925e43120c6c0031532025451e80210c32176455086c308de200c40383e9005e063411e831914a508f60108003153217643618095147a11bc0c6823c8513034c4d9416f887a2e6209ac29f11b6241448c83ed00a604e409a82d30ebd0256550802f154a0a24551816f14a6000c54c8dcf059e2a7462d850114ce025454f853d11aa156e3a78c468a7b0fcc04a8a9f091e594a280c2cf153a0a24551816f14a6000c54c895f1f1a39c43f689cc85a716fc26283b8859f025454f8aa10f420b3cab68847112e46e44f042cf812a2a7c0b78a5305122a8c55286c30fa2299c5508003059e1d3c10142cf9d761e8403087470e8a0a0cb628295845e00dc377416f954205bc1448aa3012a2a7c6ed8a250b3a2ed20b7c33b012a11bc0b79633154905be550833b10d22a741c48289154605bc20f8447089e299c3fb8a9b13d616747808aee82df0a245518a9d00062a6462d833b10d20e244af8c3d15d6299c7c68dcd0fda2a6c4f58aef1e02023c16790c102dd0a2604a8a9f12aa2a820fcc7591f0902561448aa3052a2a840fc8ae706760c54237802f154a0b4c2808707000657743c687ab0f5a1bac04a83f3091e43ba280c46f062a2b9c14a828915460b4c5508a9d13d6350451242d380062a646e788ff0e46257c54d8bbd192243fc30f829b093e277c4da8ae8805f211c01781b70f6240e2017c84720ae00ba144cae700061c8c550828914ce0c243fe963d0bf90abe426840916b10a565738aa103f21c8c0018a990de22b5c14a8aa3055e28943808a9b188e57743a78932855f2a84573833b055e0b4c39181f915ae0a545518003072a2d242c942d38de22a2402387050dfe289454d839505f23342157c6f100de2a2438286ff144a2a6c4f38fb703ea3d6a14acad700060a2453382950f521f9a14acbc115ad0a2642682af1771080ea68880283f32a841018aa305a62a9400182890e460a5426a81f919362a743d690f70b2507e656b87ad21ee07e454d4203851214042248a6705be0b4420f8003153217641698aa5011e0a5426a8ae7166a2a8454e884d09ce43dc54494f315361bc43878a2506de2f241014501851214f478780030a0114f61788aa08a03102404592e910310b4e144808b00061154280884316520b4c41b45018512115426a8ae70a02139c54e8af50d1e4dd43688aa104161e341788847144a012c1ca96bb0ab6106a280c289011e2a84ab684ea85131354573833b0512138c2738a9d15ea1a3c64d86d115422a943c6853d108e057c41d428995420a2454e8af509aa2b9c19d8c9b154a14f44238eb085132a2414a80870a0228941ca82888a03000c54c85e3052a1354391870505120e5c5058d21096e2a842808aa30986164ea688bbc898707bc2614501898a21d454d42898e4614040f781d106622f14144429589aa2db427486e309ce1b84544859313ba0a54512839522be140654d86ff0d1214048a18aa28a03102419881d3195d0a56544820115ce0cec11c822f0e0a2b9c1b7815700062a642f1846f1766282c765803b052a0b8c28082bf1b6e0ae42c88aa10ff643b439c4bb380062a641cb90ad1536454c7c38d3915422a8c3a78591109a1fba2c9c08b1bfd0a5638285e31a4e3b2c01d82950a02164c4ed4b6d8402135454e8af526e92ca6204821710864ba2573ca5310d2080457384d515422ca454e8ad726e92ca6115803695cf21a45298c6d153a294c434820115ce2a841c480031652320c5b98aa50f1a211c676951f036d2ca60718c3d1756107c59a8aa495cf2b9c57acad715412b9e37896fd14a52b5e54e86f30df627365f08a9a90d3294c03f8aa5121a58b420f88270f1a21a454f8b35153a2616274970c90d3294c03f8aa5121a107c1c4917b0126299c550962d240a21a454e895515461fdc54d8bb517c125562048dfc90d313a4434490d87120d52474c8431aa123560438283271123367e690b1050206da43ac1ef1ea91fe654f89b510491fde0018a9912be20a431d86391f1a1fb66408af88fcf255455247d1861210dc0108003153233e431d847da05e26fa1a1ca6719f2294a0f3cf4f03cd0caea688c3884f720fc5b541e783ce34b455041e783ce299c13d845323ce2a8213dc0031546235453c41e7a22642c43de91e9002105766368a9c827f48dc04340d5810e08ac14190d51c49028613d8b1c8113061406a80f480f3429c03bc7fd0fb60c4442e405d82864272001c08914f2) (ReplayFast.packedGroup 6 0x2a2454e8a250f52324c69641e7954a079c3a78ca11541079e10a8a3d154a2a84001883f1942466caf18767257e2a7c058c1d31a1102960018a99042a28f455280a503ce202c55180b114ce2a842b5c83f102510a61c6845d2ace2e8479183568163257c0018a99006a29e405281e7016210a4529880b15462a94272c511154110a61b6830908422cbc23d8479076a0ecc398818f01560a344628c89197902c637f86f30e0202c20f3caa5042a28f43a780a500062a642ec803514f210a43fd86870d12397480d8a9d153e180ca6881e700f6294c3a38a6704d6465a26bc74f0a761d6c5518aa11b063282214c4d700062a6401a8a790bb202940748215147a2a944af8e510ffa139452983090cae0c2c533857108521674296818f1bca186c9848663097e217c2b5459d8e9e1d745518aa107fe32822b8c5d91ca211ec885818f0a5b15fc596889121a113960018a990bb2394401a8a7912be079c54e8093187a080420f88fb086a11ec23c910b0aca06240c782bf0239135e01a913b14f1029610a8a3d006a29e41e580a506da0e045298a2506873d8498b40a586562a8c1e58aa5014a180c40c883f154102960018a990bb20d0c72880a48687000c54c85d92915029601a8a7900062a6410a832b01d21764552895f0b6e131425f8a89068614fc2bf849f1122110406290a7014a27b4597868714a6079c54e444180063dd454c4343806a29e40018a99042a0cac55183cb0bb22a941e7829f161228f4533828b0d364274944809d227e28940fd8d57134249fc54e87bd09ca1bba195c0031532176470085b700062a6401a8a7907ca176425f911710061d6c8138af10b71093e65983b9007e11dc12743199a5a423413d4215812a2a8c01a8a7901d6299c0c6caa51542061e41f8d58817b0c1c42e40958ffe000c01a832b14f100d60c68a9d017a00d455295cd154100d601a8aa3030e2a7c04a8a3d0042063454e80ed14ce2a8410a87970932209c529841f0122289440f8a9b0e0e5b5c6bf421580062a6401a8aa3031a2a7404a8a3d030e375c4af8a9f11fe3dfc550851b01da299c10a81571b9e294c0488a25103e2a6c165c7071afd08560b986390fd5061e001803529a2063454e8095147a00d455180ed14ce2a840bec7a1023f200c3a7872e817b02f40c380351546025451e886b1542000c01a80bd02ae18c45518095147a2a644af811f153e05ce2398824823f047c0c68a9d0e0e02f40bf8179012a1d949a287a11d761d1494e96c526f61b0208fc0bd02fe055c3188003006a2a8c0108095147a11bc54c895f153605cc0768a6702fa4f040ef8a9f042a2a94882882927e23eec6eb85a511ca110408f892c82fb02f4512817d030f193c552417d812a28f401a8aa3000603b45338a9b017a05fc0ab8631031a2a7454c895f220a3eec6eb849f0ff22a8417c870f1e525a9a0b9ca9b017a05f40bf8631000600d4551818d153a025451e8a9912be1c0455086ff144a2a246288a5301da299c3328aa5104a3aec0c38a9e817b18c400180351546063454e8a99042a2a94328856509d205cc54d82cb0de22a8475780bd188d0b2e0c68a9d000600d45518095147a2a644af8829104a0b2c0768fbb220a375c53385a50a3624a43f58dcf14a6024451293c10f3905ce00182150ca216340c68a9d09d205ca10ac18d153a06dc3df84550c9a2d1c41b4035831a2a74001831908ea00d40478e18806b063454e831908ea2a9410a8035068605fc296911514a633e426b452d863200d41a1818d153a11d404a8003000a135e26b8a668687063454e831908ea000c32884e90b1a05ceaee8aa0806b063454e831908ea025451e800315362a844268035153e1a240b986511a8e0d0c512870103be403c3a796db18a90d0e17c870f1bf105ce426818d153a0c6423a8aa5042a05fc0b9852d05f23a3425483f9071e0d0a296c18d153a0c6423a8095147a000c5128005201e299c3a78daa806b2a84426818d153a0c6423a809500061e8475d8ff3006a161400289e114ce112c29644d787f237aa23ad041036d0c660c68a9d0a022a9410a80030632294c67c8a6710522a8420f84d68633025451e818d153a164c2808aa5042a1ffc0018a9912be0c64512800514ce111c85a905d135a2a847aa8209153634bc1838f751ca22f9a18cc18d153a0e3c90988290632107c7418046842b085404a8a3d06be0d9c1bd837d14a611d45124319831a2a741c7822524862a8210ac095031a2a7431885930006140454c8aa50c7218ec18c8a9f042a15c454d859d14a644540028a6709ae2a822cec095147a164c0018a990c7218ec4af8301205e1fac2ce86970d2a274443e885f0176353414d83248b3b025463b8a3c8ae3025451e86890ae231dc5294571812a28f40c68a9d00062a644af86890ae228940488c5f14cd15c634481df0e021ab46a68fb50f8627445964215953e025451e818d153a2a94001841f104e1e3455087970fd61f6c45088bd042a13a4aee8a9b0d1231dc52984472e1600145334215883e063404a8a3d000658b42478a531aa6299c69f834501b615c411c82148a03210c8208b9d2cbd0c66318818d153a025451e80030b3a2a9418c850114a6299c29e80da8b3b210c69b4319812a28f4180818d0e46000c54c8aa5063218ec533843708f9164e00185d91531)))) (q (q (q (ReplayFast.packedGroup 6 0x54c20e41c9839e13646d241779b12201451f83e314f505765fb8f1c81f714ac2928c74814b4e3c3a5874702ee161c712409586ee40d201ed25f021100d61ac848d2185008628d90fa8007057451e8003012a2a8a001c03514f2057451e8377004202940018a9922a2079c54e8c5b20da1fac46080fb0d0e0824391803d07c20c140ec81c922e209d21f0c0a5006a29e40ae8a3d007a257c0018a9922a2079c54e906d01f61a1c6b486f318b61fac2c987fd060e217c2568640807b082439181e7153a03ec0018a99006a29e4052815d147a164c3ff895f08ee20a41f086f30d0e0ddc182803d03b213ec8b88f6b0d5a152c4fc447781f6057451e8fb500062a6405281e7153a03ec3798687006a29e40ae8a3d22a241b462d87db117a1fac1bb895f058e0f843a188270d9e21fc109947918b10f86100803514f205740018a99014a079c54e906d18b6454420f961f085a38fc1ae835504720b02163c6f30d0e0ddc8b8900303c20c1c41186ad10be12b45d4420983ce2a7407d86f300062a6401a8a79014a057451e915120da316c3f588c10042208454f8cfb0f86320c7ed82c681f7000c54c803514f202940ae8a3d22a2079c54e906d18b61f6c45e87eb11861e2c437859306ee0084533882115360f84413841f2c3e10b423b8a9f0d1e135c505819109c2139464186f90082082407d44e5842606fc0058c6289c308e437d83a51da5135e071916306ba289410086fb190511de3b6808711aa2eb4a1890bf183a15cc3e987c887c3000c0528a9b07c2079c54e802114ce1e343c79017153e1ddc39743e183ce2a740108a67014a33ec54f8347aa12021a0f3c035014a079cb0f841f0fae029401a8a7903ce10b4217859300062a640ae8a3d22a2257c0c88b930fd61f6c44d9215068e2bfc06e421987c231cc10c80dc868f485446380dd07be08620f3c003153200d453c80a502ba28f48a8802114ce209c5c2878d03ce294c1e78a0b006a29e40018a9912be0d1a1e7c0e3010e35dc9058ca8868f0ddc3a181911c0e11fc1ef82bf222e21f20f3c0a500062a6401a8a7902ba28f45c2837722a2257c18084991daa1fac0f38a0b118e30fa0f3c0a5006a29e40ae8a3d06ee000c54c83011daa12644138b850e8645444af80e910ca001c43e415d806a29e40018a9902ba282c0c883830bce02944af915103ce10bc1e78aa3172633143c583471ae6151424f43cf83ce107c0108a6716ea0c546ab83ff006a0294b0f815d2936190c1a5c1cd010d079e0018a99006a29e4052915102ba282c0108829104e2e141a581e715450d2e01a8a7900062a640c883830bce02944af8fc107ca11fc15f8347939e0cae65f944483cf00d453c8003153206441c185e7062a1ffc23f847b057e2e3c14b88c911b624141f88053027204f433185970ce60ba20aec315014a00d407481e714a6587c0ae87ff006a29e41b68021014a000c54c895f0bb245445ed8827170a0cac2dc861b0caa185c6bd906286570854447828d018a04e4270428d81520d1a10ac88b0f163d9c164834a82bb00d453c81e714a60db4052961f00062a644af8aa329a21764623891524ee44b40ae880707ca2e1414641e783ce2a8c1c6802114ce0854a88853b0d3600d453c897f144a0e0405280031532257ca6885d9188e49dc61e841f22223b6488c828d96ce319a0f3c38d0042299c10a9511006a25fc0528821000600c43c081e710b201ec0f78ee50e0e4bb210ac97f071a008453380a5104200d410a83ff1d21085654d815d9546000ca68832b100d008601a8a79119e0082075cd832ace4bca010c0031532176410a803514f2000c54c80eb147a008455180a5084e0e9c4af92771a2a2f4c3c6815d09ae282c2208a53071a024c272818f0a860194033853b13ea0a3423c83cf093e26d48128a9e851b109c4c384771142146c1468f468a870e346c195672931139623d847f0cc60f2c1e783d1171e0ccc24f80b30a8616fa26bc78d006a29e421380031532257c0c88e5308fe198c1e783d105c62e3c2c8849f154216543bb8a890e261fca0aec0a5006a29e40018a9917a6345410a9277084e257c54d815d0322394c23f83cf07a22e3c727849e82bb0294001803514f22a645e984271a2a085493b80eb147a00845518a0b0882294c049897f02ba0e3400180930f1a1b0c59a901725da2a7c0e7966a88832e141848291000e219210ac03514f202942138829006a29e40018a9901560f3c213895f0c7618e432a8d1508fe0afc46387ea8157109c7d58bd2804300d453c80a5084e000c54c802107a63f0441440a581562a8c10a8a3d014a2a6c00194d1100e0f2c220818d81664782055c215147a029454d818d14ce135c6c1853b07962a940018a99006a29e44af864d14160e0c05584e48c9b2a9410a8a3d014a2a6c0c68a6709ae360c29d83cb00062a6401a8a7912be17f4529836d01570c242108b2f07660ed423d8479051a02ac65e45fd871a032a2cecc3d11f6038c32681268ae31c2493491e089af2a9467f8aa083cf0ffc19b80c716de550435f40a583ce000c54c803514f2029450581910706176410a8a3d154a257c55194d12222331440184d711d5079e0018a99006a29e40528a0b03220e0c10a8a3d154a079c1e583ff08f6299c21084e589ca294a0f3caa503ce1bfc37987011542) (ReplayFast.packedGroup 6 0x29cc56e8a5e8af707340ba8413023e11bc1f080030a1e153c3798bc31b1218245a2875d0eb62dc41f3851b120e56d465990ab16f5153e5548ac10c12502a287cab914d6369c5b842a388de0a8ca68850d0716143a2a4c97f28c1143ea688b712b6a53ea286c97714e62abc55c8ac10d0e176465985b70ffa12fc2638311061e25fc41696a1120a0ee2151c2a314e62ae45608d9f14910a8e237856882f31e8c0bc82a286a332ec50b8b7114090a8e1f08413039a047c23781750f4606dc41e841f06a20a8c952801111f605ec0b88dc90a921c74286850f0aaa534404e854f021202cc5b895b50b71153ea6883a30c9d15263d183510406047c23785492246019c2a795808a931e8c101874485470f84101811f08de05d43d184e30b0615f438e87490fe60a8c6e543518f46080c39783510f4606dc41e8203023e11bc20981cd02ea15ec9478555010e027413c874505f615247a287f28af71e8c41e88fb0406047c23787a3010e4e243a282790af6372a1a8c7a3036e20f420f83e10406104c0e6811f08de05d438e808718261d1c3a28951039e1524a6885c501c60d44327caef219d171641e88fb29a2107c23796b7024e0d642ea90cf06be16e405983370796201cb50847a8a9306dc41e841f1c6a4a3cb5b85350bde53440328507223a433a1f0c2030f4615246098061160a06dc01b83e1216234744fe454984061e8c3a38549039e021a2b4c00325762d1453491d3147d152620981cd023e05d40c9854908de53449ae8b71257232cc532454995720cd678c8a9484071dac101833518461f7c3a08cd313ea2c5a19ac20315f61d3c20981cd023e05d42a485690669161e27188fb06b915a6237833f0b0d0cd600185c5025211bc19a9329010e53444f9917525e22ae45a98a48866b0e340638093066a021a2a4c20315f604a43a78413039a047c23781750006193c2b4854912ee2ae456096a1142e513c1c1900329a23c6465d866327ea18cc010464f882a2aba2b4c7a3083e20f43188203023e104c001856914e62bb450245698f46107c41e81b7056e18c40ba81cd0826047c3a78afb025211bc0018425188e25dc55c8ac12d42285ca2786f30d0e0e0c65d8b1f0c0e1984634849f0ad21e2a2e2c415020a29ca2a4c2030e9e073408f8003082b447c6c48a6884071d3c20981cd04061052298c5d526ba138c48b44159ab21f7c3d18afb082a2c1409487690e9e104c08f81751572297c29883e1158114c61b689770d0e1bcc355916d1b6a29248578497107a107c3988cef0ffa0c3459643e187c23b7224bc1b7106236ca20ad0b1119a3a6c0db411f823e104e3d1883f0ece44d46508413082a25d2209c83f226a125c0c387a302a6104c1539024892f1d9c41f87a3102e41a46c184158aa61d1208fc497005e10543d18a851bbe047a24bc1cd005e29ea20ac02f08290416560810514bd10560ba81cd14f629f45428a631bbe429c2ec85b720f216e40129027097e0f6c57842d79a6e51bc16b8554839b21143d1872a839316dc00e8b7a82f3023c045919482eb1d943d1872f0f4605e441e94ef0eca1d140ba89510d721afc389929c82f31e8cb5a41758eca4b220a2c1450cda0514047845d0a91051622e814502ea0f0c1e5849704d6027c2e690b1263a1e343d7865082eb11740a285310392125c20a826b039a05d4791928100ca050c8be92a702f2027c3c687af2506353c39c8a2d156a403c5224415882a2e843278f22882b11745f285cd2bd242c41c581c9184a125c0e68277082a076407285c48ca34a0c40295888c9f11745f283930b9a57a485881c9184a125c0e68175278e051c2e2d2810b8a1ebc104885a8a633f743288530828b11741ae848502890efe013817685ab2ae43278ac082f306dc858414588ba0d74100809f0006051411881cf0d9e0f247e581790f9642c43c68d4f22ea1b4c560802d1551051622e9228813f117404f835d028a3694043414588ba027c1ae8145039e0b541df8fdc828b051422e83c90d9e47a47e5414588ba0f240a2809f06ba1dec37081b7217613f2370c09f0cdb56440434655890a0d7204fc09f010d19467ee828700c63c8a04fc45d092e09f404f4497a4a21b3a04fc0e508ba072404f8651071a125ca37949121621f2c0e682770022171432a91e3215e08242ae87870d7d19565d094c12235194624b87cb28de524432880030c1e38cc523449788ba072404f81b50ca206dc85895e90cda039407180110f5e216c57584971742044c79181291c02000c94c9677148e201c1f48abf166e19542ff466d8f52472442d81751701194622e86510cda42c404386cf04fa06da336c65108ba19b4367d167078119b632882d900221ebc5654655860e03ea328c0e508ba0d7432890b11d8605e4894465188ba0d741008ac70f1a021410e8d771462572c560425b84a6096c04f464f8f1a19b2326c79f0b2b1d344954593908a1a022c6c3831431161e2ec8aae8ae7297c2b9846522c115ce52f85731f1e23ea2b9cb4f124615863d8801085eb1ea417a45458bc216dc2dc80bf1659140677f84a888eb11d42804525906a51c40db44fba92a29f226cd5f52cf9135e823847f170a453c7864477844e13fa152c1cd054910762478fa287c30a0403087412ac909d63028a7a841316342c0867c83cf15842a9874883b3)) (q (ReplayFast.packedGroup 6 0x22c04787bb232901fe23191d50116023c3a792830f76354477392e50c8a216c66f807e823f0b54419874f013e047c94183511aa206cc4bf8c3d012600cc41792568367047c94181b703661924001823121625b02118c11f250635443a780030f7259f4417832f01ca0d5c1c582311e02073c3a5853500ca343c88e41b39aa2216c8e38bab01ca59f208fc1b70e9e000c67b8125023e1f142b283430cd62a0c5689461178607ec2768ab7036606d469e8ac5142a2ab43a986050cc6470c05f802086871d3c61e80e3024e20bc54988150c0609e686b8ab6823f06dc001883d04ba23ec08f80e3024e07ee2358aac823f06dc3a78125023e0d0c2088087019225020dac383142906ce50a81911559047e41e88fb0aca42c467b825d083e14945418d4f0e9e0cec38d804503664ee42719461245a163c3fe85910b36442c9fd860329ca047c2db85b90252018c95f80a903f606d43df41b39526384c3a793b914e228bc50a8aad0076090c4ac8cab249904964928d51036e33dc13c87b92cfa20bc197957b01ca0d5c1c58f010462190c0e7874b0a6a01940d9812509b109e60db883d216223ec9c480870e8a254413c853300d24afc9fd435195960b56419809f0052009c288802f150a00a40a280030a1a23ec16a8c3d22c22abc30287b120960d42286c0030a2200bc5428ac115721bcc014814514e625dc5638d4f0aca3e3c4228aaf0bb218143fe850d0b6e429c1888a312496227a16ac1b711f6004441e80e505a90dd63de83752bb915f6517870515250dd62c4857d23ce0dd2388c8fb0f7a3cf2336c8410cd90dd60ac87072a26372a17ac375142d027e04f8179147e291c3e58a37108a00a44728a39244e0bd45248ad3146a354c210832117d21b3a336d0a91071179691a808685af1c244f440238f66210490c82d7004505e604f8179147619b447285c50e2217942738833146a0d842f783490ba6021cab081b68693033c070834923922fc2336c66d013e05e451d85e5164623aa336c00302f228ec04f86050ca63e0c2db84b70cb505e60bc874f000636245248a470eee1b8c5204179800619b44728653013e291c3d481790c6234b45248569077e2c1488987071db905e652381790006178c4728a391296196432e8591032226441328a489323027c5238d2d107e2dac8fd81b682f3194c0018603193e05e22f2c5e5148d1cf638484e71d9d0ec63fd873d076217fa44fc5d9097e440464b45e591ca28e404f894b000600a452291c30bb218140549101132234b43188cbb0bf217ec6f28659018a14ac2c8888f0bca227c4168a41214e046a4c8c0030c0a239451c8653005229143fd8a491b122dc42b487570eb205144c88a34813f027c336c029148d027e04f80030cda29244e3c02721f119b65218a45166e291c41f866d1ab228da336c3a70a22354a04fca43148e027c33689c685771a3c15d9248939b1a3c3c88b42938f23945248989a57620c62fb80028cdb262451b88e5147219b467f9253146a35ac31389a91062286a4c4c8e5131233fc9298d6b1ce5262647285691491027e5218a47005229144728a391296000c1d381871492027c4c48a350eb21f2c0bc880707ce336444f8d03166e0c3407d81649323183c51f8f832386195c68185b7222223324c4ca471492000c40187cb02f1257e3a78931810e23549528d9492570f9428d49298d6e1afc38b89ac9247021cac881b6922f41bcb618e4291cb00bc52342ed9c86212422a82ed11c924563fd83ba87eb354c1fc83f491d73c543fe48e586be4054837410b873612ac0a7810a91b71c34b6742db81260b6c61e42058dee0812467c3892d251e164a4878491231c3c44846a18ff61a82038c70900e108ee22e823a8e93210c3a448cd803230d2463c60f2c0523162ac8c7e915f2ce44fb4205801608122c5c3990b15225e56f832489330d9c24c4891872a42da445c7fb18f121fe00e8b3a90f7183cb184875811e35820d5c85103552156386885490d70e446b248698bc255ba41dc1531bd920de7188c8e90631c54ad746738e0a3b2a1b5c3850ce502261b5808890273d3c6d044238032108a405c7131321078e2a581e28ff31c147e9427386ee09ca026d03f00990d6e3e9835a8fef156470d437982fe0de23f3c93123b51f7e00d8b508faf213c7a547d18e222fb23dfc01d16591e8e00d8af2801b0074006444f889e3ae2075c38d01d5179641f85e4838f58b40e3423b9c9608ea120c70d04811e7e38889888f0f1c44457476b908e271a10dc08b04351da61c493bc8e931024b47474380ae5a423a0c2dd26d51cc64278ede8ddb1c5ca7546e38c0a3552370d7010dd91b3e3d490f684bb210412e466d907e4032330c17123e9193e6a38ff88b8b193c1bb837d0b8a281a328c719148d193e51c838314021716722897f15a515ee071839306b106fe0df88c48a1f038c90d44fb8fe61fbc17888568827297c9b4880287c312dc8b642a384c60e6c023420383d24bda0e6c0e517dd05962fc85ff02ca3ad20bcca490c1228fa0bac52f0bfd00a610187a30e5e00a208fcaa709f6198a014c175039a104c08f83e102f20a8c11c846f0006143c2a786f31786171420a857b0eba29a4ad98a5500520f4c184836d11a211e477882e88b8b07340ba8413023e11bc1f081790546000c287854f0d0e) (ReplayFast.packedGroup 6 0x597451f894b08de17642818a491fee186462394e318b6373c3ae878b093e164e1ee8134867b0cf44134591900a201c6e7875d0c3e2be22b0c99100950bb617695d08ab7183c00142238446104a176ce43006e0d9c8378ad306be0be4176965d147e140c83c8a488a070be4b2e8a3f013e292c592855a85db00dc1b3809f14962b4c1768a3f0a0629241fc855b946e10dc20545598c6a000a281c03706ce0bb483c8a3e89272094658865885db00dc1b3809f20de2b4c48b81a905da20c45244457a0de00dc7218ad306be1d3cae882f903fa0d9c5248457147e362cb2e44579c8600dc1b38ad320de57440fe855b149107f617c899d109a07f222acea5010d106e3bd81a307ee1f92209c5ef0086104c0888011019a053caff441381c2380a206c0430e2e31821e2c74f04e743e4001422380861c5c2cf85f11be239046e341fd881a363201bcad31c860d7c837803714ba0be438a81fd14c2000c4238df504461d3c3bb877908361154008909703562952111c84705f243746fb856083fb390c01b8a5d0e2a2b4c17c81fd129e28d41398a5f078a194c20984570f1a1fcc2818a590926088c2d681571e5211cc6794503878a194c0fe84131c8600dc52e871515a60be422b878d0fe63be43c7874519e5124e721803714ba1c545fd42238446004222bc7d10789104e1e282730e9e194c20943c584e6297c721803714ba2b4c17c8a3520de0d7c52a965d09160f12139c8211c8600dc52e871515a60be451a906f08de0d7c73c87770fe2000c3c68d1314aa09cc0d482ed2cb9102e5b18002878b461c4ac413b879620c201bd5d102764b348378a351c862b4c1af82f9006e298401488471bea33cc6c684a3089a115452680110f5e0f1482c8a5e878b5974a1f899d250e1564315403795a611bc51a837d20de0d7c09d8e4305f2597452a81fd275e178c01b943f14be0676001815f8c6a182433a4037a59a07f49d7906f06be04ec5698e4305f2597452a85e3146a253c301803703060674796865d0cc618ec2c8815f203a297c7dd88031bae2ef43a78af9274a2fcc52c415f95a641bc0d186031c860be420f849302be2674600928682bf297c6708826806f4b340fe93af20de0d7c09d8ad31c860be4b2e8a550bc628d44a784a10956107c4268a5f170a49dc41380ed1f76200c6eb8bbd0f1a29343a78af91826296401b870f0dc904ee9668a3520de390c56983cb027629743878a590816295413981a902be4a341768a5f19d606a45be86310fd10bb64288975081a0fe44ce966f0b524ac48fd932d0789057e8378ad303520bb4a37815f0b46115c2c9440b83fa4ebc37180028277574496681fd275e1bfc8378ad31c860d7c17c813b0efa25d420585910b5244e452a80390bc6140a09dce4315a60be451a906f14be250452a82730352214409d848f12b1250652f83cb0ca623b69b4880682170be49c685ed0b5219fc08589750c5d1f46689800284d3265c00141fdaba241bc4768e4303fa28d41af8ad304d21ddc3a7841284d31bb44c88719181a010c17c8269039647ac3f9884d0b4e297cb1487d100d252c40d184a107ee565a0fecad31c8641bc1af8719181a010c17c8269039628d48b4893903fa25024c8cc0d0e320be416e87d1046d25064a08c0d00860be438c826903961f44a588a5f078225660768a4c9283303402182f90e3209a40e5846f1cf24074255804b296206746a349338166470a476ca5d20de390c5698917279e27c470f8c0c8efb213417c8fe30efa26744ba8d8c86f70c541bd80de91d7297c0a28a7291874cf4461447786ba174c23b808691874c741ab489f8e2e09f66ad8086844f23ec84141d1810e09f498782271d7a038c0e845c38c8e170c33e485b8e0e3fe4aee953924aa1fca41ec38d2a2120e67b189ec8e071c0c69044eb89d6174a0e8c1d12d3a0e92417c1530e0e39d477294c4905706846a3448b90a2122a408d29d2a6910f621e878a8f8f16ac68647c58e2a214417c81a1175e379a3d8d1ad0b524e3216bc841297e55c4158806705ae1eb626686be8e530ed41d98117022a1ca4137849f105618f43c546f7896e3412321c0e3010e049cac887c511f620f2264c4cb1b0504b62fc85fb0a56132409688ec8b9b5464a8992408b370e3485680328a0b1c2c6ad95c1044a1ef447d8cdc86eb05643838e750d9e1ea435b81ef245e08bcaee83752ab21fcc2828e868a4b0ffc03d82a51dca051c315450d8d721adc4d688f50aba20447f0862a8907021c65385cf1aed11ae11287c685470be41518f3e84471c2c3d6822305de1ba41a6c7f324aa1ada107c20f069909ae29d826b1d91118e199833129820a9221ac7091db6139c499426b84d6460c1e044118b2e19621d4c63510cd0a961e3943705490d461ff90db16ea530419983370716027216cc84d1b550b563f588c30d122c4c631800b0966326c5c686f71c7d0ade42693c8847f21341fc82312376206c3d596e8846321349ad41898c3658fa08fc18f0312047207cc3b307762d6c08b87ea80ff20cc16a874f013e000c08f82b708c60b6c8ea807f0cd606cc6a782310f1a0b7416c890d23960d7486d8a8306be033c5568ac512e6285455f8ab714e228bc2f38191086a1d5407c823f08fe120421283a907a2300c39f4343816e1efa118c463107a120c2e6835c8367))) (q (q (ReplayFast.packedGroup 6 0x1bc456c958c84a30ffc080c6b1010d02c60758d7502022adc0588ac482030ffc84e8331019204041c682512c89289625f80bc84ef0ffc58e8277010d02861ff807b0142029248fcd070a452456043881d163a189c0f6911c84a70ffc06a8253010e0a0c7f848e18ffa505c59040eb81d62b323cec97f14c118961b68d5e81ab0ffc06a40eb81d62a0a1a5c7b70f6a230c0089061074a03946284253ab8e021c43182830aa90746308913c8257131c7cf40eb825603ac53881d10eda34543c687470e8a4a741a58f5283a303ac3f28a7102561c8c32987ff03a2094c1bbc381070628bc160c97f1429094e3ff865302561c8c0758a710fca2a4c5c28d15156e094c51e88e084a734545498829156e1c8c3ff82bf058a411c00190d70bea24543ce41d195262e1468a8829156e36fc52e8e6d144a05a447040eb82560ddc20f8431269210bc0758de3163a094c312876d00f60b0446a808703a21f24609462595262adc3128575904a2e442ba8d388c4b194c3a6890b0c4a1a644124625956e13143298fa10b3234e426a84f701c617b423b44f7942a0d4464e8a4684a7107c6f18b1d0ffe1e345d686250eda2bf45ab807b0e8a0f2c8c18a47253a13dc6f785230a663d4c06082530022484450a462595261c8c55b84c5283601f409f891f0d0e45b4657829d0ec23e8400143778256294c1bb876d0f310dde0758a67104d03ae1c0838306ee28bc50a8a4707fe03ac312945294cf2a4c55b941b0e46194c3ff8a3d11c21e343cd82bf05922afc23c83cf079628543398a2f044a43540278e2494a736fc52e8a53104e1e343b68e8f0e8a2c7494e8b5700f63d4c1e5969b148d294e4138ab715261c8c32987ff144a28f4a0d88e0947b453c0014a25956e2a4c15f8dd1208e1fec3ce90d691c3131403e813f123e45b480187611f4230c23cecab72b6e2a4c4b98caf2b324f7c67789f88b2b1fec180830b27be1cb209fc5950f3904ae562813f0ca604ac5124763966e2b0a39ace95149511ae38595c1222a0b7c235457d8c2258fa095cacd15061f944138a930f1a4b3c09586f10afa2e8c3738dbf0402558a095d2cf0f2e1e543c7878d0bba29c44b98a830d361ffc47095c1145e0e04001914f13b23e843ed87eb114e241448c8b5b0b3223cc23c847b196a0b9c09581950ec60edc1da86110e6a0ec2470d2cf0f1a29c46df8a5d2ac60c2483f8cdb0402110426a923111c228ba512d5b7027e2b345418973152629c455b85dd098a1a24acc8c891a2a1d543cb800313b24c2424f42c1810e445411582c11aed282e25c80bc8d63207458e862704ed07de61e8350827f2b3400181f7148e1ac41aa857d027e55e21aacacd148e1ac45418a930b8a453c56289731f4227dc1aa8abf24ca2cdc64d906d03820c1c5704355810e48dc115875f0dde1e34413841f24520b0616083548ebf13a42e7875e93ef2b344b98a83269229744138301136a3b54766849e8d632a4c2ee8ac5156e1a244fb41f7952617745628a0b03ee01ec3a786b1259e2afc9d0951d2a751ac603d8b6f07fe021c91b94cb223607bc35880c706622dd41d1841f104e482c3c6970c94172a4c2ee95b7156e131464295bb24b907de58e8ca303ee56e24fbc7fd152632bc18e8c8486834a943de834093eb292c74a8f5491173b5444549f39a0e4e5a05ec305017927a676a82e893cf045c9f342ef907e34b43d4870f173e06dc64982ef29e5278626a909a93bb3aec5214131801212cc09846078c0e4fd24accaa70dfe2a2a46fc8df14f5250653d8bdb14a924863788d5b0af9245e59b8ac884a318c49b0410784a2041a46fcab1084e29a2418d58d0f3e2b423f4c1bb0f4519d63aa86748fcb2b342138a708f7701b4b3e8e8e8f5f107c86d8ef28da71b4c96c8aaa84ef09dcaa7804d02451df66328aa88a07140c03d475fa72a35da37ecab10ddb29ec7828bdf14a91b4e31a92d68ceb0774355463b9de62d8c7828d78836718d49ac41258366049212fc1e904bd16b62d6838314f62d8c54345ad941a2d8c50c458594120e0c53b45039032267442c42d1950e0e04519425f843a2f941ac825f02f60b4423444f7a85e1afa27ac93d08af18dc3f543af875e17ea0a0c5a318362c64141814107ee16147f0868080cb306c58c80650a69104e10586fd1fca492c125824909ea13dc173811f0cc50fbe38a95c884c3470c55741ab84be098438c804682171c3c17c81a910022144b61906b0356351c27786470215068e38c86ed00d2068c20943678bde010c898433d8c36185c1f7866711bd0bb614087bb0e8d08466cd82110d222172108cd9b0da61b441088ae083d707ac10f9446806f00dc1b38ad3067a4ebc1768a3f0bc6027c5258457149241bc074846f03390bb617683cb1c8641bc569835f1002574219ece430db60cf222bd5d11c8600dc1b38ad320de0bb41e5835f0a050cf6ae8803706ce290c17683cb08ae41bc7218ad306be0be419e86f10df21bcc9d792cd0086264437682372bfe1fcc0d185a700d10cf601b8367013e292c52185ad19e6529c19e8b728b5b390c01b8367013e292c17683cb06be41bc56982f92cba28fc074846f0e4616b47c185031492316c6e7816f0c3f1d34490878b0c32311c14f81350ebe3e344368cbe8b5b1c8c721803706ce027c52582ed07960d7c8378ad305f2) (ReplayFast.packedGroup 6 0x2e1441386890f2e26d43fe87db0fd60c4442e8b5b097e11e49848e1d0532127a3c0c78115011ed617e8a41148a3c5450d8a3b191227643fe84c50bba32144478905261202a47ff80c481f3028407c89490f6a07cc3db8a611586292c6da8aba83e725243b3884b1c962cf40f98d6b1d811ede05087b512921edc53e8a4f14fe36d451c47c989fe4f123dbc0a10f6a000c07c8949006e1c8c7258ef31aa61edc52b8db114b11ede0e18d791b5a2dfc1a247b5814203e4264c7670f421d1c0f9c84b226a352447341c3a29e11f207cc4f701f207cc07c84f71de64b1407c84f703862a04531904f14fd070e05087b509921ddc07c800309ee03ac0e147358f1a19bca5241c383861c546bc86b9276e3a54a5341c39de61cd43fd914f1af22e146d68345205e4edc4b7844103861f6c99c80d30d2a21723dac0f909ee3bcc96280f909ee353c39acd7915ba4eda07cc4f71de6028407c8a8714c22b2453a894d15763d544a4873481f3212c07c877705d11e0e6bc8e61068903e600189491aa603e452b8e0b14b503e66a980370d8635e483f902f0f1a26fc78580f90f0329f4531801f147103e61b686c31af22e148a787810ff636b48178b41137e1a243998a6b151a3e8407c478186da1ff41848a6f14ca29ac4a993bb0f2e13147d08caf0fd64c24677851a8dc3420452045438dc2294452b8a5b146a131434486ff0a4717748a244f79c960282264c949006d11ae3bb884b05d31c1c47a8d0482f7183421140eb92920282058c36d14c1028605880eb0ffe02840bd846b05d25ac4a59826309ee021c48a84c92b09138607184e085d305ec05080eb0162098c17444f78a8600cc3c084cb2b0911ae0bd80a1016203ac235876d113d11ae23582e887e32b245619051166d0ba65668a830fca4e820bdc0eb016202840bd82e91f8a1c5ca5042e98eda3b6c384865b0f6a53742658535298d05ee07580b102f6028477993a103e729845648ac3209e29d20bdc5eb1db61c2427386eb2a8a13f4046969501ce1e0c5b78b1d034a0822050c0b101d605ec3b683f1014213dc97a81f324f623543e441f383e6594c8c184030996148c091934482f71edc05880eb02f6098c4318acd259e2b145178abf0df6499c4138201083e0ba427048638f6e02c4075817b0006098c2768acd062a0cec1d392cf158a28bc55f86fb104a18f431f8b37222e492c64d807d0e9a220447b93ca8f6f02c4075817b0006098c27686b10b8a2b345418ac5157e291c11c833b20da27648a78bf70d6621bc4bf889d008245bc50a80c1166e0c1c06e80f68f37209431e863f166e0c14641906d1c7d098e38496fe82f705ec131879b14c22b2456190f314951e6e13182ffa59e4d2a131c0eb0162196c26591830f3505ee07585eb01620ffc3cd817b159a4b3c1318a81149e29fc64c8a2084c74b3c5ef8a5c82f70ffc38b898303ea33d4a608b75078e50dc4318b8705fe5174008826302f6174c28491a11bc21b023cdc70909ce1b6c75f8e388937046424d41f38eda1c5c6c281f28d630ffca6744f78eda3a3c3a38b1d125254fc5ab43f181621db405080eb0e1257f4a6e84cb230607cc4d680a486ef25fc50c434b943e25fc50242cf82d60b3a1a3c0b9068e1edc27f43478172338cb2242e981c65a54710835c8173139cb8640b1950602c41bb8dbe81632adc5418acd01d602c429080b90fca2e1453887230ca6209c3c682e9157e1a1c1a38a3d0d0e209c3cd89730ffe30c43f588d318be429c3fe8a470622217c25f916d0d5a442c0e987610a7604ac6c18ea922dd0d1e5388add14b90ba62738cdb010e32a452e40b9816203ac0018521017218f41a340b9817202c40018ab701d613b4412863f104e107c8ae9349085e07dc3ed8a47117a23cc1748abf0d0e2ea48a487fd1f52335413842e989ce0d2cb8640b9956e25cc05880eb09da1e341f882e9147a1ac455f879b0fd61f6c3c588a7017245bc4bf8a2f1b720e34523837383be0dca05cc8f3147a000c55b89730ca604ac43f8a2f040a13dc9848611097e16e405c885c89ef2adc4b984f70a3603a44d081951a7921fe439823912fe010450a91f309ef2adc34389732c6e146c801841f03ee13dc3fe8a25148d1ac607580b10f1a0fc455b87230d86094c36d813f148e28bc0ef8eec87e31bc45cd8ad085d329749a48ab701d617ac3ff8a3d07e22afc35882e9145d11fe23f8d0b08f51ac6842820b019e2e9c9b084d50c62174a1f8c0b10e461b0c129813f0932291a174ca5d26920e9c11c86db157e1e6c34390030fd601f446e88d105d211e48238c7707e118b641c849e84e3070410940b181d602c41388acc8b1f27b4482452195a21b6cac64271950629c468a92cf09ce1e345388f9b0c62591436d8087019e28bc6548381165e2972058cacd01d602c429082711506291c2e28ad1259e353c55b8abf0202499c5ef88271f6a41b411c909f086238fa138c0eb016214841d392cf15a2353c5418ac5156e291c55f88251f6a45b43e187390e6e41b413845218db6498c5418a471c8a0402128c68b08450406ac68ac5156e28bc3aa868903be3ed46a686ad0f7e030c43f40b187fe02c43a7810081632adc5628689150603ac0588ad10c5a4b3c55f8bdf14ba07dc22c845b0e6e326c27f80110a4213542cf858e816303ac27382510162)) (q (ReplayFast.packedGroup 6 0x18ac2ff853b0a5614a4209800c8367000c05085ad0366135a2d6c03103e61ddc0508f550e0e34140e98525096e16dc301860504ea207452a959b147d165e2ec8aaa8a7f176437644d794f61df452a41f383e6028455885d915762b24344803100061814371812b0ffa16dc2dc84bf09ae292c4e8831d060238c43798a611ae22b0a26bc0a915622a1c2ec91010c0a0c5429f8de5197617e426b86588a7f0c540548abb15622a1c319859715861bcc29f82d107060db43ce8a188a7f02cc54b897b057a03bc29f8a330306064450c839928b5165e0548abb150e16b471882d1057a165a2d6c6db152d0af60c781390772120423d8905057a1e2a2cbc97b0a7e064406280871cfe223a29fc6890cc60084281c75518d21aaa18ec7c30d123ed43fe83070f7e16ec18e925c89bf14fc2d2921e83ef0c543ff83a703ee107c26f44f78eaa31a458f44e18d1219d226bc5290b2e031444a890a899316e4235cf330bf507ce001846b014224bc0f98a7b150229f413a8dfb0bb21b8c32c92771e2107ce00180a108d620948a78bd309922a9c55a86050bb21e540f985b88993000c050846b0992265c55544c9814224bc4128cfb13b21e544828dfb0822132455444118c0a1764371841089930284412892f13b22f6c414841f0f1a258c52a88df099207dc26b886f147d137e801853f08f512d67498aaa88d7028400186350c7a18fc53d8aab154e11ac5548f050de61bf45ef8b3716e62cd4369906d0402070420f8e3f06ba07dc270446b800618d40508aab14f600c42358bdf14aa34544138a69083e021c115875f1aee0394903446b8c6a2a9c3448a7b0c7e18f43c688230f2e26d43a687db111e241447b84b514aa31dc23544b5954e29ec26484d7096a0e042d6897f144d135e05c935c89932a9c38089590efe289a25ac12b0d12258c14c95bd14d2127c1e786112c7e2832235c6c312c60db434487fd1a06195c4c584bf0a5612d426f85dd0dfe3e8465790d1261256f47ff87a28697021c1158ca91e121b9c2e791df0e4100c6050885900620d2c1aa878d159a1f4455643558eda205459e81530e8e1d141538b1100d10d2e0508acd155a09a455b428f8eda1d1c3a289ad253a3d4a00dc01d0032006c874894a83e717ec7448f1c820330244a540d781ae1e2a018cacd0062270c08041159b32000a080c0a1155903ae2ec8a7a80632a0c01880a1159a2ab43f2840a8063028442c80eb230200c40808003102e460c2ae891f2bfa24841aa41018142216407591810c06015c0018acd20e22ab2075c0a110b22b3407580f90b8a04545568a4703e6180c55b8a8312e62b140808753047245444fb897f142a52ec2ed41f381424984075c0a10e9e35d408a84cf01d5045608a926283371b6c9ae4115956e2b1434486db2b3103e61ff881681d702841ff8502814303ac08a80a103e62aec4a48a4b150e03e427b8a7520a20f3433494f512fe28ca08ac0a101d607cc4a4846b09ee0a3c05080f901d604542ee846b09ee000c2f081f312921d9c391884b229e13248368bf70fd623040cd85c50696109c0e2434b97aa178453586f30d0e0d2c3fe81df02c334cc0b0419b8ca628dc51d9331084e17142d5878d0336135a08ac0a101d607cc4a4846b1c960454147ca7d14fe298c6cf8a38822b0284075846b1c9607cc4a487230006453c264906d17ee3f1c3f588c10e6a109c0e285c50229071618183cd051e315a08ac8c116622904a4b812b20061ff45ad81c5093e04541db47359292212c5358a37226a3ed4095828a89934c7c5368a43137e209c15f942282631f6c3f58fb50de60254163909b026202f2235c0a1099203ae23580a11c962b2407590510ec611ac05087351c9629d454380eb13e918b626084b90c591cd623580a115922aec27b89490d1241443fe4641860e1efc32047338e9e267435481290f7d11de0ef86891c160c1418387c30d5a218c3df446b8e66028423b8e4b08d629fc540868f10fd1cce050884b08ee1ddc00180f908d6392c075879b0bba1cd444f8d150e651e6e3cd889f8de24b5c318889f084e34543c694a728e61fc244fca6d0df21bec5328a1f0b5619bc2f5897f2cd258e23cdcb3125ae1ccc2138d15294e1cd42e2830318be330476a85f520111cce19d8a6f14da28dc9db8b351906107c100879b09c20d7223bc0a10e66353c27b847710ff2524ad2447789ee000c39980f9014203ac23b91750dc2568c43f85e111021bcc56d8a0e91032b6c508487f9a9e317c5988a6f14d603ec53644779a9e21fc2ea85e1110211dc5228c5f14dd11de3c78c9b104e345426a841f140a038c23b4881a076290a43fcd4f0ffa2f0c440887f148a0c0c537487f8f1e2cd4998887f25b9220655e945717862acc98f829914d903ee3c786f30ffa3ed43e1886310de0c1c64180fb11723f6c589487fa29e21bc43f89b5258121fe4ec886f90c604ac3e1849e90c71844821428b8c062c7465185b7051612fc21147b58e9e267435586a9025203c23c0c6f319351cce07c80a11c96000c07587812e02194c43187b5156a29ac52092dd1a2a0f341818c5f0e660eca3dac86f1a2a51d4344879718be1ed2437d59d14dd218e4bf85c5241a218c5358a41141e0f3461b486390c6109c413878d1ff1218e51b8a651f3228123dbc59919690a668a7812b214e) (ReplayFast.packedGroup 6 0x6240fb8ac2801f000c08387230142003c53d827501d601de31a9277133e044c2db85f9125e2fdc2578dae801f079c050800f070201dc2a492ca80ef000c083872300ee01ee8c686050c6a49dc25e40778142079c00783810706289c4bf8a0c801f079c08380310142003ca30935d0a920e340718c3d01265c046dc90c325d656d40e791770aa9003e00181070e46453c1298031020e1d9c03b800f00f63f143898e15031b4a74b6c407b820e00c43b383ff00f6180c052c18d0b7101de00180a10062041c3b38b31229e2a9c09580a514d2237c4148d15214e2e1412585b715ca12fc75d8aa90d0e41b403b424b8c0618442fa881d079611e41db8b8f1f9102960f38031020e1d9c1ff807b0c0616e40598333213a0e2c04e80a48493227406c41e78492041c0f38003006202841258a87156229840ea8a4b0c0a16dc25b8f531372074c3898715138a0a3c1e5846a8497092400181070e460284125895714f609d452780eb147218d457f830119f249dc3fe84c9133e1a4c3488c8c8497092408381e7000600c43b387230142092c9ae83d11f0610d4389842d0602176455492c304fa289a125d14f0496094e31a8605133e4634209424b806e295451f842d06022cac41387fd0d96070a124c031020e079c5e88ad500061d9c39180a104a62a1c5588a6103aa28cc30285b7220212dc7a98d051372074c56186f10e26082c54b824b049213c427c82e50db2111432c42538006028429d825314f609d453183ff20e114ee0018031020e079c5e880a1074e388c7e28707105218d4a944253820e079c01887670142094c9ae95b52296013c0524253820e000c39180a1229e094c52a86350c0a12f6209899e84a7000c018810703ce2f4456a80a11662453c3b3842d21322e145348a2704a601ec8ac91791552180c1a2912f0df641b42db87fb061a51e421cc7eb095a217a0f3c0030062041c05087ff0872079c71184bd15622aec53086050612435c3fe8a970d0e3aec56144c787a20db407544bd897a131c5b18a7a898f0db48c68a54897b1c8c292863514f62a9c52a8309097910e601b87230a7625ec5438ab1157629840ea8a4b2386181421c8301018602ec44b85b701e20f7c26389f9093e26dc355453b8a4a00dc391863514f62a9c52a8a3f060212f621687fd0d0e070a0f3c0030142079c7798a7516c629a20f3c031020e1d9c05083ff00f6180c25e853b150e2ac40ea8cbb0b722864059909d251202741e38ff1028e079c315453b897a000c0508525a6be265c4a044bd8062041c3b3807b0c060ffc001872301421ffc25e897b150e2ac455d8a6103aa18cc31b836d0b6e16e486b8253098e02cc561909d06660af40e984bb13f2400c69e87af032202741cc8a18897b00c4083876700f6180c18a8003014218d431e863f12c629ec5538a5506da10b41298aa90de61a1c0b787eb0fb6195c3fe88b31136262c0d984bf0bc245b435680d9221640c4897446b8fa62cf2222c5790c9909ae4e886870de6427c7da8db10fb609ac43e43d18bb229521e7c18f07a211ea149c7a313f212ea135c1e11a6602f2102ca7d149e298ca4f8a7e83e708140eb8cae836732544c541138c2e1b22083c03103e61ddc05081b3020e1754a30935d03aa165c2a480e3086a17645138f0515521bec41286311b76326a083c1b3000600c40f987770142041c0898a8715922ac43028a750b7216dc88080b3096e3414561868f166e317c8288311061e5614a4e8a330df6492c1358cbb0bf2182c06285291ed109ae51991010c0a25ec19d863300661f6c3a68a1910ba242c0c88243097a0ee2089c107000600c40f987770142044c30285b70dee1b4a089c0a1020e29a453d800303e606cc01886d31a2a1c1c3c68c6d0dcd041e13582931586000c0508ab10c0a2b24543897b03660e9c01881f30eee2cdc2dc85b7220202cc25b8113149647dc18283930b8a18cc75b8a1906762744083841f088a458c94f82ba820f11ec23c8183020d0e4e2fc84c90a5602f4451410792f618cc0838a3305ce0b9443e410781c61c542bd8393020e1b02089c6050b7202cc8808ac912f60e9c19d86b107fe52f484e8a33054a0e3437d81131432492c2fd85ff0312300c31982e7088a3df2149c00304d602845588605006207cc3bb853a84d70e9c00183cf04d60a4c5408abd0827181431a815d229e228426442938c0a18d46cc8825125e29fc3ca914f0fd6470c450846a84d70f3c0d9800303e602845558f0515521a3c0508a7b12c62cd48a78bf720da107c3ed87eb082628fc59b886304d602f428d852b0e6e0a4c39f441381420e9c19d80310eee0c54358807b187a289c3018a0d166e1bec2dc80b71ef622221e7c1b3006207cc3bb80a11eaa1c1c68284130a4a12dc2dd8b0b079e107c24143cf904e1e341e74413800618d40d9803103e61ddc3838d0516c6209420f878d1d46216a0d9c03103e61ddc05081b326ba075421a853e8367000c01881f30eee02840d9841315922ac45308a750c0a0c2459b8ac30a771bdc2db44139de618ec5b18a7b14aa29a41b683090f0506ce00180a103662b245408aab2132296a0d9c1f3000600c43bb869b014206cc4bd8a87156229842d6860506da340c56185b70b721a3c59b84b70166195c1808a4b07fe01ec1f7909d054a051c51981d30226))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ff4346868b1cca04ac04a84232385004e0078051013e004c492823b2ce60c0c08394d68027004c028800f013e171400181f70052089c6a99083083e1ff41258a7d14ae2acc5358b031daa315c24d8cc084971a1c55f4227908225a20fbc01300a2353c983800f0026353c028809f030e06463fe802386022972009c00f00460644b3980511aa619b4947809f108219143958013244e13bc233964506f217b43fe8b15079a244c50a419190820d0433641558c66115a02ec3a308c50146007805100ba01eca30859d26b901ee2ea800f1082420c912822700261194906859f1f590176028800f00f60644a30935d00ba260c0fb876d02aa097202ec051001e01ec0c880eb07a20db49ae94610baa017412595b508422cbc067825304bb1764a9442538732010c0878183010e467c23d424b80ba003c028807b0322518401483ff00da59f422f8497228e021c0089247163214cc3dd87c10b624a2438d853080bb003c03d819100a20f44075935d0f66017478495b5040218920c8c841014101ee028800f00f6103ca30935d03ee06442ec812483230144007840f032107de32d84cb1b0615c203dc0510baa01ec1e881f700a2175403d819083ef56d418481f18bb239945534191a8c21764556856b001d01ee0078841129219ac32290830e56004c95a878500f60ad415981b108ce4474695958706f1063e1c580ca831b20cc007415587fe24c2098c7b30ee205643a38f0721e20632092caab14aa2aa48278a6880a3049402885b70b7212dc0598087223656a4ac24125801e014420780030c06494c0c8405183ee063c028800f026207c42dc80b31aa2204c092880f101a1dd43b98333066e559c1c5913f065e05520fbc00f026200a455b81f7001e04c401481f11506003c0148a5d001e00a41258a71293e2afa125c00f21ae00a43d9824a82eb16dc25f85b9166204ac3fe83090366228c47e8f3302e9092e5388a930c4a080478441f7801e04c40148ab7001e04c40f883ff00ba16e4059909d03a607dc4af84ba83ef00a455f41f18262003c0288029000606463028aac80bb0ffc036967d08be125c8a3801100ba1dcc498405d87fe435404381cb00ba491a098c051001e04c40c78511156e2b1454180030d121ff4598831500fe29c48538311155a181488083b10a5614a442f87eb04de1ce43c98833157d063e00783ff08ba10a41a84131801e064441f80f9026229ac53e8a5706121ff46a786250f5234b410085cb255d04c60078191107e03e48cd86030262296c53790d706122a443fe8b771a9d04c6028800f0d1220fc8cd8603062a04c45278add14c504c6007800321ae1a2441f81310ffa07c4853812b0b6e3ddc18483110eaa12fc52a85450a5a217c0c7899283e3000c7bb86890ffa0c442db84bf061e217448483b10a520c2452a812b21ae104431883b9106a063c3c685b28263435c344895314d2293409885b881f3466c1ff80f9133a4afc0a382a48323064455b41e783120d0a0c8c05100060c545568a8312e62b1452e86050d12470c86b81319a06195c3fe812b0b6e06cc25f890910c20ee444994fc80a3003c4208051014335bc313906880a3003c335874f1292210495a807b2ce6028412e8051156d041e12e866d0f7a23ea028c78d00062cc48538ac50d1216cc3fe959900a2184418888310b72151435580b3142a074c95640a192922adc007894910824ad403d9673158a253452e407b8cd621041ff8819163a0aa486d83c708c2048a018caff0321003e00781e70062041c3b380a100f64d742a48ebb000a56d40f887130a1a04c20f8c54901d603be8ba8bc30bb228fc5538a2706e62aa203dc00f0142079c0018031020e1d9c03d8ab10c0a16dc25b80ef0d6e3d4c3898715135a4a5c258828f27121f4c0f88e2481df2ac45258eb7143218142db91c30176218c543910112f62aec09589e3097e315c53a80ef032316dc25f8fb5191a1322077ca4b156217148e180bb12f618cc06a897f158603bc519407b8006041c391807b02bb181403b407b820e1ffc05080310ece000c0f3800f00f6258c53d8a3f229e218c0ae8aff0b6e12dc35b8d050e261c545548a8b144e2fdc8368fa10972266a0aec10700620284301815d105204c446f415d8c0602840078a3f14f6000c08380310bea04c453488df198104c65ab89790ece100c8c180872a32306c85f87d3102101ee391813100f609d403b407b8e4601ea098c96314f628fc553914f1f6a218c0988aff0b7216dc3df89e3097e025462b885d2842228c0c884c8826328fc53d8131084e33042fa8bd2826317140958a3f10c629ec8a78963067629a40c8892f105207dc5548bf702ba146c09881e1202616d45fc41f7904a24bc39186c3027e506c75d8a8a832304ac51f88631f6a29ec8a789630c7a0354554906d1f8e1fac163849e81ab1e84397400f83ce003c54380d505a20e0c1bb40d58006003c0508ab10c0a075401881070ece16dc25b96d90006003c0508ab10c0a075454385b7238625ec18a81070e4600c455d94ad1ca212fc06a8a75214e06442fc85fb0cb2159c29780a71f65064630285b7097e394486b9101238625ec3198ebb057a2b0c34387fd107202a444789051fcd0356050800f03aa000c5588a87157639448e180b312f6079c08383ff06660e3450c80d50322) (ReplayFast.packedGroup 6 0x9de00182758c0a41c2137ccc31425096e80b92fa84a729ac6228a6483ef295c51a8a032c1229420dec8830d5106c62ee8a928327003c22784fe830f4ea406f41538bba1b6c5494023801e25f4011411782b6221c7ce411386120464069944a820f1f6c3f5885d0a36183457f4023801e040c011405180a2297203dca0114362f2451d406d8a4256da011c023156d00f67e18c851521008e0118ac50d1200f400783892a7a1ff202bc94d14e9008e55b8a5d158a008c52383011c162ada011c68900462b745384023801e213c0118bb880a3291c6da8abe807b003c5238ac5007a180c705953d0722333c50a403d801e213c3448e0b2a7a0c0c1c78a712b1a28bc1fc81df27ba206a018c7fb0602235c35440238c4e09da009c97d001f008c009800f006233fc929815300a201b2011c013001e00c467f925302a620fc01185d5163a0ac4395835b12e100c601e80230baa004c0078057124a1db40c9946126ba152407180310b0e138c66f81cf03961d2c4ae8f5280af003c01e802300ae51849ae883301c6248c3214057807a01ec011403d80a200dc0118013001e027c01e8d5300ae03ac1e895b5020e045c2ec83cd08422aa4192892d18be02ec4454107a6ba51842ea818709ce1c2476d86eb0f7a33943a091d080af00f40098051001e2104a5f8d6b04ea00f402b800f1082420c39581b11a55015e0288013001e210402b403d80a2008c2ea8013001e027c083946126ba044c0c3876d05da06dc0438c13217e2354498967d0b624a9429a8401080603849a2855117fa03342e99615081a00f20c3c3d10602165c2ec811f966e2aa2089c00f0046175400984e7086a1c2476d86eb16de1ef4672840324f9041e009800f1082246a035c4c915fe3232011c00f00a2027c0838023005207dc0358a4f14fe03be8798a8080d7008c0fb8013001e33fc929815300a201ac329806d8c56061c6b5406b801e008c014806b00da03bc59b8a5a81df008c007801324a6180c67f83cb0eee014404f8f71138901b60078051013e0c046a98e4b14a901ae0078013004633fc92986030eee041c5548b1d05623b82011ca8300a2003c04f85c501de194c009800300463adc30285b7096e01ac036876d1ea61adc0e98c5706460f2c59e8b570226365c50280e30aa618ac0a3814d09b251f43a389ad0a1e2542089c45d04b6365472b406d8046041c98a406b801e014404f80230b8a03bc00980030c0a16dc25b810716be094c7a981d306460f7c1e58c570eda01ac39191c3017644044e8882114ba2afc5388ef105da044c6cd8ae30aca01b40084113888a044c32e86590ada047a011c051001e027c077810700060c041818eb70c0a16dc25b802314ba003c0098a71158a285422e876d1ea60bb435b825b1e02302a011c00f00a2027c07780030b8a041c8e1831b22022cc43028eb7060a0c1c18187fb0726008c3188723157e29c450a90b10c861e34abc8a930da20aec570402380a2003c011809e81df041c028800f013e171400980ef14f629fc420891b297e298c1e583030ffa2cdc7ea8a8103a609ea077caad001e09bc492800f0006014404f88410026246cb398303297e0f2c2e290490ffa218c5988323064a06f405d80ef083e420a137c26f155909d63b683552ae21ee41538d1a84df003c0018013108252fc1e5891b00a2354c04f85c520921ff44318323064a06f40e980bb04de09d413dc76d1ea63bdc293427580a2003c04f85c50202004c42094bf0796000c48d8d532ce656fc077426f8026003c42094bf0796014448d8d53013e171419181bd0202000c08387230d1e59cc52c842101dd041e009800f0632003c41981068327004c028800f0eda1ecc0c985050ee23d7c94e4107820e2a0a12ec6372bde1972083c00f0006014404f85c5020e18142db84b70326094e52e91c301760634562419380260144007876d0f6627cc7a9418d860244043028eb716623a74681885f10ba226445180d9190e0f5c0a5c1550991041e0838aac822f004c028800f0eda1ecc3b88edb253a341c14741078026003c42094bf020e494c3bb882e820f003c42080131236014402bd4bf1ad6041c0d882d716de015c0a5865e81df0ed408b83b308f611e40ca82b9114e22e44168e9d038900c6b5b904d0ba5004e009800f00a2064c01880eb0a9220cc0774031832600c40fb8a828063003c001801300a206345988193013e00c45538ab30c0a440455b802909a22ad46a7863118be0e4c59b4031802601442e2818d0326003c04f8003006207de288800e8063218c5688aad0c0a470c8808aff0b6e03c462b8227006202540fb40318c0a16dc25f812b10c62cc405e8031114623f43198f6e844f218c18e41f790c607dc7da86410ff906360c6819380a2004c2e2800f013e064c11385d528c24d741e883010bb22a9c3fe868715521ecc27383492d6d092e3ed823ba42e1b143fe42278052027c00185c515062adc0c881f78ff604ac04a8fb50d1607c62119023064d064e0078051013e004c0f883d10602064ca6b41f1801e000c028809f0026064c6a787fd03ee061c6a9419380a2004c007809f03260f4418081f08327003c00180510026027c0fb883f04f61ea4696818705de3e3cb318d53073a27940c98e0f0ffa4abc2e385d11eca259430285d683ef008c3fe8b15156e)) (q (ReplayFast.packedGroup 6 0x2aec5648a4b068228ca08fc03122ea003c31a8d1323863fb4a5194a7124e0d047e1404b832200f4007884d014200c45538a55147e0c047058aab0ece36ac02540a1804602840078389001e44340b38e49099d03ee04f94b48143003c011884d01421ddc07880310a2252d408f802301421444094800f109a1ddc0788003006203ec0914129801e21340188b3d226a51ec4ba412387e245549db8d12823f008c050800f109a047c8998355226a064c3d2860310d60bba08fc02301422aac007884d0eee03c4a10811f01f71ddc007884d05d103c66d5800e8143003c011884d0062144405080f107f2111c4ca82a9216a000c6c7893926ca129c17b82871b4a4814940812310760adc3a787e117f603ec5258275147d03ee07d8275287103ee5538a2719ae2aa2078c0230a2200c4a5a80030142008c288803101e22aec5588ac9146638c41a040f18006028419d80f1154e2aaca108e0a81e300c4007846f22aa18d45358a1f14de1a24412900f0f2e1e543938b6311c6058c30040a18046003c49d80230a2200c400194b50097012c55d8ab1146629d40ea86051f6a16dc4318aff1d021efa025c72326424554ada815c8063008c02580310e2a1ddc13e404b855e003a018c031004600f4007884d009607f40f080a115622aec54b935d1e56000a050c031001e012c05080fb124e03c485a80031a2604a2078c00f124e000c68980f083c325fc2b040fb8062008c01e81e1000603ec5588abb03ef1b8c54b40fb80460284018804b00060784007872326ba03ec85a815d02532a9c55494211b6103ee0ae80f1954e09ec51f404b80620284011803d001e11bc3ff946101f607846a7804b0e9e267409480f115922ac44bd8a4b15762864561837d01821bcc5a981f70f860c9462f833c81e303c4001404b801e0be438c884d176225d402596fb103659a416f893e81e3008c07d81e1001e0be438c884d176225d4276803128c202846a780310046003c078838f0632407420f8b632b3d03c611c8037042e1b841a486f3155229640788a10842f353c00787fd2a8e354c16c81f7132e28fa0fbc3070f69078600782f90e3221345d88b5481f7008c01e81e101f6000a0c9c767001e1e9c9808ef92cd903ee01880fb147e265c52040fba8c20d244cb8a8b16163212018c0230062003c0d481fd073617b43eb8b331c5100c6011800f0e6200f401881e0807b00bc0074031800600c40c980a100460c74007884d05f20e3c07b8731241a113c01e80110c96168c81084910cc21a0201ec00f05e6003c1c787312b46353c5e1803d15662ad45208c8318be08048bd8a6a807b003c39882f9007a07dc095800f1f6a317c14580fb056e29b20fbca3b14862c8464181d3040206aa018c0a10046003c398831d2b46353c90682170ffa1d3caa3803103ed085e00787fd2a8e354c15b8603194616dc2628f3683c3292ca568c9d143103de0d084510951028636d80a081e3030461f86170c3616ec1b281e101e2005c06980f68217354c70540a18216003c01182f90e1e085c050847504b607f411f82311aa61e3400182a314962aec56495f114c10a8e15182b1954e295c5d28a6a8547382c158425ba6ba003c17c870f042e0284001825b154e283c75b8a4084b7096c1518a3f0dc628ea151cc7714aa3adc501410b8046003c398810b05f21c3c10b803708ea0a8c55d8a57141e29047258a6b086e008c007873101731c3c05c8b8a8547008c085800f05f21c3c3988217014208e415180028217003c0fe839b02150a8e90682a2856b123c25340b986ca080405c42a384b60a8c15a8a3b18ee294215ac6ff098a150c6818c89166216dc63b86110e590a8e52d8c771489096e344803c842f0e3c4bf8047185902e60e982a28143003c42687a10ece4d6a04cc087056a02e2011c00f013206442048023042e25f44d88627108602841168ec50c8a1cac6958581012e447204cc191001e008c42182170e9218ac0a8840905ae478404c41918046096c007819105a6210c16b8abf158a3c5c59b9493089a0fd20c8c34b001e008c421825b0322524c78b434b801e008c474819086932a9c75b8a0e8683176423b419184b6064218ec103001d0646011831d1a9e064404f431d801e210c16bcd4b1a6206dcb2f427b94aa36d4554425b804611d400741ed93a20c72011cacd001e07b4011825b2d5a2ffa035ccc9010d008e00181ed0046003c55686350c0a09ec562806b05ae4c8c1fc907080d718142ec8635148e25cc52e8cf9060249dc6818e9d00d50cbe85a8a688633003c1c783f9088e26541548d8f178e520c5f2828685df28346678a3e85db58b446142d79a8a209215ec07700050ace385827c83db003c12d8ab705660af45ff81ed03a62b143448caf05ae2a4a15ec00f04b60acc15e82e5a16a4c8a15ec25b12fe0ace12d82e50566008c15e8aac8567096c15982e58046285455682a7148d0b5e244809318da0b1a158cd13155507b612d800f17fe1024ab3877328b20ac404e808703da1d2c2a99392858f0b6c78080928563003c158825a857b003c1c489bd091a000c8c7890c8573021c1a582b5839a401a159c00f05633d845ff42a9801e111c82e42a78182470c00142a59b622842147c43708822ba213dc72300462ab42ec815c84b709ec011825a84f7008c00783f9155a) (ReplayFast.packedGroup 6 0x453c8888af88073003c5258a0102420cec2f585ab14861b84a4b8a411492040c11c865100720d7c2e2885105f2583c07b93a4807317843fe909f29c63fdc43481dd096e147c28a803909aa2e9cb238e3f274e3cec41441dd8d5a45b414e87e88243003c5208a4314921b84a718ff7292e252c0139073177a12ec4028827104a1b44311829b1269040e0078a010bc2525c52486e10ffa290c84f8a411fee252c0c38a1b10d231ac24f8af911de42f40f9810306864fcc3df41038ab616da00ac00f002a040c0ee81e1024217740c88e47152a2a344ad8a2303bf1c040ef8fb51f76333483d8d4d093e1efc789412183ba0784081801501d2064472382fd040e03b41158a6b0242085a115c1dd03c200540c881031c8e0bf410380ed045603a410b422b8322391c7078121198e299473392bb2c15081e0078ab9152a58847da800f14624b546ce8b83164232cc8008fd50a9a0a7c21141dd802a07740078a49129600540fec0e902f5040e0078015020617740c880a11529040e081801501d2081c0fe896702f507f600a8103040e03a40fe897f042f000c0ffc10104c907f60fe81fe840f003c563957f040e25fc63b8a5e840f003c55c9077146211dc00141e183c217120ffc02705fa3b5caaa8f1e83fb009c40283e3177a180c0248a81103e28820f0c037007a0dea0eec5dd14760646ac3870d0217351c6ff407b8c1e333a00ac00f00f6042c75d920d002a04a655c8163141d00560858ebb241a01ec00a812902c6250c0bdc2650005058e0608feb000504a600787a114be285c6618e5f1461042e03d80150142003c52f957f18ed01ee00786531492290450085e102061e8475d8a3b1162397c51d84c50dfe28042f0894b143601ec7ff84d5120e1bbc1008d2703ba4c2428d4103801e2924050c02704e50056b80920d01425c040818ddb0242003c00a8a6b01da2ae200ac10b01da287c502801514c904863d08ddb2aa6021c0ff822b288d042e0079525142d040e007970101a2283c07cc0c12c46000a068c0d1004e03e450986d5141103e6013837d100a0fa40098bbc81a3003c50b96211f250286b80920d148228ec37f80a11bb61e8403d84d52e1902860078a411492009c78a8c4480af0fdc15a4013818216ec3508012807b214417c838f01ee193a018c2f90e1e30ba009c7fd10d20c1418387be801f003c009803c80473064682400f801e00f44a48022801f008c007803d0206000c018800f00ae0344050802f1465034602b800f005e2aea02bc03100ae03445148a2d2be2286a068c057067600dc01e80a114822ad4aa380d11c9629aa06bc48f0022068425240d192ce00f47a18ab301a203e454685dd0ffa1a5c34a843702c6218c74084c1172a0164736857f093e081c06b885c81f317c407c40d192ce003c01e865308de000450740a1807a392c01e805701a20cec01b8d5301422914537810b0baa4a1407c94d68217077c7da8c5f02563a04128832681f3003c0d4884f009216ac3869037163a0bcc79740d1807a034472580a081a309bc52240a18676042a02bc03d0062003c02b81a901a2028450e40d1807a003c02b81a9006203440508a5681a300f4725803d001e015c0d4803101a2028452d40d180ae00f400780d101f2382c2ee8d530606299407dc3910a6d03e600781a9146a0e442ee87d7009228ea068c70108ee003c0d48031146a02861c887d700923a8202bc03d0062003c0508a29145a287450d86890ffa599c2238995006227fc02280571e4102860188187007a392c0508ab5148a29bc7d38a12814300f472580a11402283c00f8a04814300f47258031030e194c007846f0142259c5208a6b00030c0c06085e1199e18443068e9d0b763a0419388870fbe22a47de800101a2065c2ef40a18062061c2f0803d0d121c04007884f09c2006c0508a371c16429c18887330a8a180c40a40a18e0211da02bc5ab0bc2030400783f9109e333c30182b705e626742dd864b034e048425b9365094e00443f085890a31012e9b284fe807b008c01e800f0046012cb1e800f0142012c091802301f22554001846f01f62aec5308057159103ee07d811f025218d467c8e2712a6059a094caab129a29a2091d46100e64d7207cc00f12aa213407c40fb94aa296c1e88a570c6a18146898e5124ee1e544da8905082103c657f87be8097003c0c8884d00961ddc07880030252028401880fb26ba0f447c18597007a10d40ea8123144e3d0c55440fb801e0644426804b0eee03c401880fb032200f40bd4193a54229ba0bdc19302f606440258129001e21343bb80f10142354c00180310246341425b8a6114662b240b18a74832705ec0078191109a012c3bb80f1000604a4050803108de18d48aa8e270202059a0bdc191009604a4007884d0eee03c40508d53000600c45138a55147e2aac5348b371552341425b81639a063a742dd85b71d0205ea08fc2b11575012e001804b0bb2047c0258191007a00c40c98e3102c6181475d91908327012c0c8803d014200c4002815d0202003c23781678c6a20943ca892f16c618148e190c50bf617e493b8d03014e14ac64b411f809617640508037032200f4025811f0e4600c48ba87ff1786059c55d8a61149628cc561830110c604ac66b917113f1059e0c8803d0096047c391815c823f00c48ba811f02c7))) (q (q (ReplayFast.packedGroup 6 0x5600a80370b8a0244520837b06fa39f450740a39cfa5182048c013002a171401b809106f60df405180150026171401b809106f61e1c1be8103024225fc15241218c320c5c7ba41039cfa2832051c00f1cfa285a048c00f0b8a11bc5248a3f0c32040c401402d800600a40164015801e004c090801512ce2ae46d38aa70bb230e46668a7d100e2ef440183e90e4600bc63385471576028c0014015801e004c0908091002a17640758049155d005600780130122048400a800300520efcabf87fd060207b40a28a5e802b004c0488121025207c47dd801516be00940b086f31552425453f41f1801e25dc5678ac1155e2a14836915104d504a60098091024204a449b92588253004c09084ed02521b6c1094129801e1c3418096ff14bd0246009812109da024407885d9155200bc00786870de617644b18aaf28c207540ef8a271cfa3eec666909f07a25b2c57c40f1825200a46a787fd000600a400a800f15822abc56386f30c0a3ed43e1886301e216da094c00f08de04a47dd8ccd002a2d7c01281610de62aa49828ac3188e441493b8ed9203200840608c430cc500560078ccd1f761fec1828307002a1efc37993050b6d04a60078ac11b62003c5678aaf18b61bcc1818301025229cc52f8723216a085c50b4091801e004c09080910bb21b6c557896303be289a0f6c00f0606508453991c3004e0c6c40240258d1a0092048c09103da1c3488741ed80262d7c09084ed04263aec01381df03d90096345802503e1084e0078b5f155e41dc51892d51f6a34bc19187fd19963534061868b1ca226dc457829708450246009812106060c041828307042602447dd8ccd0f7e16dcb8093688123003c539809114bd084e00781211d7604a483b8701004e07b66238a268253003c3fd8015155e07b45634121801e027c524894b147e29045258c470c32176493b80270eba201c76c810307ce2be44ee4103801e292430c809f1496176476c880714821d743a8802724ee252c75d86e11486339c57c878b0b2503ee663897f1c1d03e617c838f090a06aa00bc3c5164d00567da87fd1f7633343204013802e004c014801529ae003c04f95470606051453540178026005c01cc0030c1e007e0148bbc802f003c00988450052027c5638d59003e29ca009c00f002e004c4b38ab900722a342ee817b001e2a342ee80f88073005c0098abb001e2ae44b380390bc2283c0768a6b01f6295c4f78a7d10a24f3c0d4800309fe17dc1e5936481f7003c55c80fb14fa012684980028073003c55c896703fa003c0944013802a005c00995a30092048434395a301da2f0c7da8039241a17749dd8a97199a3eecad18bc30d0e427c57c96cd14a242d4001810314ed048654785dd098a148c346868b190a22c47dd84228093003cad18a952c422b0434385228027005c00a80130242084c3798701158625ac0244213802a005c00981210426089e56186871f6a3eec66687fd06020c1c53087bf12fe3f7c3564213844e00547da8bc31f7633340ef80490d0e3fdca71909f0b4a275c57c88bf2d9a084c3fe8d6909aa27c4b338a21216a2872024c5f101d216ac51587190086220428f8a59182e27bc0248a7e8243003c5678ac10d0e1bcc7da87fd001e1a1c84f8303060204845398a5f216a28f454242278b8a0dec9e789f1181a387cb6141619f6a00e2090c301024208e44f089f08243003c343897714624b540b04013802e005409080370456004c8ba86f3158625ac52c89ef14fe06646a78c76802708ac0098ac31b6a2982009c22717863eec66696cd0026178445a8a108457003c5608db514bd04860078121159e25ec5618a190de60df42f080128243048411586f31422058e2f0816284570cec11385c5030e0df459388810e9e1a1c18f42279f6a2f0c7dd8ccd03be004c2f08a1113fe1a1c84f8ff729c638dc4eb88bf140e084c624960e8243003c0908a16844317ac2d593c50d0a50d427f4121801e178456086870de60cec276909f02421c8c10bc00f0bc20df43798fb50d0e03044bb87fd2c6e16ec18384bf017a217c48e88bb11e23ea45d3836904e2403c65b829f0ec104860078ac10de62b1c113800280273eec7da80390ff61a1c8138013142100e67dd8ccd0ced005e00780151492252c5258017147617740fe800f148628ec370949714925b2452084c522da1d3c65781211296280401c8a35042e08e486b87fd10d2165210bca011476290c370949706c2286c99d871d10a239ac3fc4039947613148b6874f03a600e42e281e1030d00e60078a491476538c262916d0eb61d3c14e81d3129600e411c81e11472274c888851b15f2232c85e847e83c3214417c838f01ee06ac9d28221169a49e201cc00f1402292451d894b1436075c12a8002802f003c5208a4b002a290c524894b007228d40b78ff7002e000c30785f721f20a7c0f08207a2223f1c24f41e1801e252c5248a3906522bda00bc00f002a1b84a4b8a49006e290c84f8a411fee28d4276894b1402178409081e10472066451c8bdb205a444400b93a715f106664288b2705f2583c3a78afb0f1a4e940cc83bc83c3005437085eb0b56290ca4b8a4106c201146a1933b10a213543c68517096e45b43a787f505e2305c3e44039801e290c3709497149629044a58a490072000c07d8a390207183c401875d213e) (ReplayFast.packedGroup 6 0x9ae237869b04d6375c30c880707960a7c2ec8ed908de2eec19d83c1135a10342df90b5081110363a7869b096e152c3608c670de20b3a204c0c11f86101635789fe8807176430c8807188e0a7c5dd8005143e52dc51b86af1bae03721f0c23d00050f563c589db1289001e009869b000e08de56182a5156225ec7bc8a4b03aa33341c88807053e47dc48b80ab8e460372003c0070156084e1548a3f009229ea055c0070156176408a82af056e0e9c0d1c41300050456009869b0c32311c5dd9277100e3b6414f8115147244445b380dc822b1864403909523ee29fc2018b3726ed02ae0558a3f0552258c46f89bb14f502ae11c80ab2b4e084a003c007022a0f545558f0512c60aa451f8aa908de004c25a882702d6107c0d18ccd12023dfc33388ad032e08dc8798a54846f0e9c85a9303012a2c2c9f541a3874e0be438a85e126ba518404a839b046e264420d808f07c2169c0d143d5822a258c1548a3f1552004c38a876507aa101452a83012d9a000c30781ff17ee2bfc4d94405888e50921eac3a705f217849ae9461012a08dc4c8902a822b004c38a83d5055e010408a82d288071c8c20043d58bb20be40ef800284d7311c30c8807053e176476c9277177633348fb83e3166e17645dd861918ce296c2a58cbf02de16fc060886c800f001c51f87250551001e23780130d360104003894b056a290c51b8a450c321764623886703f21d5c31c8f8d10f22cd2003c23907aa03b415782d3063a1a3c2ec8c5b1b9a48ec59a8ae904d601f435987db05ee1be445b889d10e6001c15143d5863209ec5368a6f0d1e201c8fb87fc81bb243c63340418e4617642004007847213b4020830304720cec73e82b120921f7466583d501ba001c0f2440182ba000a1ffc609214a36221fcc2d31a820b3a1f1cdd7157a29647bf88ff07c6127a11ec6350c1208f45b140ab947228fc15a8a37257602ac98943f583f223fc28d437f966a0b4a12ecd890c1209741bf42cf966a33ec1678c8287e31f6433e43e9811e1e9474b43c1888e0f021f1cdcf08e6209441386390879003e007934284c3003c13042f5801e0bd21f0c00f09f50f5e007854e87a3003c73d43c7801e513a082c00f020905160078144877f003c2b941d9801e07621dcc00f1e310ede00787cc8763003c691439d801e5a821c9c00f2ab90e460078f3486f3003c9c84377801e58721b9c00f2c450da6007962086cb003c871435b801e55fa1aac00f1c090d46007926a8697003c37a4349801e55aa1a1c00f2ae90d060079516867b003c8ab4335801e5102197c00f29090ca60079476864f003c4c0431f801e428218ec00f25150c6e00792a28633003c4d24317801e4a0a17dc00f1b910bde007851285e7003c96d42ef801e141a174c00f20ed0b7e0078d5c85b3003c31742d7801e25da169c00f158d0b3600788528583003c42b42bd801e297a15bc00f15090ad60078a488563003c50b42af801e2b02154c00f155d0a960078ace8547003c54a4297801e1062145c00f0f110a1e0078ab884fb003c518427b801e29ca13ac75d1b8509be4128d8110050846202821110460d12128c85104a1077e31a81de838b003c96d8b35038909ae0078ac1213e1f6c45e874d12062b1c9458d9909ca320a12dc6f319ce3fdc343941d04b642f4218912d048b091423f425b8de61a1c84f8ce7116a01f41f388d1283e201a128d2791d2e16a41409187078108fe115823187ba34d2115cc810de61a1c84f8ff715f221e42e442278b562c9c07e874f07c103c642893a50fde1fc42d180f0842f003c3fe8c5f060223aa0e2c00f150a29cc96d81c48427003c5428a7325b60c0c1e68d1517a6508c16182bf171e23244f441f18e8e307c3f882cd05f500563d087470e1a16ac00a87f31d323ba20f6ca7713de29420efcd890c121d3c2494129a29e04a20bec85127ee13fa0b0c00f229e25dc4fc849f025326d496089d880af069c02b4121886e41fc23e40f185e2004200ac5ab0e1a1fba009c013002a03c4068ca4701a2000a081c0ed14e103464b98aad0bb201468e1801b8182099200ac0130036005407880491505006e00d8051001e2ae4048c0030c1e200c12b802680a3004c048801b10920094001860f013e333c50a922500a10246116801b8026024400a80d100362ada068c013002a00dc1bd837d0581006e5688bc3004a006c07685e114e2285485a8a5d044e33347dd96cd116a2afa048c013156e024400a8103006e0dec29e897f241a0342081c013012256dc00a80250362006a078c00f00262b2a048c015002603c40488ab681e300dc3c3837a812300540098091004a25cc0a981df145d024600a8013004a148400d4025801e2b2a00aca470027003c01285c5006e004c55c8a4106fa283c07690b514d5004e00980250b8a00dc00a809102060df49ae80ed012a18640909026812b0cbc5064025801e004c00a935d004a2ae46d38aa7177a1c8c01482bd157500960078013002a4d740488095004a03c4ad184c500362b0434388e0812b025400d89590dfe186461c8a76812b003c54a9621155e2a1437f8fb5190a394447087fb0d1602542114025802600549ae8091020603b400d89590dfe1864532817d1779006e7dd802500360582012c7fb0049040e0078013002a0cd2048c00f149228fc51d861921ad)) (q (ReplayFast.packedGroup 6 0x4c003800300ae03bc00b818104fa045437d80e32d2a004422c835d04020b7457e83508303004c003800300ae03bc00b81478c1e0e9c61c90f914421d3c3579377022e4e949cb40ef8e2616ac56d89f109c600440a380ef12d60abc53f9347137503be077839306fd03be84980ee828f1d948e0405780ae292c15280170006001c0a3844b011e056e03d8a18828f015c00980070006005c0258a9714960a94428860f0bba333c50c90b50352084c7ca886311622bfc2db8a6114664d9425c830107961f7c1914057802e000c02b82b5129611bc1d380070026012c51d815b0896023c0a3415b856a004c003804b1476252c23783a70372051e50085f721f23e8443489ae80af060c23780170006001c32980130d36015c0ab87c50896023c00d82b105ae0a8c13e80c1199e327430884b91eae065c2ef408f8c8e068442885ed01c24e3433f81810b52051c16c4057830611bc00b8003000e194c009869b03460b5c15782a30df217744318057008e0ac40608c9d0972023c13e85df00763d5c3ee815b032f065c0f280bd1155023e38a82f900a20b4c59b8c830602080415e838f04cd015e85a82131f2a0c6c04780568347060c00b8003000e06e490681a3217228420d1d20d0026068c14d93a50eca1cba02bd3a510a2004424782f100ae1dec128429b88de0e9c2048fea837321442f681a91f2a0bc49b2942d07962faa0d1c2130037183c90685b90032006a0c1c0070026005c025c1c50e26214419381830346011429b804b230e1254a5c41a3864e17ac38985ab10a214747eb84e305b200441788056809721449e781a90095060e19385eb10a2122c17c960f05b2069cafd8056802f068c14d801702ae000c192818305ae0ad415782b705e60c0c90b8c5727560d2491d8bf70372046464b4183864a0a6c00180130d360f344a5818314850f36076832486d7023432380e509d50c9614d83e300050a6e0d180170006001c009869b0536252c15a8a43146e183c0e283cc8537005c003846f02ae0234001865300261a6c1b5830301da0b5c15781c5054617743fe86930c8e218c0f282b10bda038427541e581823274665832509820a6c28d85a5115222dc0cb85df03c9071642881a103890dae0d0885104f6100c0e2c5ab012b191ca1d40178006001c04a801706d60a940e282b4852339c415e41c5855e09ec91d8bf705220adc0e2914f1dc50a4615782a304f60c0c30185dd0ffa333c2dc8693056202cc1488ead05790dae00b80950c06000c009869b06d6252c5258a43146e0f3651d86f91006201c1a183db07ba3e84633436b802e1032078ca6d0df2299200bc003002e0a945258f3114e9005e0038013002e0b5c15a82af04f603c415b82f3079a11ec23c8303064a02ec62f92170d26217c4c340f186060abc3898051166e0b4a00bc007012a180c00180f114864c4c0098a3712961c4c3018051148a0d0c37d801714350d0e401880707ba48ec58040f181da03c208bc713179d03c600983e30e26014423780f118762c9a04ac00300261a6c08b80951296292c15a8a43146e060e51c842716e244b4309811b8236447a04ac095022e000c20782d7055e0adc13d82f306060d0c4f38bf72476046412541178306000c009869b022e252c52582b5148628dc51d86f924763e8487c85f707b60f745808c66822f025423781830006001c3298013081e0b5c157827b05460c0c2ee87fd0d1e0b4c43180510e2a383c13e8e71057a331c15880c1193a00ec1b584c1022e1f72207c183081b000c076840392a64eec055426f8d1e2c041374183800e004c00183270306411415a43f9a5220a920c1c183012b025415241838026001c19385eb00060f8c07683030e2616ac15782b705e60f34a11847b05c6060c33e8b3705a61d949d2848687c7411413d43278bd616ac4288e590cf6069c27f877b05e21f1a11bc6312d65084e428848b230e40120d7c7071df61d94a7b89511ce903be0778a4e834706bc152414990a21c5417c80f700a1046e8858b3518cd03c60768a6d143e1abc53740db8df61be451140c38ef605243f1409581da29d2028c76501e1001e04a8213012a001c009800301b618d402882b5056e17648e1860524ee030c05d85fb231a3b6408d88a11e39014631a86c30c12068c0288c391976252c13241f18f4207c206dd383054902560038013012a28fc558800301b6010455582a912c61c1c87c8dd50e9e336411b8a55059613f4902423789325b344da873b0f15066e66c9103093d036e4b182a9147e066c055409588de001c009809505ae0a9415a80030c6a17648e18605018201dc1588167074e036c41489a305ed025623780070d86004c00181a300a302544bd80511495068e9ae898f086905ce00180958c1218d40af8825125e49dc76c888d027e05cc43340419df626b475540078082001c9c282a4800f01041098007008200142ec8095055e068c15b411587260c9a04ac5d902290106009869b046e001c0028041147e0aa44b1809507ab000c055c60f199e099204acaa9144e1bec154846f0bc2177404a8a5524e205bcb668cfd041a0f52020c007000a11bc05582af04fa316c37d804107f102ae00380050bb211bc009869b0c32311c5dd8403015609ae2ac886681571864403829f0bb22eec34d8dd7015609ac1f190b51c55) (ReplayFast.packedGroup 6 0x236a6c89cd04b9015e01e8001155a00044b9800301d21764132403d80020092003c23d14d1000600085c500ae02340008037007a037c9d48001006e0234003801280af00042e2808d000200dc8ff837b147e05e402b8000811b00042e2808d00021dac01b408d812a000401b835f0b8a214404f818705f202e452582b500261c540a4848b011a529c023952b1ba65bec034874f034e0ef205cc00106be02542e28037013e061c1be82b11286004c046920d02f502362d585eb164e023407c86b501f9027e29b80fa812b00042e280578026015c0c3871505f2000c04a8a4b056a28fca2f81de812b000c00085c500ae061c17c80130e2a0df450c8a0d056251840ef408f843a5ae2046c4e32c5a509202bc0010b8a00dc85a805712fe52d202bc001006e25fc1bd40179a261e3c0ae400f9f1a373445a40018002003c42280170026356402b808d0f521b3c5a782010e220b7a046c001013e015c014808e80af000400788451ab2005c4c440418b560d8c04a817122c1003e0008041002e027c0018057001e0aa475b82b0801f004c38380010f522fecaee80030ad205dc09b874f002255640074057808200045bb8017013e00a40018057056e0b4c15482a30bc620cc15e91c30176063202bc0e900022ddc014800300ae4d740ff40418002027c014808f011a005c000809f0006424c075804081571dec35d8068811b000400b809f00520234047c2d3055e1a3c10b408d800200a402bc1450ad101063078ccf03fd00ee0db91e6803700ec1ff4017805e0002006c319199e2812003c2cb011a071a000c013000e00340018001002e006c02b8041074a1c1c0268361004648340459299015602e43c686e704023c1c047874f0ef638e41e58805056e0af41bc9028815702ac15240b9904e02ac1c9408f8e0e3c1c4c686c1099a0d5471c40578026001c0068001002e006c38380230082011c02b839f08a9015e22d91148083004c003800d0006000400b801b0e0e0fe41f18041074a015c27e874f25e20ad415b92950561015e87b878d1af203941ac404187f201043c68d792d7e209a020c6e7174608047798d53068a432a011c5ab0bd6139c36d91d88037191c38381910bda067c0708087246e2c6c70781cb021243dc066815107e219fa00bc0130e0e042a007c70706990006009800700060034007801700020a940ad8a4a802f015c00b40018026003c0e2846f0d3600044a582b51476183c2ee85b9100e04e413285b71162200c4d7829f0c5a095434b8c668003004c00786470342022c428870717f6000424787c5011e010429c96d70742035c1e583f7230e16a4b20801b0ef6158a00dc807199e0ac2000c013001e071423787070ca61a6c0d7801b05ae09ec169802300ae0ac405e82f7057a02e4000827c817b1144b6b40578ef2191c0e2808b0e0e2fec2f6924f010e023c26687cf2c5a1af43738d291319008e009800f038a1c1c00d82a30bba09ec1818017056203042dd85c11995006e00d93bb06060f645838b1a803703b44a980aa802f191c0e281a110a217b4011867e801f21443838bfb0022550caaf8c15172e4954745400d80ae000c05e80570006003c0ca805700060604007800d02ae015c001800700360b5c15b82a30bba3e844318bf720da3f1c3ed88a71192127c1ef8017056217b40cb836b0229005e64e8a0b1f7d003e02b8003001e0604521400f800e004c38985ab001a015c00b800303460ad415b8107001e07b408a410785ae055c0ed81e505620af42f08ccf0602184482487fd242e0f7c3498bf720da041a0d1c00700261c4c2d5800d00ae005c00181a314720764007836103db0e9402641d98c1e252c34d81db03ca280451a85e110d216dc403880318ca06e62a583e518cd068e00380130e2616ac00680570006424c0dc404d81ca116c1ab400f8bd61c4c2d58647033e038433e85d3001e07640d1804d0a1226b435e41e581ca116c32a41db8bd6191c0cf80e1008619f400781a2837317ac3238377199e281c0cf80e10cfa174c00781a30a1230ec35b41a39fae5024084400d80ae000c00680bd854a292c8498a86801b015c001800d017a06564a582b5148628e451d906d0bee3e841f28206817b015c0018181017a003402b8003000e194c00d82d7056e0a8c13e906d229e3f1c45385dd1f42218c24f83df05ce076c2408c6f0329006e00d80e90c1e30e44ab8a77028f177413240bd80ae000c0c0800d00ae000c003814705ae0adc15186f917ee41b48a78fc70fb6229c464889b032e0ac42f481a3067608647d08c9d093e12e41ef80bd2091068e15b914f17ee0b5c1c982bd18b220a418080d3242e08420cbc2b70472194c074897f07260af423f83011d9a06520a3c01b01d225fc0ff85dd12b607b2006c057002e0e9c001800d12960ad45218a39022f183c403880307ca0f9c8368bf7229e03be10387eb0a9615044509318801b001c2f580130e2616ac02b8017000603bc0c0800d074a011428e84e30022045c08a81470025060e37d89fe822f3844043400d822e08e4276869b03060adc15882d30bc203043478ccf0ffa18341828307060216ec8368bf7229e003471f84ad1719060e3078ccf2126281a08bc5eb0e2616ac3b28117274a47043a287f30022160c12c851c81df015c00180ef03030abc8498a7e81df)))) (q (q (q (ReplayFast.packedGroup 6 0x2022007c035018a02f4779800f15662aec53e8a6b12ce046a007c035018a02f4779800f158629d45438a610d0e1bcc1e983090bee44b432b941d19220ecc1da81bf1715003e01a80c5017a3bcc024800f12d6055c53f400f806a031405e80491de61bcc5e18c8101f2003c03c8157149d01267798a6d12a6298c52686f3009231ac842912d20fa22d2062c035055e09ec143949f057902f601a80bd0ca603145598abb14d6259c52b80f900f310dc184807919f1031601a80c5017a194c01a810712d629b40ad81491902042c132415b80024dbc2f08073142105265368a59086e0c241558079a05e2e1403c41079fee05243798bc3020d052634386f3283a2f0c237803501be000c081c0050bee19c47f540df80024eec2f08073140902f6000800508de00d409180bd15662aec5538a6b12ce295c97e8da72476373c62d83091cda1e3c40382890c3d02f601a80bd018b2b0c53a949f14c102f601a80c514da2aa452c8c810c323e346e791051db20c2405e40c5806a1a1c379899929c6507484f810301be003c52a9239061201e683f8698806b00d414382af0de61a1c152827b05ae031491d909f02920adc179815b22da12fc00180b900f1056e0028287055e1bcc59a8687213e48ec16b910b000602e47e390a70ffa1fac44789190622217c3b084bf00a604ac9ef905482930a94012800107120abc14386870de6427c91d82d7013e0ac42f081490bd6071400193e9017204ac11387eb008a592c25b86ad22da4c2414e851a82930ac42f082af050e1a1c379909f05ae194c1518369069631140e9874f029209f473b8f7303ae151c2c78598829300041c482af05f207840d5831d280d00d601a814915662aec53e8a6b12ce4b7408dcb71225a188408d4149806a052453a8a870ab62dc20a4c035029225ac5368a7f263e055e1e98b71225a18846408bd31a2a0b0c716847882931bcc5e18107006a1a1c37994e3283a2f0c7fb8a63040e000a01ac0c5006a2aec5358ab700022acc91d8389013e283c2f082731566000c2fb8bf70172183c1ee83db0b6e152ca964035818a00d45368c81157e00044b58389013e2844001810b8bc2183c7f590a7016e151201ac0010712031434386f31786507401a8a75159a000c04f860f1432429c3fe83110a8903de0008b5d10a20e2407b81098e9e009c9d287f4806b1bcc5e180c50212041c0008687071229c450f809f006a2bbc02280e503a62c8479c8a65096e17ac9f4964a82131bcc5e180c5020e000434386f3213e0e24237833b14e20b3c4288b5d05f229bc07b8199274a2efc53240c5818a0a941438269055103160859175178603140ab95d71fde1a1c19f875b0eba538c84f8107067e29a418c8a632b6a273c49e40c5800a042c8ba8bc308de031455d8aa71b4e176413540c5800a042c8ba8bc302122b0c5588a7503aa28cc8e28c6b0d0e4f547c686671126429c3fe85b90b6e0c440f380c4821311bc08591750211042e11c810b02ae575c379833f2bae055c5e18fef0eba05220abcaa90c32502a0a4c25b14c6003c53d410b800211bc08595a30146122494c81490176000a0a4c6f31552311c30c86a30b6d042e5e1810b15862ac453a8abb03aa4714343941d0006470c13290a7026f079c2db411584ea2ada085c00108de040c5e1810b15662a9c6d3923b188e17647c68dcd18b6201c3f583cb07b6146c2a589110b7d042e237810982062f0c0838aa90bb2454c2004107847e000a081c00514da29a418c8a6b2b6a538c6238c5b100e310409a92770f1504063f58e9d10bd03f611f8a7c81f302e411f8bf714ae4bf4184843700b2110490b83ea81db15dc21940df847e2aa431a82aa817b40bc63e40bb800a2aec5538e0d00af18241d4400794ea4b7c003404994da254c53a825b14d500f653f895714fa298c5438a7b0de632040074005862a00060008a47000a00f2006c6db05450016024800115060034002822d00ad0036000800d004902e621d85c880f707ac0434037ac5e231a009c5dd14a100360008a470006003403d8a14801b0004006800300ae004c00280e9035217b40ff81b12b0e1c2476d84e70cb610d4803954309960d0416c8208801b015c00992730002291ca5990b502c62852002c001004a00dc0068057000a239405c8e1302020f5205cc0cd0025003601b800d00064d7407481fe806f015c4198004801b001402b80130e12021c76d84e70bde30a43de81b72cfd001605c8005001a00dc1bd93ff030d00360008a470176003470980bc81a311bc1f040bd80ae000456686c308de05cc556400d8176015c00980b9000a00041668acd0e123b6c273878d0dd6209c16e841f04c60e8478385011b1e0f2400640bb8172000456680e900ae004c23780bd16d203340008aad14ba02ec5178dd7060233f46e7902f10ee18741958ed910d90336001843501831d3c87c40bd80020b9205cc00101722b3205dd5ed155902e602b86db00021b0c2378aad1526178c0b94057807a0004523805712e60f5204ac97303f9015e000916f0002291c0818057012a43d4566409581d2000455f8a47012a0dec0818a2f0df611bc85a8a5d041633f40b796cd041a1f6c4ed8873049a00fc27681b0812b015c009800122de0e6c0d481b10e2e088c1b34057812a0ad402b82b1054e0aa204ac00101a1) (ReplayFast.packedGroup 6 0xa1c17d8105018b1674000407f80360abc007807f0e2a00a4169827b024a413c15e407f800a000400d80dd022e0e74158823905520adc007802905a609ec1578003050e1bcc30384f7023a01fc1c58b1f1e4a074c19883cb018a0aec81e89c0823b09ec16b82bd07a253641e7824481bb000400d82a9000603744c181f50e2a1af49ae8c5281bb006c06e827a820b0ee415140dd92fe041200dc0010292006c06e86f1011903760078117027e010408b813f00360524001812d01ba0472096d461067e1d3c0a641258d9a000208ec3d70005037637d8a1f20be288200dc11d001e045c09f801b008200a4001812501ba483494c826520be2a041bb8a770d1e07e4434862d0b6d0496906800314c628145328a1f2222183c2dc8fa10bee200c0c985b7016e0a7c46681c10376349a08ec001001e045c09f801b0082052438a808da996021a00dc13f022e0524007802900060f5c0968e13253202340928179030204749b8880716e23e346b18a21003629da08ec6090c26185453d8aab144e2a2c20a83d30eb2492c4e680c5023906065068609066905e6709929914c629bc5348a0514ca287c5a283e7003504960c78000811b000c1eb8179024a4dc44038b711f1a0d946b1808d14ed0496304812482f3298c5268a6f14d2299420a94d911fe1d643048b45139a39a427a412d8d3600a400184ed28c20cfc94c874f04ca05340bc860f0b7221a42fb937116e216dc14f8d631442152c1fa924b02aa04b20bcc33f14c629bc5348a1f0632444465d88ff0eb2492c28d8154829b000400183ef096e431a09fc179029a03a408b8149001e00a40018181027e061c4b5936f04c9061e00193390d1e183c3fe8b71295504fe4a9813e83031c542f24179801e05e4422922482f305340bbc0e902c505ce91e800082a317f4000414d8002045c0a4800f0e26260c0a885f10b562114322961717ba1fdc0a682d882a300040a489830e26045c000800301d2166ca9486090bb205445b8895704c9018e000806300dd00d63078d0304aa1d6401a401b939a492c00d408d861202320b1c00326ba055e598826482a3254c13240418c8a211402041498072003a09fd3bb04c904ce88f83768237009c401860914f60c845344117805e003a07fc00105f20e540d496c305d6200202cc02709a501460028a6b009350744ef400f809200940018049054a0144179827b001e0a9415b82af05ae016413e8bf7166a02e491d82d30f161facb5880ff054617747d08b5b08f611e417381d1093d03fe00080fb8e2604ca02cc001056e2f4418e8d148093014400180fb00922afc0248051001e1a6c5418a7112e60162024c00300a2012407dca7520be2a1a024c00300a2012477980fb14da29fc52c830907a625ac07f8abd100e20140fc86130e5103fe39181c281f701440248ef30006003c07d905f01fd03ee007805100923bcc07d80ff8002298c527830925862cdc5108bd115010126001805100920376536905f14fd01260018051001e037407f8049022d0466b4a89e4822f003c028800301ba03ec07fc00114c6255c540837706861bec9718a208093109c024911f16e22fdc59a80b92476442c2a6952e81bb000c028800f0d361c8c06e905f01f7000c4a9811681bb298c4ab8377100e200c1ed83dd18ce34445fb80b9247604641d6824a819f178450840c5884a442202cc42702350146028802500020144152827b055e003c4f5827d052201441578003001e027c00bc2a50552176400b405180b22b34000800300b229d4561800f0d3627ac519860f018a298406e8a3314c2082c1848051152e383c2ee8b37159216dc8338765096e1afc06781d301ca349c50c405194c20c240288916818b0164007809f018903b600091ad1895039600081a9072e17b408740dd84160c2437d897b156207548e292c3100e200c1ee83db01ba0fd49ba80ed16e5031600081d5238a201c1e58b0e80f329544a7805680c700041c487130b99016603c800f00c61bc406280e514ba2ba402c86c7157d039600083892d3d0316000800300c61bc403c800f13d6034c0728073008a03142f583270b5601447eb851f02ae0b6435a815125350396007800300f2027c06240db81fe28ba069c0db151e1c14515406380f2000c05c814900c64bec31e8a5d061210dc574902f1cda0a3c9d087db111a034c391823b027d018e000800f00f2000c0a4806307120d4c033c001236203ea031c2cd02b6107c031843725f618d452a406380020e240318da300ce24347428b6101ca2bbc0d681f524e9056e5b18aac829300040018079001e1a6c4f580c50ca6027c08380451f16183c2fb90f907b605247bb874f02ae48342db82650a96319c28d834321fa23c44838a8f145618f43db415790a21c4c2f585ab0f8e19bc28e82f108e1052634d872300a2483494c80dc80a31c4c0e28050820f000405c80e9072e14dc1478a51129e051a04fc0010712027c1a940c5800227ac23781070246052444680c4829302e40af828f14a9041e00089eb071217dc1e590e5066202cc16380f9a8c23faa031c0010712018c2039443299e51fa062c05714aa49c402c4057800a015a03cc95308de003c001860f0bee43e41e5829f00f2037c05ec90f020501e60008389299e439419880b3058e3fac2f08a048093109c896403587b6)) (q (ReplayFast.packedGroup 6 0x1c536895314ea29a4ada803b274629344f5901f14d603c43438c5b02de16440288dcf0632094c391878b026900ee19d95b501a229a2010c0010e1603ca007c1910299001e0038025001e001c010804700e220cc367870704022fec16f808b065e309c01d4071801e00840038b770049011e0038025000e09ec007802110660af4184802906b61ff2010c00700420092015d1ef005500c6000838b12fe011c12f80868043003c0188021023e0002010c00f0062001c152827b00420adc8bb8eda804300040038031001e0a9413d82d70d8601c41588003017201dc15e82f7061200840898d03170a40bc08040778002546439e926e8063001c152827b05ae003c361828700620adc179807705461bfc68a8bd30f1a0da42ee80031f4202e414c90d7261200844df85f5057a0b2415f82c51ff211e41dd827d13aa1fec0b08c4480ef001c152827b001e1c3400180770322008a018c007050e0a9413d800f0d8604841518003077200c415e83091c160082018c28705461bfc1b485dd26120dcc3718fa100ce0da4151828705ae0ac402380b7006209f47ff8905120e26dc0de851b053a3aca090c001000e0a9413d800f000601dcb80817880ef0a1c15485d90c6a181403b8b630d120ebc3fe40c18bb218d430290fd00ed001e09080030c1e001c9994035811a000200dc2c1185636a2003c0070242006c00780350faa000c419814914e100d6090801b025a000c3078f7714e203043918a5d036200d409f412d8036048400180010bee0f2c87280b303623faa003c121001e001c00d812d000643e43a7883314e204c40a4ca5d0122223401aca93006a2b12098c131000104ce2378098825b006c090846f26ba02660018b310131041e3ab8ac4811700040838707108e1b3c096808a82430004007801b000e047e383808c820f000438380f2811708bc0458875048e305202dc027100a358c02d83d314ee1b5453e405b94d61a241294007800e003c2ad805a80a3009c8648bbd100a04f45378a6b0d124f7c02840078006001c00d80df0c1e4ae45b88c8112ae29dc085814681bf4eec5328e4d14d5001e00d8007001e000c0838721023e037c3d981330dcd037e007800701be047e00083890571041e007801b000e000c29e80df0faa07ea06fc7230183003c3618acd024229c2003c0030182000c237800f005e006c003811f0e46183c06f81071576435c54b41078002183c3618107004244dc5288cb314ad037e06f8a65196629aa08fc01b26ba183c87c811f0eb61d747bb82650216040a003c001001e00bc3d0846f00060cec1c4800710a22d747e792e10e8a1d1c14281cd2aa24b92003c01b26ba43e4003860f100e0a7c7bb826501d2042c05d412180422972066c6310fc5008618481208037000c00d96c1004203340074021801e0084419800309ce1b6c4e380030f6627f4099d0f91e0e2eda010c3c50002003c0108133226e000c3078bbd0b6e12dcafe41338266006c00784e7159a003c5388cdb14b904ce000800f004211bc89b92990006006c007834701332b3402b8aac804300040078073072e008405080010e1257f427986b880430264007401b8302003c010815900360e8c0c681490266000a0a4c0010e1a5a7a099c027029204cc968401b801e064400d418faa2600020acc3c502b1062600085ab0be2260c1cc80432aee147c2af828a82b300040078159031a0282042c0010b561c342f88399008648fc12080850311063675d800e8313351c8df8010830f0004112838b11b50606000800f003600840bcc06f02990556000960f1056503a0a6c70d004505260008a6f143e29ac3809142825b1ea46e24021ae02003a00dc00f0e1a139c75d80591db61bac36f874f09a5003e00d80250002008400d800f023b000c062c0e901210296000897f0e3e166a048c1b1027d003e00780010043008404880030c1e17dc19a83cb0bc20292007c0010122260c00d8021001e0314a504021801e006c0108091023a04b204bc1a9109219142f6809729da16ba096ca7114ba0c2412b93148123006c00180912d81037655b8a9303623932048c0210122003a010c01b004a006c00180dd0c12008499940dd80362ab2010c0dd0042006c007800328c243e494c8aad0d36000c3048b45053e29c47c6811d157e29742db8309166e3e9208ec0010712032a06ec0210036000c5388ad11786518455f90f9004e1c8c55686091f1a2d1414f8feb0b6e152c24f857f11f221ec11d830f15e20eb425791ae8043006c012801b023a0374010800f00060544a9486092665047606e80210036047438f812c827f25cc132412d80020e5cb4f411d80020374007815100dd037601080e90036003c00191752d82037408bc001018a01ba010c0010042000c08b81f521f21d3c35f84b70002000c9ae90f90e9e07d468f939f1dc1045e00d80212af203a406ed35d178605ea010c0010036000c24496c08037008400d82af001e09ec422802905a6413c1df407f908a16ac38c85f100865aec28f946f2e09008600d8117056e003c01482d304f60abc00182a900fe09f437d80dd05620f1c92589a900420a8c4e69101048500861e3839d05620aa415b84ed05ae18140c48cbb0cc618cc0aa96a900422d6c13682a081bb01fc08b801b05f603740a8800e81bb01fc08b801b001e) (ReplayFast.packedGroup 6 0x7e003806300ee03f400f80010006343c625401f800e01dc031802b000603f4307801f1e8101de03b8025000201dc244802b012e0004001860f09124d7404588070796441c7db408b800201dc244802b0006022c14382a3012e1b8c15440918122000a045c001091201dc06e800280ef0004244802b000600a407f89eb26ba016414382a31e560aa2033c00122822012031c001000e0d7c0189121000200ac01887e7004a000401580b508a601dc0db91d700621f9c001860f255100c600084430057001c01580311eb22b540588007005600c405c806315a900c6003802b00ce00c4042c1b51505019e003802b12fe00c46df404783ea260ca67831f05de1eb2022c353000100ae000800706be01141a9802b0062001c033804680f3288c1b78a50808f29741b78a2e808b00ac018800700ae0004018802b00ce01cc3908e0f000e47f49d1835f008e01140d485ed01ca044404380e100f213a4372878d276501e600080112a9a5564717832d0941019e0338044808f00040228653005600c40038a7100ce1a7c0808a5d15260dbc0234045806200ac2378007008a00f4a308098808b00c4566802b08de001c03c935d010a04040458045000502160188acd000e0d7c741841f02b6000a03cc00100622b34003835f00e63a0c07191f1083e2e240934057942a0e14517402b8062001c02b8f410062009401880950062054c018800700ae3d04018802b00ae01e40428acd00624b3c8934085800217b40fa81a901da1dbc35f85570aba19f404384ff04fe080a03cc00100ae00ac32982390062001c5388a5d1e8212245498025008f2b445e18abf159a00140238cf9086e3e2c91d8ab718621a1c7fb8169041e1cb202bc0570055011e3078278808b057c1b88078805700c40128001006200ac0918132805700040228031159a00ac6be404580622b340038045008e028c2ac92fa808f000402381f5008a001c1af8aee808f00c45668aad15a22f0c5388dcd089e01dc2b28abf24761fac0128f8d022a311a022c001006225fc091846f0132009201dc0010e1e51540428afb031100c60038031008e0114779803b000e2b546008e5e808f0004018800706be033471d91fd00e6383c0238851035217b404f40478002001c01880cd011604048fe846f0246011c001410184fa0dbc15e40fd857a0dc415840cd8076001c1af80cd010d03de0828286819b000410f96ee80630004066803b000e00c49978f588063061c01840cd8076001c1af82ed0f562612058d32f000100f613e8385056100ee003803b007a3bcc0228001000e46a456a835f016217b407b871503ea3f64a898f5b067225c419e81a5019a20a207bc0070162034407891a7040a0db44a7817a81e346a456a80bb002750441b68012817700044f887190b1502c600380d1017602c2068c2b706da0af205dc001000e46a456a87150d4a0232058c007040a0db41b288ec808b02c4543403d8076001c1af803d008a3d6400082c705b630f407185ed255a0cc427f846902e252342e980c705de0dac28582d90b85011601d8007008a001c1af8173000e00ec4bf807501e2001c01d897f017601d400180f71786034413240f7800e03cc1c1905f140903ce2f08a0681e31bcc06fca0f070629f2068c38301fa298a05dc58d150d01d6508838314fd00f601d8007007a01d405cc2b7070209f203ac03b007a018e00080071eb20d7c1638075000500f601e80070076011615b838312fe0ac201ec0030076001c1af8173000e25fc01e838300c6283201dc03b000e0114158838504fa0d7c0284045800200ec13d82af000e011415e836f04fa27aca4f8286808b019c000803b054a0aa461e841f081500ee000803b10a2001c1af80b9008a38ec8fe80730bda06a4707809f821e03847ca82f1095612a48d6841f118a2cca022c001017200ec428800706be2d74001809f008a1c7487c874f076203dc3f782f10f4a01da022c00100ce01142f581c527d2592c60b85eb10a24f144b084ff2c5a3af404340b9800200ec003835f13d602e400180bb1fea183c068920d01be16dc00e826506e208c452c822b14ad0346428960f164e1e3441288270c62107c3a193c4817700042f681a92d86200405d817f08da46b42d4934f166502ee00087b1100102e601d8057800e0d7c03380519eda0002023c15f00ae0e144a3403b88de001c0238051007638ec07491fd033a022e513836f14a900ee0008051008e00ec00389eb011603a403980032b462f0c132408b9fea022c051ca5506e22832045cf8d1b9a028c1b88a59129e022c52b40a39b9a3e345088943141e022e62d87ec80a3000400380510006183c0458071100e0f2c49990e481170004003835f058e3492038ca27070a2832028c001008e00ec237800713d60144ad18bc3000625fc05d823100e2015c0fb4071955208ac55840518002113c03b856513d60be411c833b08de1c644bf80030c1e01440388aa712c632040854071977a263c038407780024c743b440718b421e943f940639432265c5074051800a284450c8a0f141a0e1c46c861924ee538c3c54047808e048c000404780764d74051804700c65182023c00700e2000c0238e0d12860142038c3850bce289a028ca11143228347c6822a808f00049ae8c3d01c647c4093908b03a900ee000800508de))) (q (q (ReplayFast.packedGroup 6 0x401f8007002a015c00d801f054617742f68e0f107a00f40198779016632b4ac2401f800e005402b803f04fa0abc37d82a5003e012418d401b800200fc1528007002a015c00982a9000618d400b82af0e0e063c026801b0ef220f41c98828809b00fc00a80070026000c15482a5056e007c84c82bc807f03a4029803f0002014c00a811f0006005434d804d008f03a43078059008d0136000800300a6001c00a805701d20e3441e877900660b1c0498e83009a4d040e7841f2712209ca52860f00b317740e4405780020e640b94053802a001c0008713031e54648578069018e4782024c001003e260c11996aa808f001400980e9000e0e9c3078f7721f217dc14f8047229e44440248b8516ce319c688854b0a8216f47dc80a71cdd0126888914f21f217dc14f860f1eee001c1d3842f268e2fdc0774047800a43e42fb829f0c1e3ddc00383a7149e29fc02c8af702de2fdc029863f0fd623741f6403b944e1bec554401f8002546441e4015800a004c074801f002a0adc14380b9054a00ec70782a306d21774082804707260af45c288270006453c1b99309051a0854a7c4047854617740018373016617b401e403b802a004c143801f04fa0a9415b80e9007601241c982bd170a000c8a78191055e41b434390850d66195c124403b802a004c15282a900760e4c205403b802a001c01d82af002e000a01ec001071a3c9a00ac0e9002a00f401fc97b152e17740bd403d803e005417e80070006183c4038803177a1d3c14f80d501d200fc5e1803c807f0b840e4403d802603a40e4941126de453c0234015807a007c0098007074e13b40018057007e25ec55d8a870c1e3fa44019111002a1d6c13a8ac3106e199c4788687114a43643fe84b302c900fe2768191004f00040098ad501d245d43078803004e2f0c391803f14fa28a45598a572122453c0b78bf7085a40a4843912e807f004c56a8807053e03a43ad8059229e0f9c13a88b510e24d1c51589bf007e3e244134059800a0a7c00383a714fe293c4ef816f17ee2bdc09c812f0c7e16f42ff81e30fd5015e01e8049800e0106000838d01263a0c071804d023100563a78015004d00ee01d8000807b03a40b1801f002603a401e8abb1c6228cc54382d1156244144bd91c503aa0e44403911104ea21c4483824f0d4e16da01ec0130582007c0018041007a1c3487c874f03e2009a01ec60f002603a48ba8803100e0a7c5e18525007a0994060863f01d62aa4023c3e7116901060008007008200ee386803a8083183c000838d000e36e45de403b8dba116cabd401f802603a411c8003003e0b5c15b8287054a00ec15183690dfe177486b93090b76453c4bf80d107260af44138b85051a1654432403b8002001c020801f050e0e6402187190be216aca2a803b2aee147c03482d3082e157c60840418002007c152801300060aa45b1841f187a0e4a00fc00301d2007c020804712f6051c54b4047808e568c3078e471779011e074815712fe08e400980f128220b8481680471c8e009c5de92851c7a1854094819a808f0b849b78bc304b5010600f80030e3216ac2f880430a3e12dc05d90c6803f05dc00180e912fe007c4bd81d504c900f6553863526bd007e009860f047203a40e480eb098e17644b18aa70db6007a01dc2a5007627c415784d50f0100ae00081e91e35007e12d8aa880270004003806b000e004c00f803d0056009201ec001072e0fcc5b2844d20a602744d383390942031c4d5402b8002004c00f800701d200ac83a803c80570004009801f000e03a4166802b007b01cc048402b80020e5c1f984470946269c1e0401f803e004c012401f8002004c244811c80270004003839707e6004c143801f007a041200fc001000e221485a80728027004c074801f1c1e00ac03b403d835221449b284a508963e52015c001000e0fcc9ae81a910a203949b280e11f29007e0008007002622141cb83f308de01cc2238f4910aa41d48ba801f1b2a2bec1998cdf2655007e0028bc3000e0e9c0138bbd1a9e20146d393df027a0122009c001000e0e5c1f980e9091220040b180f6800f0004003835f003e004c7ac91a900565274a67814f052e0ab40478086805700f400f800300565b0201ec013003e001c15b8383056100c6a308041241900ae0158029004e001c00f801301be4694344835f0062161437f8066806300040038013003e00ac01491a50d1246a47ac835f0f3e01d43798066802700ac003801f00260d7c01880cb15a9004e0008031003e001c0fa898300260344151949d063e17740404013800200c44c181f5007a004c00080030c1e001c1af88070796441c19c4013803e004c003403d8002007c0238031803e000c003803101725b04003801f006200ac01483b104e602e2018c01f000e25fc6df800712fe007c01e80d1005600a4018403d800e007c4bf8dbf000e007c4bf80d10056000c014807f023500c600f805a805b00a402c401f800e0d7c015801f006238ec06580010056007c00380311c76114c01e835f005a212432488cf07623772016c007003e00c4015803d00e200b402b4031803e00ac00380630062054408040318002001c00f803100de01e42ee80e900ef055c00140638002007c015800700c6110c0804063805603a403181170121018e015801f0006001c01483b121f1) (ReplayFast.packedGroup 6 0x56f4002878b1192127c0c5847e800b0b5c0c281692806001201cc01f054a005415b8013056200ac1698b0d050e32241ad85e105ae001c1d382af076e0c74641909f19f62cd4632896d02d6230401c84e1126a3f6c05f82d5162617cc2dc4039803e005415b802b06b60a94157909f05a62c3467d8b3502d601f445f8c65190609c459b402b803e00ac01240338c2216e2015c01f00260ac400a82b70706178414382d700ae194c001812b00560abc3d08ebb05460da4984803304fa1c0c7ff84d5120e1bbc02f851a8067007c001801500260ac42f0802b055e1c8c15b82a51d760da498482870546435c8a7838305ae08e402a8ddb137e0af42ca902e8057007c00982b1002a0adc14385e100ae001c001812b054a453c391838305ae0e9c3438ce7213e3f1c3a687db0fd61ff448c88f7120600ac13e81f3006601d442e842d097e400c3b0916c8067002405480ad015e14bc2dc837301ea180430185eb0b5608da015c0030e4608e4015801305620adc2f0812b07060b5c15e8393061606cc801861101bd005600f8025003e00cc1698015050e00fc4288003008609f47058c8909c2016c01c82bc80b7007c32980130562178414382d706160c342a28611001e1efc28d90110545010e00f885106b6001c026828702aa02ec151874f186500ce00f8033004900fe00f8007009a0a9413b82a880670054003802d0f42015c42880330072010c14a401588de007c157803f002a0b4c152831d003e0a1c34382a5000e0e9c84f9149166a3644167403f803e009200ac01f054a005402b403390a200b4026803f0065005600f885100720af400182870d0e1ff418580130562178409586570e460b5c5fb816f002a1fac0ba885f0c06184425f822100ba3dcc1514039800e013401c84470181015e391801f054a004c15885e108020aa202ac41f01020e4a021c14100c900e6009800724020f0403494c1013a016a00fc01f014100de094849e803f1c8c009801f012a00dc001401f8006271c00f80030e46010a00fc039003e0282024c013258d007e0098723003e285400185e1006d007e391801f000600dc009860f100e200c14f8bc301e60f9c027805100924b1a028c013019d013e0099448803f001c026801f0e46000c027817d10a2156c0168013100601440e285ab0bd64e9400881090d06050424e809280a31c8c009920d006d013e0099461006d01268a788b4808f013c04c401f8142007c00187230052010e02080378c1e001c1d38027100e16dc1f383e5003a3fac401854b00aa199c48188a51f7212bc01b4041802645ba00fc01f014100ae003802b010d007e391801f0472004c001804123522f0c30785f710060a7c0218265004e3fac2db9111016e152c63385450afe435c813869d097e0704479830b21b21b5c52c4043802603cc2f08a19141e096c5084041807a004c02840278c1e009c401403380d60be406b81a715f60fa200fc01f04e500b622482810169007e23780130e9e000c01385e1003e2852013c60f000e0e9c40385b7053e00742a58102803f5184593920c802b18fc21f882880270054012801304e5006e119808d010d004e009801501d21d3c00d84350121006e0138013002a006c38f80348037001c00d8013002a007c3a78003004e183c40383cb005a19148a38087046a027c02480dd269a019ca73402d8006001c00a801b0026007c34d80471599009e00980031a1e031a00fc0410149004e00190f90026000c00d8015000e1d3c18b8061003e561c46a8010802709cc00a80330006001c3a783170c1e007c2768013100e0f2c01389311599004e0018015003e0c5c3a7801b0bda001c009802d0086021c60987b92cfa4a940b693448027005456680150066297400383170e9e004c541842d0f3100ce001801b0bda0054003803312fe01040718e0f021a02cc54985dd06e5007e00a80c48037000c00a80e9155a176409f4015800e00543e5801f0552004c003801b00ae09f400a8029028a0af416982b7000618142ec8d030b6e440425b80e1055e02e404340e185ae1bec59b868f29b2082c5bc830d0dae1e4421c401f802a001c3e5801e800b001426f40df800a0a4a02ec00503b9000602e800081bb561400040d987de000206ad4cf0001034667a8000819b0dd400040cb97a20002063d5c50001030633c80008177224400040b98986000205ad053000102c68728000814f446c00040a39016000204fd1e1000102661d58000812f2d940004095a26e0002049c9bd0001023ea7d8000811b5454000408ba54e0002040cd7d000101fe4e4800080f300144d74077a15e000203ac005062501ce002888880e32d2c000406f9a320002035cbcb000101a61c4800080cf031c0004063866e000202dc339000101661fd800080a70ff4000404d87e60002024c1ef000100fe1ca8000807b0e2c0004033871a0002016c3990001007e001860f01d2200c3a781c90002006c07d935c8037001c00a87cb00360aa400a802906b6001c0a282bd05a60a1c001801f055e2ddc082401f80260adc16b8007074e1bcca6c86050cae17642db87fd1a06440425f81b310be228c0a5401b805a005600080150036007c38381910119007e01f82af00060a9400a805704fa004c15b80e9229e41b45fb86b3113a007c1c982bd210a4b0c18680d8803f)) (q (ReplayFast.packedGroup 6 0x1c04d8001056601bc2af808b0026002c00a834101910056003807b00010046005806d0009002e0058001000a1bc404d8971000e0acc3bc808b0026530402980cb031e004491b938080231b6c000400b8006183c5de8e470001002675d8001800a001c005800300020abc37d86f9004a09f415180150c0a1f2c1544001800e002c00180050026002406d8029028a004468780008023002c002802f01b50026001800901360064020860f0bee0f2c00840198016000c3078009000e01c40098029028a00c40104015801600240038071002600c404d801b00232c24031400b80120014003800b055e0a9437d86f9004a09f415180710196028c18e8393104d002e00480050016004406d809b0082000c30780150bee0f2c56680d505fd005600286f1000e3824584808a8023002c004869b000a00545f180030c1e004400e85b9100e00641f3803e803b001400980510bc2060a008c0110009005600580090026000c00a920d0c1e0074010c5b90166343c068401d800a1bc40928008802b002404d80050de2006c03186bd016612dc2de8009000e026c00d80630146005400286f10c0617ac0438d5b043613fc061401b800a1bc4003805900a602aa00ac01328c20024065809b000a1bc44e5800b0652471430c84d680234a7c561400b800a0024003807101a6036c02580090066002c002800700e211bc00983a70076518430c802b111a201c401829f017a000a005c009000e01c400d40098016002405080132532001439180030c1e09942db85f721f200542a586a3053e319a005c005009e1bcc0284009800a0a1c37982ae800b008400380090022051400580050026021c03f83a32cea48da008c0050022002e00e800b0049008600980070012001402680972982027a005c01d0012000c0028013000e00a4005814500421f2c3bd8261004f014c02140218026007415885e1000e0024014814501fa0af416982af00062cdc185800b056e00143e582a9007a18142db84b701c2036413e401d800e002400180050026007401081450bee0f2c06880b329820f0c23092a501ce03e401396952419009e00380090006008400e8145002617dc1e58005220e0342010c01d000e0014009804502760344a6096a4803b001c00490f50042001c005846f0006004c1d3946121f2183c50a8107100e16dc434801d00f100860048003000e43e43a7872f008e59f2005c02f0013002c01280130016008415e800500120a943838027056e0e4c413878d000642641548023804643dc58d820103a6026c17a40278e0e004c15885e1054a0b5c00383a708de007c169800302ce0aa40078034804300240058005004a005e00387070596116c2414009801600940058009057a0abc1528005000e005c15b839318ca209c169878d2d621cba00bc01300160ac400482bd055e0a940028007009a01c413e831b04165ac40168003002e214402582a30ce60b8c74b83e9083a4e92004c00b055e0a940028033056e004c158906d0676001c1d3803705a61a3c6418c9b166a427c218807d0e9a1f6c45f88f7166e07040398271001202dc05690eb09b9002e0058005002600840138084808b00dc0024027800a0d7c00981731eb10086009800700e200cc71d400b8042000c0058acd0092009a005c0030026001400580950c1e200c2db874f0ded00fe01f804480933c0c0099299158a00fe094819b19b2396a010c0050022002a00fc0211df61c1c3b287a11e0e1d143748def224500460038013010e00dc0f5807f011a0a0c11483a3013200440268629248e050c053400b803e002c566401f807e007c0058005000e0e9c9d0934908de01c4001802b0c1e17dc87c80151eee041c03c403f8e46002c002869b000600fc0098973150645bc88880458c1e17dc87c81b90b6d00fe001800b08de009e009916f004d007e0058acd000a00e45418abf007e25cc00f403f800a00dc5624039802601a402240378026001c01c876f010e01dc03f808d069e365200fcb0d22221a3c59a909f08620152005c01f000a004c01f803712f62b0c50c804915922a1c347911100162984a6c8657007a01543c886d11b3615bc26d8e550e6d01563c587eb19b2200c4028621125500f600981850856022402a847a8017007c002803f006e2a1c0098a1922222b24561804912f6001c1d3833b0006183c7f58803011e2cdc05b8cd913f600f403988ef1466002c0dd96470382349c86c4037806e000a02ac3cb008702cc0684037800a1a6c30785f721f23ddc14f80552222010c2f085b70a9600dc6334043802628440218a1280ab004c079802680871e3c836826e807f1d940038039810e23549da80dc8067001c0268013191602c200fc46f000a007c01380028057004c00383a7143228442028a12803f004c003946100964832002c01f000a009200ac5e10af90016009801f0562178400380050052051407e8003057a0b4c681835b050e00bc3e582b705520e7413086050a0604da002c01f004a007c1438013056200ac1698c890bc20b5c002827d09c2005424f80bf0066000a00ac03f0072007c1528015056e00ac1698b0d050e26d43c588270aea0e4cb8082a2807f007c00a82b7147a0a92002c039003e0a9400a82b700260ac401582d3161a0a1c644835b0706178416b8007074e08e402a8b851052) (ReplayFast.packedGroup 3 0x24012801300120004003800b001a000c3e580290552051400280cd0ef6009c8e140058012003400087a9000a1bc46f982e8801b004c00482b100160adc00080050de20a9400680031ada0aa400b8393104e1e34011400d8012000400282e9050e1bfc006400b800a00040058009000e01c413e87050546000c16b8013012a0e9c33282a508de00e400f82d302ce003c154400b8006002400380010cca0a94026846f00260b5c00283a705d20a1c37f809505460554154816702b9002600080050de2004c00480950006183c041880280130284005800505fa0024ac6400b8022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438090 : (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) p2438090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h42 h56 h58 h59 h60 h61 h64 h105 h107 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,Z4016,Z898,Z898⟩,Z1516,(R (R (R Z2302 u41 41) u61 61) u173 173)⟩,⟨⟨(R u71 Z302 71),Z3380,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z4097,Z1045,Z1045⟩,(R (R Z1613 u64 64) u160 160),Z2485⟩,⟨⟨Z556,Z3668,Z556,Z556⟩,(R u57 Z1220 57),(R Z1824 u164 164),(R u60 Z2662 60)⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,(R u60 Z1393 60),(R u71 Z1994 71),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3211,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z4035,Z929,Z929⟩,Z1535,(R u42 Z2346 42)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3443,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1079 u150 150),(R (R Z4136 u56 56) u109 109),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1634,Z2551⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,Z1286,Z1852,(R Z2699 u124 124)⟩,⟨⟨Z775,Z3956,Z775,Z775⟩,(R Z1425 u124 124),Z2043,Z2833⟩⟩,⟨⟨⟨Z164,Z3293,Z164,Z164⟩,⟨Z958,Z4056,Z958,Z958⟩,Z1555,(R Z2404 u43 43)⟩,⟨⟨(R u42 Z437 42),Z3517,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u7 Z1122 7),Z4156,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u42 Z1704 42),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1336,(R u6 Z1915 6),Z2729⟩,⟨⟨(R u1 Z806 1),Z3978,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1476 u89 89) u125 125),(R u107 (R u105 Z2197 105) 107),Z2853⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z999,Z4076,Z999,Z999⟩,Z1576,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u107 Z507 107),Z3609,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1158,(R Z1772 u43 43),Z2630⟩,⟨⟨(R u7 Z697 7),(R Z3922 u109 109),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1376,(R u70 Z1951 70),(R Z2777 u56 56)⟩,⟨⟨Z863,(R Z3998 u109 109),Z863,Z863⟩,Z1493,(R u60 (R u42 Z2239 42) 60),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z4020,Z905,Z905⟩,Z1520,Z2332⟩,⟨⟨(R u71 Z310 71),Z3386,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),(R Z4104 u109 109),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1617,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,(R u57 Z1229 57),Z1829,Z2676⟩,⟨⟨Z749,Z3944,Z749,Z749⟩,Z1402,(R u71 Z2002 71),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z4041,Z937,Z937⟩,Z1539,(R (R Z2376 u106 106) u109 109)⟩,⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1093 70),Z4141,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z633,Z3824,Z633,Z633⟩,(R (R Z1294 u58 58) u154 154),Z1866,Z2704⟩,⟨⟨Z784,Z3964,Z784,Z784⟩,Z1430,Z2051,Z2837⟩⟩,⟨⟨⟨Z190,Z3300,Z190,Z190⟩,⟨(R Z973 u148 148),Z4061,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1562,Z2416⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3545,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2606⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨(R Z814 u145 145),Z3982,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1480 u89 89) u125 125),(R u107 Z2203 107),Z2857⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4082,Z1003,Z1003⟩,Z1584,Z2464⟩,⟨⟨Z527,Z3633,Z527,Z527⟩,(R Z1186 u56 56),(R u107 Z1789 107),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z704 7),Z3926,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1380,(R u7 Z1965 7),Z2782⟩,⟨⟨Z873,Z4002,Z873,Z873⟩,Z1499,(R u60 Z2243 60),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3200,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z916,Z4026,Z916,Z916⟩,Z1526,(R u42 Z2336 42)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3415,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4108,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1622,(R u57 Z2502 57)⟩,⟨⟨Z579,Z3754,Z579,Z579⟩,(R u57 Z1235 57),Z1837,Z2683⟩,⟨⟨Z758,Z3948,Z758,Z758⟩,Z1407,Z2011,Z2818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3247,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z4046,Z947,Z947⟩,Z1544,Z2382⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3488,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),Z2580⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1317 u89 89) u122 122),(R Z1876 u5 5),Z2712⟩,⟨⟨Z790,Z3968,Z790,Z790⟩,Z1445,Z2061,Z2841⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3310,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4065,Z980,Z980⟩,Z1566,(R Z2432 u109 109)⟩,⟨⟨Z475,Z3550,Z475,Z475⟩,(R u71 Z1144 71),(R (R Z1744 u97 97) u106 106),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1354,(R u70 Z1938 70),Z2758⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3986,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1484,(R u107 Z2214 107),Z2889⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3352,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1025 u5 5),(R Z4086 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1590,Z2471⟩,⟨⟨Z538,Z3644,Z538,Z538⟩,Z1198,Z1803,Z2647⟩,⟨⟨(R u71 Z720 71),Z3930,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u60 Z1385 60),(R u7 Z1973 7),Z2786⟩,⟨⟨Z882,Z4006,Z882,Z882⟩,Z1506,Z2267,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3207 u122 122) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z4031,Z924,Z924⟩,Z1531,(R u42 Z2341 42)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3424,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),(R Z4132 u109 109),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,Z2511⟩,⟨⟨Z599,Z3810,Z599,Z599⟩,Z1274,Z1848,Z2692⟩,⟨⟨Z768,Z3952,Z768,Z768⟩,Z1415,(R Z2035 u56 56),Z2823⟩⟩,⟨⟨⟨Z141,(R (R Z3260 u123 123) u125 125),Z141,Z141⟩,⟨Z951,Z4050,Z951,Z951⟩,Z1549,Z2390⟩,⟨⟨(R u42 Z428 42),Z3498,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u7 Z1113 7),Z4151,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u42 Z1695 42),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1321 u122 122),(R (R (R Z1904 u69 69) u97 97) u109 109),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),(R Z3972 u56 56),(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2846⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3315 u124 124),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z4071,Z989,Z989⟩,Z1571,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z496 u43 43),Z3581,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1152 71),Z1752,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),Z3914,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1946 70),Z2762⟩,⟨⟨Z854,Z3990,Z854,Z854⟩,Z1488,(R u60 (R u42 Z2235 42) 60),Z2893⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3373,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1037,(R Z4093 u109 109),Z1037,Z1037⟩,(R (R Z1609 u64 64) u160 160),Z2479⟩,⟨⟨(R Z552 u140 140),Z3661,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1207,Z1812,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1389,(R u7 Z1978 7),Z2791⟩,⟨⟨Z892,Z4012,Z892,Z892⟩,Z1511,(R (R (R Z2297 u41 41) u61 61) u173 173),Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z4017,Z900,Z900⟩,Z1517,Z2329⟩,⟨⟨(R u71 Z303 71),Z3382,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,(R Z4098 u56 56),Z1048,Z1048⟩,Z1614,Z2486⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,(R u57 Z1223 57),(R Z1825 u164 164),Z2663⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,(R u60 Z1394 60),(R u71 Z1997 71),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3231,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z4036,Z931,Z931⟩,Z1536,(R u42 Z2348 42)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3445,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4138 u109 109),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,Z2553⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3818,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1291 u58 58) u154 154),Z1857,Z2700⟩,⟨⟨Z777,(R Z3961 u109 109),Z777,Z777⟩,(R Z1426 u124 124),Z2045,Z2834⟩⟩,⟨⟨⟨Z187,Z3294,Z187,Z187⟩,⟨Z963,Z4057,Z963,Z963⟩,Z1558,(R u107 Z2413 107)⟩,⟨⟨(R u42 Z440 42),Z3519,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u7 Z1124 7),Z4157,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2594⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1339,(R u6 Z1918 6),Z2730⟩,⟨⟨(R u1 Z808 1),Z3979,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1477 u89 89) u125 125),(R u107 (R u105 Z2198 105) 107),Z2854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4077,Z1000,Z1000⟩,Z1578,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u107 Z510 107),Z3610,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1163,(R u107 Z1777 107),Z2639⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1377,Z1952,(R Z2779 u56 56)⟩,⟨⟨Z866,Z3999,Z866,Z866⟩,Z1494,(R u60 Z2240 60),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,(R Z4023 u109 109),Z907,Z907⟩,Z1522,Z2333⟩,⟨⟨(R u71 Z311 71),Z3388,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4105,Z1057,Z1057⟩,Z1618,(R u57 Z2496 57)⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,(R u57 Z1231 57),Z1832,Z2677⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,Z1403,(R u71 Z2003 71),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,Z4042,Z939,Z939⟩,Z1540,(R (R Z2377 u106 106) u109 109)⟩,⟨⟨(R u1 Z379 1),Z3471,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4142,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z635 6),Z3825,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1295 u58 58) u154 154),Z1869,Z2706⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,Z1431,Z2054,Z2838⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3304,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z975 u148 148),Z4062,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1563,Z2418⟩,⟨⟨(R (R Z471 u73 73) u106 106),Z3546,(R (R Z471 u73 73) u106 106),(R (R Z471 u73 73) u106 106)⟩,⟨(R u7 Z1130 7),(R Z4163 u56 56),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2607⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3983,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,(R u107 (R u105 Z2207 105) 107),Z2858⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1585,Z2468⟩,⟨⟨Z528,Z3635,Z528,Z528⟩,(R Z1187 u56 56),(R Z1795 u97 97),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3927,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1381,(R u7 Z1967 7),Z2783⟩,⟨⟨Z875,Z4003,Z875,Z875⟩,Z1500,(R u107 Z2254 107),Z2903⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3204,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z919,Z4027,Z919,Z919⟩,Z1528,Z2337⟩,⟨⟨Z315,Z3417,Z315,Z315⟩,⟨(R u6 Z1067 6),(R Z4109 u56 56),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1623,(R u57 Z2503 57)⟩,⟨⟨Z580,Z3756,Z580,Z580⟩,Z1237,Z1839,Z2685⟩,⟨⟨Z760,Z3949,Z760,Z760⟩,Z1409,Z2016,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3257,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z4047,Z948,Z948⟩,Z1545,Z2384⟩,⟨⟨Z421,Z3489,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),Z2583⟩,⟨⟨(R u6 Z644 6),Z3895,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1318 u89 89) u122 122),Z1881,Z2713⟩,⟨⟨Z791,Z3969,Z791,Z791⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2132 42),Z2843⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3311 u124 124),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,(R Z4068 u109 109),Z981,Z981⟩,Z1567,Z2435⟩,⟨⟨Z477,Z3555,Z477,Z477⟩,(R u71 Z1146 71),(R Z1745 u106 106),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1365,(R u70 Z1940 70),Z2759⟩,⟨⟨Z845,Z3987,Z845,Z845⟩,Z1485,(R (R u107 Z2221 107) u123 123),Z2890⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3353,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1595,Z2474⟩,⟨⟨(R Z548 u140 140),Z3645,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1200,Z1804,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z721 71),(R Z3931 u56 56),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1386,(R u7 Z1974 7),Z2787⟩,⟨⟨Z884,(R Z4007 u56 56),Z884,Z884⟩,Z1508,Z2278,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3208 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4032,Z925,Z925⟩,Z1532,(R u42 Z2342 42)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3425,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4133 u109 109),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,Z2541⟩,⟨⟨(R Z601 u5 5),Z3811,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1275,Z1849,(R Z2695 u124 124)⟩,⟨⟨Z769,Z3953,Z769,Z769⟩,Z1418,Z2038,Z2824⟩⟩,⟨⟨⟨Z161,(R Z3261 u125 125),Z161,Z161⟩,⟨Z952,Z4051,Z952,Z952⟩,Z1550,Z2392⟩,⟨⟨(R u42 Z431 42),Z3500,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1116 7),Z4152,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1322,Z1905,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z800 1),Z3975,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2847⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3316 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4072,Z992,Z992⟩,Z1572,(R Z2457 u176 176)⟩,⟨⟨(R Z499 u43 43),Z3598,(R Z499 u43 43),(R Z499 u43 43)⟩,(R u71 Z1153 71),Z1758,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3915,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1373 u123 123),(R u70 Z1947 70),Z2770⟩,⟨⟨Z856,Z3991,Z856,Z856⟩,Z1490,(R u42 Z2236 42),Z2894⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3375,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1039,Z4094,Z1039,Z1039⟩,(R (R Z1610 u64 64) u160 160),Z2482⟩,⟨⟨(R Z553 u140 140),Z3663,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1210,(R Z1820 u164 164),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z729 71),Z3937,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u60 Z1390 60),(R u71 Z1988 71),Z2792⟩,⟨⟨Z894,Z4013,Z894,Z894⟩,Z1512,(R (R (R Z2299 u41 41) u61 61) u173 173),(R u57 Z2927 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z902,Z4018,Z902,Z902⟩,Z1518,(R u42 Z2330 42)⟩,⟨⟨(R u71 Z308 71),Z3384,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4100,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,Z2487⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,(R u57 Z1225 57),Z1826,(R u60 Z2667 60)⟩,⟨⟨Z745,Z3942,Z745,Z745⟩,(R u60 Z1395 60),(R u71 Z1999 71),Z2802⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,(R Z4039 u109 109),Z933,Z933⟩,Z1537,Z2369⟩,⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),(R Z4139 u109 109),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2554⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3821,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R (R Z1292 u58 58) u154 154),Z1860,Z2701⟩,⟨⟨Z778,(R Z3962 u109 109),Z778,Z778⟩,(R Z1427 u124 124),Z2048,Z2835⟩⟩,⟨⟨⟨Z188,Z3298,Z188,Z188⟩,⟨Z970,Z4058,Z970,Z970⟩,Z1560,(R u107 Z2414 107)⟩,⟨⟨Z442,Z3522,Z442,Z442⟩,⟨(R u7 Z1126 7),(R Z4158 u56 56),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u42 Z1707 42),Z2598⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3980,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1478 u125 125),(R u107 (R u105 Z2200 105) 107),Z2855⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1579,Z2462⟩,⟨⟨(R u107 Z519 107),Z3611,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1168,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1378,Z1958,Z2780⟩,⟨⟨Z868,Z4000,Z868,Z868⟩,Z1496,Z2241,Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3198,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z909,Z4024,Z909,Z909⟩,Z1523,(R u42 Z2334 42)⟩,⟨⟨(R u71 Z312 71),Z3390,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4106,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1620,(R u57 Z2497 57)⟩,⟨⟨Z577,Z3750,Z577,Z577⟩,(R u57 Z1232 57),Z1833,Z2679⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,Z1404,(R u71 Z2004 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,Z4043,Z942,Z942⟩,Z1541,(R (R Z2378 u106 106) u109 109)⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),(R Z4143 u56 56),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1312,(R Z1874 u5 5),Z2707⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,Z1434,Z2059,Z2839⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3305,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z976 u148 148),Z4063,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1564,(R u107 Z2425 107)⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3547,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨(R u71 Z1139 71),(R Z4164 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1741 u97 97) u106 106),Z2610⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1925 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3984,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1482,(R u107 (R u105 Z2209 105) 107),Z2887⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4084,Z1013,Z1013⟩,Z1586,Z2469⟩,⟨⟨Z532,Z3641,Z532,Z532⟩,Z1194,Z1799,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3928,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u60 Z1382 60),(R u7 Z1968 7),Z2784⟩,⟨⟨Z876,Z4004,Z876,Z876⟩,Z1502,(R u107 Z2256 107),Z2904⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3205 u122 122) u125 125),Z35,Z35⟩,⟨Z921,(R Z4028 u56 56),Z921,Z921⟩,Z1529,Z2339⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3420,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4111,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1624,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,Z1269,Z1846,Z2686⟩,⟨⟨Z761,Z3950,Z761,Z761⟩,Z1412,Z2022,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z4048,Z949,Z949⟩,Z1546,Z2385⟩,⟨⟨Z424,Z3491,Z424,Z424⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1661 u41 41) u161 161),Z2586⟩,⟨⟨(R u6 Z647 6),Z3896,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1319 u89 89) u122 122),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2716⟩,⟨⟨Z792,Z3970,Z792,Z792⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2135 42),Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3312 u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,Z4069,Z983,Z983⟩,Z1569,Z2439⟩,⟨⟨Z480,Z3557,Z480,Z480⟩,(R u71 Z1148 71),Z1746,(R Z2617 u179 179)⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1941 70),Z2760⟩,⟨⟨Z847,Z3988,Z847,Z847⟩,Z1486,Z2223,Z2891⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3355,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1028 u5 5),Z4089,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1599,Z2475⟩,⟨⟨(R Z550 u140 140),Z3647,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1202,Z1806,Z2650⟩,⟨⟨(R u71 Z723 71),(R Z3932 u56 56),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1387,(R u7 Z1976 7),Z2788⟩,⟨⟨Z886,(R Z4008 u56 56),Z886,Z886⟩,Z1509,Z2280,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z4033,Z926,Z926⟩,Z1533,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3427,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1076 6),(R Z4134 u109 109),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1630,Z2547⟩,⟨⟨(R Z602 u5 5),Z3813,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1277,Z1850,(R Z2697 u124 124)⟩,⟨⟨Z771,Z3954,Z771,Z771⟩,(R Z1423 u124 124),Z2040,(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z162,(R (R Z3263 u123 123) u125 125),Z162,Z162⟩,⟨Z954,(R Z4054 u109 109),Z954,Z954⟩,Z1552,Z2396⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4153,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u42 Z1698 42),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1327,(R u6 Z1912 6),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z3976,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1456,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z994,(R Z4073 u56 56),Z994,Z994⟩,Z1573,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z500 u43 43),Z3599,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1155 71),(R Z1768 u43 43),Z2626⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1949 70),Z2771⟩,⟨⟨Z858,Z3992,Z858,Z858⟩,Z1491,(R u60 (R u42 Z2237 42) 60),Z2895⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3376,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z4095,Z1041,Z1041⟩,(R (R Z1611 u64 64) u160 160),Z2483⟩,⟨⟨Z554,Z3665,Z554,Z554⟩,Z1212,(R Z1821 u164 164),Z2657⟩,⟨⟨(R u71 Z730 71),Z3938,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u60 Z1391 60),(R u71 Z1991 71),Z2793⟩,⟨⟨Z896,Z4014,Z896,Z896⟩,Z1513,(R (R Z2300 u61 61) u173 173),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z4019,Z903,Z903⟩,Z1519,Z2331⟩,⟨⟨(R u71 Z309 71),Z3385,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4101,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,(R u57 Z2490 57)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R u57 Z1226 57),Z1828,Z2674⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,Z1396,(R u71 Z2000 71),Z2803⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z88,Z88⟩,⟨Z935,Z4040,Z935,Z935⟩,Z1538,Z2371⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1091 70),Z4140,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2560⟩,⟨⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z3823,(R (R (R Z632 u69 69) u73 73) u109 109),(R (R (R Z632 u69 69) u73 73) u109 109)⟩,(R (R Z1293 u58 58) u154 154),Z1863,Z2703⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1428,Z2049,Z2836⟩⟩,⟨⟨⟨Z189,Z3299,Z189,Z189⟩,⟨(R Z972 u148 148),(R Z4059 u56 56),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1561,(R u107 Z2415 107)⟩,⟨⟨Z459,Z3524,Z459,Z459⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u42 Z1710 42),Z2601⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1921 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1479 u89 89) u125 125),(R u107 Z2201 107),Z2856⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4081 u109 109),Z1002,Z1002⟩,Z1581,Z2463⟩,⟨⟨(R Z521 u73 73),Z3613,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1174,(R u107 Z1780 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3925,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1379 60),(R u7 Z1962 7),Z2781⟩,⟨⟨Z870,Z4001,Z870,Z870⟩,Z1497,(R u60 Z2242 60),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3199,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4025,Z913,Z913⟩,Z1525,(R u42 Z2335 42)⟩,⟨⟨(R u71 Z313 71),Z3412,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4107,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1621,(R u57 Z2499 57)⟩,⟨⟨Z578,Z3753,Z578,Z578⟩,(R u57 Z1234 57),Z1835,Z2680⟩,⟨⟨Z755,Z3947,Z755,Z755⟩,Z1406,Z2005,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R Z4044 u56 56),Z945,Z945⟩,Z1543,(R (R Z2380 u106 106) u109 109)⟩,⟨⟨(R u1 Z385 1),Z3475,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1099 70),Z4145,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1316 u89 89),(R Z1875 u5 5),Z2710⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1440,Z2060,Z2840⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3306,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z977 u148 148),Z4064,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1565,(R u107 Z2427 107)⟩,⟨⟨Z474,Z3548,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4167,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1743 u97 97) u106 106),Z2613⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1353,(R u70 Z1935 70),Z2753⟩,⟨⟨(R u65 Z830 65),Z3985,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,(R u107 (R u105 Z2211 105) 107),Z2888⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3351,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4085,Z1019,Z1019⟩,Z1587,Z2470⟩,⟨⟨Z534,Z3642,Z534,Z534⟩,Z1196,Z1800,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3929,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u60 Z1384 60),(R u7 Z1971 7),Z2785⟩,⟨⟨Z880,Z4005,Z880,Z880⟩,Z1505,(R u107 Z2258 107),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z923,Z4030,Z923,Z923⟩,Z1530,(R u42 Z2340 42)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3422,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4112,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3773,Z596,Z596⟩,Z1272,Z1847,Z2689⟩,⟨⟨Z763,Z3951,Z763,Z763⟩,Z1413,(R Z2034 u56 56),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z4049,Z950,Z950⟩,Z1547,Z2386⟩,⟨⟨(R u42 Z425 42),Z3495,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1110,(R Z4149 u56 56),Z1110,Z1110⟩,Z1693,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z648 6),Z3897,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1320 u89 89) u122 122),(R (R (R Z1903 u69 69) u97 97) u109 109),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),(R Z3971 u56 56),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3313 u124 124),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z4070,Z984,Z984⟩,Z1570,Z2450⟩,⟨⟨Z486,Z3560,Z486,Z486⟩,(R u71 Z1150 71),Z1749,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1944 70),Z2761⟩,⟨⟨Z849,Z3989,Z849,Z849⟩,Z1487,(R u42 Z2234 42),Z2892⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3372,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1035,Z4090,Z1035,Z1035⟩,Z1601,Z2476⟩,⟨⟨(R Z551 u140 140),Z3651,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1204,Z1808,Z2651⟩,⟨⟨(R u71 Z726 71),Z3935,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u60 Z1388 60),(R u7 Z1977 7),Z2790⟩,⟨⟨Z889,Z4011,Z889,Z889⟩,Z1510,Z2285,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3210 u122 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4034,Z928,Z928⟩,Z1534,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4135 u109 109),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1633,Z2548⟩,⟨⟨(R Z604 u5 5),Z3816,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1280,Z1851,(R Z2698 u124 124)⟩,⟨⟨Z772,Z3955,Z772,Z772⟩,(R Z1424 u124 124),Z2042,(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z163,Z3292,Z163,Z163⟩,⟨Z957,Z4055,Z957,Z957⟩,Z1553,Z2398⟩,⟨⟨(R u42 Z434 42),Z3505,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u7 Z1120 7),(R Z4154 u56 56),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u42 Z1701 42),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z656 u142 142),Z3901,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1333,(R u6 Z1914 6),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z804 1),Z3977,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1462,(R (R (R u42 Z2143 42) u58 58) u170 170),Z2850⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z998,Z4075,Z998,Z998⟩,Z1575,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z506,Z3602,Z506,Z506⟩,(R u71 Z1156 71),(R Z1771 u43 43),Z2627⟩,⟨⟨(R u7 Z695 7),(R Z3921 u109 109),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1375,(R u70 Z1950 70),(R Z2776 u56 56)⟩,⟨⟨Z860,(R Z3997 u109 109),Z860,Z860⟩,Z1492,(R u42 Z2238 42),Z2896⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3378,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z4096,Z1043,Z1043⟩,(R (R Z1612 u64 64) u160 160),Z2484⟩,⟨⟨Z555,Z3666,Z555,Z555⟩,Z1213,(R Z1823 u164 164),(R u60 Z2661 60)⟩,⟨⟨(R u71 Z732 71),Z3939,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1392,(R u71 Z1993 71),Z2794⟩,⟨⟨Z897,Z4015,Z897,Z897⟩,Z1514,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438090 ok2438090)
