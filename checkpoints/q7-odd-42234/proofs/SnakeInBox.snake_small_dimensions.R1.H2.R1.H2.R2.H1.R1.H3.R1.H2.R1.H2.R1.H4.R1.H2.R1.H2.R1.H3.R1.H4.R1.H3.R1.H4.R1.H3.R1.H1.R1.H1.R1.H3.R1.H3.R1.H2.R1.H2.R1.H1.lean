import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144046262788374702) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 3244399) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 5973385241)) (node (node (lf 1433735) (lf 8255135803) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 15301910628) (lf 12684992677) (lf 12684992677)) (lf 96716463925156082222497824) (lf 17114587355)) (node (node (lf 31338296188951) (lf 3244303) (lf 31338296188951) (lf 31338296188951)) (node (lf 33538661834789) (lf 15704342545) (lf 33538661834789) (lf 33538661834789)) (lf 5973254153) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3506491) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 125356808634426) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 1071985919098699946))) (node (node (node (lf 1089541) (lf 132506789224625) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 3449251) (lf 128104984289447) (lf 128104984289447)) (lf 35738356244535) (lf 104576584825608357357961242)) (node (node (lf 1543675923) (lf 8523735103) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 1105944) (lf 16040468655) (lf 16040468655)) (lf 869298094524989600) (lf 14967087313)) (node (node (lf 120407194837147) (lf 3490073) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 1753112) (lf 846777897163571364) (lf 846777897163571364)) (lf 113813212455107) (lf 8121032805)) (node (node (lf 2886000675) (lf 3490121) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399019) (lf 119860995244116) (lf 34638710399019) (lf 34638710399019)) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 1368199) (lf 1859795) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 3473791) (lf 96218878664867) (lf 96218878664867)) (lf 96114251527134608856825886) (lf 51133398294605)) (node (node (lf 7748434236364146507923) (lf 8523817025) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783081) (lf 15301640199) (lf 106114751783081) (lf 106114751783081)) (lf 15235375299) (lf 827491)) (node (node (lf 4093878293) (lf 3227943) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091735) (lf 128654135607336) (lf 105015777091735) (lf 105015777091735)) (lf 6241755211) (lf 66528037642281)) (node (node (lf 55528894275619) (lf 3539285) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (lf 48933972369429) (lf 139104396091597))) (node (node (node (lf 1286277) (lf 136905775325369) (lf 1286277) (lf 1286277)) (node (lf 3020251173) (lf 11275378728) (lf 3020251173) (lf 3020251173)) (lf 140200551833759) (lf 139103053766861)) (node (node (lf 954848892909928580) (lf 3326211) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405331) (lf 12080021521) (lf 3691405331) (lf 3691405331)) (lf 1026937276495052932) (lf 59930162520133)) (node (node (lf 2214846487) (lf 3309873) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558569) (lf 139650057355316) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 59930564976683)) (node (node (lf 125906229469349) (lf 3539301) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860077) (lf 138555109113976) (lf 68723570860077) (lf 68723570860077)) (lf 972894631594852500) (lf 8523735147)))) (node (node (node (node (lf 548899) (lf 1974385) (lf 548899) (lf 548899)) (node (lf 819750800968704134) (lf 3457393) (lf 819750800968704134) (lf 819750800968704134)) (lf 139101174472885) (lf 136903762043093)) (node (node (lf 1695919) (lf 8389369917) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 16107217008) (lf 1433647) (lf 1433647)) (lf 106115691389105) (lf 14967038111)) (node (node (lf 84628054252200188107210772) (lf 3391763) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11363464596172608782372) (lf 16643981329) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12101532530699875680264) (lf 1044961022799544484)) (node (node (lf 35736342749209) (lf 3277119) (lf 35736342749209) (lf 35736342749209)) (node (lf 136902151184567) (lf 138550948364346) (lf 136902151184567) (lf 136902151184567)) (lf 14966972615) (lf 62129722712141))) (node (node (node (lf 565253) (lf 1085498367650955440) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 3187075) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211759) (lf 122610379350219)) (node (node (lf 1812127763) (lf 140204310388927) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 12080701492) (lf 12819226791) (lf 12819226791)) (lf 5570601027) (lf 14966988961)) (node (node (lf 102815008776339) (lf 3244315) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 16107044888) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 925801)) (node (node (lf 11208532131) (lf 3244363) (lf 11208532131) (lf 11208532131)) (node (lf 67624193450011) (lf 136353669906516) (lf 67624193450011) (lf 67624193450011)) (lf 6107586579) (lf 132507057873125))) (node (node (node (lf 237585) (lf 17114800375) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 3244417) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117051) (lf 68725718605853)) (node (node (lf 29139004465171) (lf 8389533761) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030833321) (lf 16107044871) (lf 132503030833321) (lf 132503030833321)) (lf 6778560579) (lf 876643)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 135802505322663) (lf 139649252048936) (lf 135802505322663) (lf 135802505322663)) (lf 7315529805) (lf 132506789388457)) (node (node (lf 55528894341157) (lf 3490139) (lf 55528894341157) (lf 55528894341157)) (node (lf 855787295844221098) (lf 128658162139236) (lf 855787295844221098) (lf 855787295844221098)) (lf 12544200349672429731860) (lf 9298240007368016167116))) (node (node (node (lf 1679517) (lf 136905708208312) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 12214902838) (lf 4094042157) (lf 4094042157)) (lf 9371810785588751483038) (lf 14832803997)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 12482723857) (lf 12550840499) (lf 12550840499)) (lf 581699) (lf 59930162274341)) (node (node (lf 6375596059) (lf 3424565) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 14362787894) (lf 66524279136297) (lf 66524279136297)) (lf 5436465223) (lf 109412288176132714901618730)) (node (node (lf 8412526037914533249156) (lf 3457383) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723839311925) (lf 119311441748119) (lf 69826438324271)))) (node (node (node (node (lf 1597573) (lf 132507192107217) (lf 1597573) (lf 1597573)) (node (lf 89462576903014139050622984) (lf 3424627) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139100905971869) (lf 1794139)) (node (node (lf 270353) (lf 16980476124) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 16912523388) (lf 3154468903) (lf 3154468903)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608667668) (lf 17046683665) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1663051) (lf 7449665575)) (node (node (lf 12953329823) (lf 3440961) (lf 12953329823) (lf 12953329823)) (node (lf 136901614280873) (lf 119859653066816) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 59930565189677))) (node (node (node (lf 1613957) (lf 1007667) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 3416479) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148527) (lf 122610245001371)) (node (node (lf 10403094675) (lf 140204243271870) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 12483354682) (lf 1450033) (lf 1450033)) (lf 13356277955) (lf 14564335777)) (node (node (lf 837756402579759250) (lf 3211553) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638307680279) (lf 98967321215016) (lf 34638307680279) (lf 34638307680279)) (lf 129207314800843) (lf 860201)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (node (lf 94905178115550791936065562) (lf 15302574180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14295916691) (lf 139104127639781))) (node (node (node (lf 368645) (lf 17114783927) (lf 368645) (lf 368645)) (node (lf 129205167055019) (lf 1106053) (lf 129205167055019) (lf 129205167055019)) (lf 140200686117039) (lf 12839492372788972978204)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 16912449543) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6778691653) (lf 7181459491)) (node (node (lf 12684894365) (lf 3162411) (lf 12684894365) (lf 12684894365)) (node (lf 9076626847213796245654) (lf 116560312827956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027432139) (lf 131957033566376)) (node (node (lf 95119098552483) (lf 3318163) (lf 95119098552483) (lf 95119098552483)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510330785941) (lf 9298226494919463764140))) (node (node (node (lf 385041) (lf 8389615723) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 12885991488) (lf 7315365933) (lf 7315365933)) (lf 35738356260913) (lf 139103053717661)) (node (node (lf 10256632915856606773254) (lf 3178765) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 14227767313) (lf 12282388643) (lf 12282388643)) (lf 113263053914246) (lf 13134568224772871192612)) (node (node (lf 10805829787) (lf 3359031) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023605) (lf 131953610063926) (lf 66524816023605) (lf 66524816023605)) (lf 6375989323) (lf 130307900137643)) (node (node (lf 2751782947) (lf 3391851) (lf 2751782947) (lf 2751782947)) (lf 95509714830349899919622172) (lf 9076798002144061571270) (lf 140203907735787)))) (node (node (node (node (lf 1335443) (lf 132507191877809) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 3252619) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9298023808194401632412) (lf 51133398212635)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 7449468967) (lf 1187847) (lf 7449468967) (lf 7449468967)) (lf 869299194305118384) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3375385) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996995733) (lf 12214255640) (lf 103915996995733) (lf 103915996995733)) (lf 58829979639883) (lf 1612349146718060582)) (node (node (lf 2617548835) (lf 3457347) (lf 2617548835) (lf 2617548835)) (node (lf 1116994424628740264) (lf 136352327729216) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 16174948559) (lf 62129722662989))) (node (node (node (lf 319495) (lf 1666398938913718322) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 3359103) (lf 58827831894059) (lf 58827831894059)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 12013723795) (lf 8523849849) (lf 12013723795) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 14228185172) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 13624729795) (lf 122060556337312)) (node (node (lf 1286173) (lf 3178789) (lf 1286173) (lf 1286173)) (node (lf 11437260579666835947542) (lf 116559507521576) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1053962173398212802) (lf 8121032805)) (node (node (lf 8338730055520019054755) (lf 3391829) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559963) (lf 16913186940) (lf 105016045559963) (lf 105016045559963)) (lf 14698569923) (lf 139104127639725))) (node (node (node (lf 9887797121271134814212) (lf 8120901689) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 1187973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 140200551866551) (lf 14832853149)) (node (node (lf 117108525670547) (lf 3252619) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 196625) (lf 3557187619) (lf 3557187619)) (lf 125908377182403) (lf 15772442819)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558581) (lf 128654940913716) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 61030211084363)) (node (node (lf 125905692565667) (lf 3391845) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311931) (lf 139653681234026) (lf 68723839311931) (lf 68723839311931)) (lf 121510330671253) (lf 69826572574827))) (node (node (node (lf 1302673) (lf 8523833435) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 1753221) (lf 15906218155) (lf 15906218155)) (lf 35738221944865) (lf 69825364451359)) (node (node (lf 963857191810515078) (lf 3293453) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6863008549520194945170) (lf 14630469649) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5436399685) (lf 128108474425509)) (node (node (lf 10671579287) (lf 3522871) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 105565599039546) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644900102929465414) (lf 1071986469458690250)) (node (node (lf 3691372583) (lf 3178861) (lf 3691372583) (lf 3691372583)) (lf 139101174472891) (lf 9076798002144061472918) (lf 140203907735727))))) (node (node (node (node (node (lf 286725) (lf 1080995317913600174) (lf 286725) (lf 286725)) (node (lf 100617059360931) (lf 3285391) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 66526426865689)) (node (node (lf 1695879) (lf 2072701) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 15704342533) (lf 15906218149) (lf 15906218149)) (lf 106115691421881) (lf 14967070879)) (node (node (lf 48930482233367) (lf 3260687) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 15704662122) (lf 29140480991253) (lf 29140480991253)) (lf 7046995977) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3522875) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 128655343566906) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 1941613))) (node (node (node (lf 73733) (lf 1085498367919587536) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 3473785) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244527) (lf 104576584825608357357895706)) (node (node (lf 1812111379) (lf 8523604031) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 11274616839) (lf 11745452199) (lf 11745452199)) (lf 1597507) (lf 14967087265)) (node (node (lf 102814874558611) (lf 3522841) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 14630469656) (lf 846777897163571348) (lf 846777897163571348)) (lf 120410416455883) (lf 860261)) (node (node (lf 3422871587) (lf 3539273) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 110016382146554406048989228))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 3506559) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 68725718605909)) (node (node (lf 1220629) (lf 8523751489) (lf 1220629) (lf 1220629)) (node (lf 132503030849705) (lf 15301927012) (lf 132503030849705) (lf 132503030849705)) (lf 8338874188302428700867) (lf 7181475939)) (node (node (lf 6241624093) (lf 3260711) (lf 6241624093) (lf 6241624093)) (node (lf 101717107859607) (lf 131952670539816) (lf 101717107859607) (lf 101717107859607)) (lf 7315497035) (lf 7584161833)) (node (node (lf 29140078370853) (lf 3359067) (lf 29140078370853) (lf 29140078370853)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (lf 46734814781461) (lf 139104396091565))) (node (node (node (lf 1417349) (lf 136904835801273) (lf 1417349) (lf 1417349)) (node (lf 4094009387) (lf 12080021509) (lf 4094009387) (lf 4094009387)) (lf 7084410014100092207262) (lf 139103053766813)) (node (node (lf 954862087049461892) (lf 3350935) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840803) (lf 12080783412) (lf 3959840803) (lf 3959840803)) (lf 8412670172895966150788) (lf 59930162520101)) (node (node (lf 4228128799) (lf 3326257) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558553) (lf 102266795671606) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 109412288176133265261609034)) (node (node (lf 125906229502117) (lf 3359079) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570860061) (lf 139654620758136) (lf 68723570860061) (lf 68723570860061)) (lf 990909030104334484) (lf 7449960527)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584194609) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 819750800901554310) (lf 3482023) (lf 819750800901554310) (lf 819750800901554310)) (lf 139101174472877) (lf 16711885015)) (node (node (lf 927837191354318982) (lf 68726792364093) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 16643981317) (lf 3288719403) (lf 3288719403)) (lf 106115691389089) (lf 17114587343)) (node (node (lf 84628054252196339615170568) (lf 3178773) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11363464596172608782356) (lf 16644186232) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12101532535097922191368) (lf 1062975421309026468)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 139650460008506) (lf 136901614297257) (lf 136901614297257)) (lf 16040714439) (lf 62129722712109))) (node (node (node (lf 1122437) (lf 1085497268139327664) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 3219847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356211743) (lf 122610379350171)) (node (node (lf 5570224147) (lf 140204310257855) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 12214255623) (lf 16040452263) (lf 16040452263)) (lf 5570617411) (lf 14832836817)) (node (node (lf 120407194820755) (lf 3277083) (lf 120407194820755) (lf 120407194820755)) (node (lf 1499191) (lf 16643981336) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 7584161833)) (node (node (lf 11476967587) (lf 3293515) (lf 11476967587) (lf 11476967587)) (node (lf 32439015923739) (lf 138552693194836) (lf 32439015923739) (lf 32439015923739)) (lf 14430150867) (lf 139104396091627))) (node (node (node (lf 368657) (lf 16712130775) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 57349) (lf 129205167038635) (lf 129205167038635)) (lf 106115691372719) (lf 68725718556749)) (node (node (lf 46732801122323) (lf 8121098305) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607917) (lf 16107233392) (lf 132504104607917) (lf 132504104607917)) (lf 55531042021443) (lf 811075)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 100067638165556) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241755205) (lf 136904835899561)) (node (node (lf 88253503491431971867082756) (lf 3277149) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 855787295844221082) (lf 131956697071716) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544182333624451366932) (lf 9298240007368016167084))) (node (node (node (lf 1679533) (lf 1121531562716496056) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 12482723845) (lf 7315267629) (lf 7315267629)) (lf 9371810785588483047582) (lf 16980353229)) (node (node (lf 30238650343447) (lf 3514795) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 12483436602) (lf 12148170915) (lf 12148170915)) (lf 647239) (lf 13134568226422340206660)) (node (node (lf 4228112407) (lf 3473717) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136281) (lf 119858981978166) (lf 66524279136281) (lf 66524279136281)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 8412526040113556504708) (lf 3506535) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 68723839311901) (lf 122610110881943) (lf 8523735119)))) (node (node (node (node (lf 1204359) (lf 132507192107185) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582308) (lf 3473779) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7084401006900703232156) (lf 52233044189211)) (node (node (lf 401425) (lf 16980476092) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 17046683653) (lf 4228243499) (lf 4228243499)) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 32437673631771) (lf 3227927) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447603) (lf 17046839422) (lf 103916265447603) (lf 103916265447603)) (lf 58829174317131) (lf 1612349146718289990)) (node (node (lf 12953329821) (lf 3522881) (lf 12953329821) (lf 12953329821)) (node (lf 136902151184553) (lf 125357211287616) (lf 136902151184553) (lf 136902151184553)) (lf 12396716465226540220432) (lf 68726792478797))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 3441021) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 34638576148511) (lf 999920078253867210)) (node (node (lf 12013707411) (lf 140204243140798) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605737) (lf 12885426183) (lf 35737416605737) (lf 35737416605737)) (lf 13624713411) (lf 122060556402896)) (node (node (lf 981871590655615122) (lf 3244321) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 30239992635415) (lf 100066832859176) (lf 30239992635415) (lf 30239992635415)) (lf 129207314768067) (lf 66528037642341)) (node (node (lf 12013854883) (lf 3244369) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124557991190806554) (lf 15705227370) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14698602707) (lf 130307900350669))) (node (node (node (lf 630789) (lf 16577650871) (lf 630789) (lf 630789)) (node (lf 129205167022243) (lf 139269) (lf 129205167022243) (lf 129205167022243)) (lf 140200686117023) (lf 14832853205)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 16912539772) (lf 1466419) (lf 1466419)) (lf 55531042086981) (lf 15772459235)) (node (node (lf 14832378013) (lf 3195179) (lf 14832378013) (lf 14832378013)) (node (lf 9076653869361651826838) (lf 14362771508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13758980293) (lf 136355080077480)) (node (node (lf 99517145063587) (lf 3342687) (lf 99517145063587) (lf 99517145063587)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 121510599237829) (lf 9298240007367613317292))) (node (node (node (lf 647185) (lf 8389615707) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 14227767301) (lf 11879686315) (lf 11879686315)) (lf 4362592317) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 14228267092) (lf 12282388627) (lf 12282388627)) (lf 117661100425350) (lf 13134568226422339960868)) (node (node (lf 10805829783) (lf 3408183) (lf 10805829783) (lf 10805829783)) (node (lf 31339638497305) (lf 136351656640566) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 131407411962027)) (node (node (lf 3154452519) (lf 3441003) (lf 3154452519) (lf 3154452519)) (lf 106115557187765) (lf 8191327264458147414166) (lf 132507192090831)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 3375481) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9298010295745849426076) (lf 52232909905995)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 1105937) (lf 11879702699) (lf 11879702699)) (lf 869299194305118368) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3408153) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 99517816152213) (lf 12482723864) (lf 99517816152213) (lf 99517816152213)) (lf 58829979607107) (lf 1612349146315407398)) (node (node (lf 2885984291) (lf 3375433) (lf 2885984291) (lf 2885984291)) (node (lf 1116998273120780456) (lf 138551351017536) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16174948557) (lf 62129722662957))) (node (node (node (lf 581639) (lf 2023651) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 3383707) (lf 58827831861283) (lf 58827831861283)) (lf 69823216672815) (lf 990912328639266970)) (node (node (lf 14161207443) (lf 8523849841) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 1753095) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14161600707) (lf 122060287901856)) (node (node (lf 2214830107) (lf 3195173) (lf 2214830107) (lf 2214830107)) (node (lf 11437233557518980268054) (lf 14362673192) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1679437) (lf 66527500738601)) (node (node (lf 1351717) (lf 3424597) (lf 1351717) (lf 1351717)) (node (lf 103916399648939) (lf 17047404670) (lf 103916399648939) (lf 103916399648939)) (lf 14698569875) (lf 139104396091621))) (node (node (node (lf 1286289) (lf 1693419987324829752) (lf 1286289) (lf 1286289)) (node (lf 1053944579064422562) (lf 196613) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 117110136283283) (lf 3260675) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 1187864) (lf 3557187603) (lf 3557187603)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813353) (lf 131953475846196) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 61030211084331)) (node (node (lf 125906229436579) (lf 3424613) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504365) (lf 136355548954736) (lf 33539064504365) (lf 33539064504365)) (lf 990910679573217476) (lf 8523751535))) (node (node (node (lf 1433745) (lf 8523833403) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 14630469637) (lf 11879686309) (lf 11879686309)) (lf 4362575921) (lf 1576312102422429726)) (node (node (lf 963870385950048390) (lf 3326221) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 14630920282) (lf 1482805) (lf 1482805)) (lf 5973270597) (lf 130307497681093)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 116560715481146) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 88858040197222780681601030) (lf 3244397) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 9076798001593970114710) (lf 140203773485263))))) (node (node (node (node (node (lf 548869) (lf 1144046262788145326) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 3309935) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557138605) (lf 8120901657)) (node (node (lf 1433759) (lf 8389501021) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 15704563818) (lf 15906349229) (lf 15906349229)) (lf 106115691421873) (lf 14967038159)) (node (node (lf 48932092846103) (lf 3293455) (lf 48932092846103) (lf 48932092846103)) (node (lf 31339638464533) (lf 16107044881) (lf 31339638464533) (lf 31339638464533)) (lf 12101532535098593296452) (lf 1062977070778040516)) (node (node (lf 8191210140627843104918) (lf 3178813) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297269) (lf 131953878499386) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 62129722712165))) (node (node (node (lf 172037) (lf 1085498367919587504) (lf 172037) (lf 172037)) (node (lf 101716705222821) (lf 3506553) (lf 101716705222821) (lf 101716705222821)) (lf 35738356244511) (lf 104576584816600607743361050)) (node (node (lf 3422724115) (lf 14093884496544365527102) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 11275395112) (lf 12819226795) (lf 12819226795)) (lf 4765294659) (lf 14967054545)) (node (node (lf 120407060603027) (lf 3162395) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 15301640216) (lf 828761849185206420) (lf 828761849185206420)) (lf 129206509478091) (lf 7047258153)) (node (node (lf 6644129827) (lf 3162443) (lf 6644129827) (lf 6644129827)) (node (lf 33539064422427) (lf 128657088397396) (lf 33539064422427) (lf 33539064422427)) (lf 5704933395) (lf 110016824881924623630434348))) (node (node (node (lf 2751668233) (lf 1728691) (lf 2751668233) (lf 2751668233)) (node (lf 129204361732267) (lf 3178881) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405487) (lf 51133398294557)) (node (node (lf 29138736029715) (lf 8389599345) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 15704342535) (lf 132504104607919) (lf 132504104607919)) (lf 1613893) (lf 6778806339)) (node (node (lf 85837127663781805736280084) (lf 3375401) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 135802102669463) (lf 136350717116456) (lf 135802102669463) (lf 135802102669463)) (lf 5436448837) (lf 8121032745)) (node (node (lf 55528357437477) (lf 3391835) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 48933972254741) (lf 139104127590605))) (node (node (node (lf 1679493) (lf 136905708339416) (lf 1679493) (lf 1679493)) (node (lf 7315234859) (lf 12080685108) (lf 7315234859) (lf 7315234859)) (lf 9371810785588751548590) (lf 14832804045)) (node (node (lf 954862087519248516) (lf 3416479) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959840787) (lf 12214255633) (lf 3959840787) (lf 3959840787)) (lf 1026937276964839556) (lf 59930430971941)) (node (node (lf 6375612447) (lf 3375413) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023607) (lf 105565330604086) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 109412288176133265261609002)) (node (node (lf 6641602578041397330052) (lf 3408231) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221977645) (lf 139654889193596) (lf 35738221977645) (lf 35738221977645)) (lf 990910679573102740) (lf 7449960495)))) (node (node (node (node (lf 1204357) (lf 111225344864161882050265136) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (lf 139101174472861) (lf 16711885013)) (node (node (lf 1187857) (lf 14020088513050138345532) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 16644087928) (lf 3288719399) (lf 3288719399)) (lf 106115691323553) (lf 17114587295)) (node (node (lf 84628054252200188107210760) (lf 3227925) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11363446580124630417428) (lf 16912449553) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12101532535098593296392) (lf 1062977070777794724)) (node (node (lf 10625612834976808796176) (lf 3375425) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115288703145) (lf 116561118134336) (lf 106115288703145) (lf 106115288703145)) (lf 16040845519) (lf 68726792478821))) (node (node (node (lf 1220741) (lf 1007715) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 3375485) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956087) (lf 121510733373595)) (node (node (lf 82814444134824463330082835) (lf 140203773386943) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 12214919222) (lf 16040583343) (lf 16040583343)) (lf 6644392003) (lf 14832836769)) (node (node (lf 120409073901723) (lf 3522845) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 16912449560) (lf 34638441930775) (lf 34638441930775)) (lf 120410416439491) (lf 991337)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (node (lf 94905178124558541550665770) (lf 139652204838996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698586323) (lf 132507057873101))) (node (node (node (lf 630801) (lf 16712130743) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 1105925) (lf 102816082649251) (lf 102816082649251)) (lf 106115691372703) (lf 68725718556701)) (node (node (lf 29139004497941) (lf 1729451534465237056) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607913) (lf 16643981319) (lf 132504104607913) (lf 132504104607913)) (lf 5704884293) (lf 811043)) (node (node (lf 14832345243) (lf 3506473) (lf 14832345243) (lf 14832345243)) (node (lf 9076653869361651925158) (lf 102266661453876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 88255274378863047984037892) (lf 3342685) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200348022960848916) (lf 8855504637150434525356))) (node (node (node (lf 918828892453732484) (lf 136904768684216) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 12483338298) (lf 4094009381) (lf 4094009381)) (lf 9371806279240076607646) (lf 16980353181)) (node (node (lf 30238650327059) (lf 3547567) (lf 30238650327059) (lf 30238650327059)) (node (lf 12148170899) (lf 12885426193) (lf 12148170899) (lf 12148170899)) (lf 5302181955) (lf 13134568226422340206628)) (node (node (lf 6375596055) (lf 3506485) (lf 6375596055) (lf 6375596055)) (node (lf 35737953542185) (lf 125356540198966) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 8412526040113757855876) (lf 3539303) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 122609976631447) (lf 8523735087)))) (node (node (node (node (lf 1335431) (lf 132507192074449) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 3506547) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9298023808194401697964) (lf 51133398278219)) (node (node (lf 663569) (lf 16980345020) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 17046741118) (lf 7449468971) (lf 7449468971)) (lf 106115288670369) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3277079) (lf 50031738724379) (lf 50031738724379)) (node (lf 101716973740197) (lf 11274616856) (lf 101716973740197) (lf 101716973740197)) (lf 58829979623499) (lf 1612349146718289958)) (node (node (lf 864779649745649808) (lf 3547567) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 864792845495992488) (lf 128655746220096) (lf 864792845495992488) (lf 864792845495992488)) (lf 14027448525) (lf 68726792478765))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 3473789) (lf 1400875) (lf 1400875)) (lf 69823216705591) (lf 8191345281055680184474)) (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446953) (lf 12886007872) (lf 62126769446953) (lf 62126769446953)) (lf 14161584323) (lf 999920078052524192)) (node (node (lf 981886983818403986) (lf 3359011) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638307581975) (lf 102265856147496) (lf 34638307581975) (lf 34638307581975)) (lf 981897982156300482) (lf 7584161893)) (node (node (lf 15235080355) (lf 3342673) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559987) (lf 16107880560) (lf 105016045559987) (lf 105016045559987)) (lf 14430134467) (lf 130307900350637))) (node (node (node (lf 368669) (lf 1144050661371592886) (lf 368669) (lf 368669)) (node (lf 837765199746654370) (lf 1187845) (lf 837765199746654370) (lf 837765199746654370)) (lf 105015911309487) (lf 14832853197)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 17046683655) (lf 3691421747) (lf 3691421747)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 12684861589) (lf 3244331) (lf 12684861589) (lf 12684861589)) (node (lf 9076653868811560468630) (lf 119858847760436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738507) (lf 136355549880488)) (node (node (lf 125905424130211) (lf 3514795) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237781) (lf 1957999))) (node (node (node (lf 385055) (lf 8389615675) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 14228168788) (lf 11611234469) (lf 11611234469)) (lf 35738356162593) (lf 1826911)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 1753105) (lf 12550824099) (lf 12550824099)) (lf 117661570228358) (lf 130307766132963)) (node (node (lf 12819112095) (lf 3424567) (lf 12819112095) (lf 12819112095)) (node (lf 66524279119913) (lf 138550679928886) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 131407411765419)) (node (node (lf 3691323431) (lf 3457387) (lf 3691323431) (lf 3691323431)) (lf 106115557187757) (lf 9076798002144061571222) (lf 132507192090799)))) (node (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 3408249) (lf 97318121824421) (lf 97318121824421)) (lf 9298023808193998979228) (lf 52232909905947)) (node (node (lf 1712273) (lf 2089087) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 1187975) (lf 11879702695) (lf 11879702695)) (lf 869299194305052832) (lf 9371950412022486253726)) (node (node (lf 10404368998033204142098) (lf 3424537) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 12885426200) (lf 103916265447573) (lf 103916265447573)) (lf 12175256455500821782594) (lf 1908841)) (node (node (lf 3422855203) (lf 3408201) (lf 3422855203) (lf 3422855203)) (node (lf 1116998273120764072) (lf 139650862661696) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1080978823360118928) (lf 68727060930605))) (node (node (node (lf 1122439) (lf 2023635) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 3408255) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216672799) (lf 999919527894007962)) (node (node (lf 12013756563) (lf 8523849793) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1753223) (lf 106114751783085) (lf 106114751783085)) (lf 15235342531) (lf 120960776274080)) (node (node (lf 1946378261) (lf 3227941) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835849238) (lf 119858042454056) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448843) (lf 7047258153)) (node (node (lf 29139809902627) (lf 3473749) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 1744981) (lf 132507057823949))) (node (node (node (lf 1417361) (lf 136905775456473) (lf 1417361) (lf 1417361)) (node (lf 1417261) (lf 1089560) (lf 1417261) (lf 1417261)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 11274616849) (lf 3959873587) (lf 3959873587)) (lf 954875284410613892) (lf 1053967672365564066)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 31339772813337) (lf 136351522422836) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 59930565173323)) (node (node (lf 99517413531813) (lf 3457381) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 8117540287063797563540) (lf 7584211023))) (node (node (node (lf 1695889) (lf 8255266907) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 14630821978) (lf 12685025453) (lf 12685025453)) (lf 4362575905) (lf 14967070935)) (node (node (lf 963870386419851398) (lf 3162383) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 31339638579237) (lf 15301640209) (lf 31339638579237) (lf 31339638579237)) (lf 4765294601) (lf 125909316706469)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 14362820666) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 96218610196643) (lf 3309933) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665309) (lf 1777753) (lf 140203773485231))))) (node (node (node (node (node (lf 286739) (lf 1144045712696787118) (lf 286739) (lf 286739)) (node (lf 819747502366670982) (lf 3441009) (lf 819747502366670982) (lf 819747502366670982)) (lf 106115557138589) (lf 14564384981)) (node (node (lf 1695903) (lf 8389500989) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 16107044869) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691421857) (lf 17114587351)) (node (node (lf 84626873552489231146975240) (lf 3326223) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93089501971846011145191444) (lf 16107315312) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 12101460473105837752328) (lf 1062977070778040484)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 106115288719529) (lf 136351925076026) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 68727060930667))) (node (node (node (lf 303109) (lf 1085498367919390896) (lf 303109) (lf 303109)) (node (lf 128105521160357) (lf 3539321) (lf 128105521160357) (lf 128105521160357)) (lf 69823350956091) (lf 104576584825607806998102042)) (node (node (lf 5570207763) (lf 140204310388959) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 12080021511) (lf 16040452267) (lf 16040452267)) (lf 5033730115) (lf 14967054497)) (node (node (lf 120409073885339) (lf 3195163) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 15704342552) (lf 846776247694688404) (lf 846776247694688404)) (lf 120410282221763) (lf 8121098345)) (node (node (lf 87650737709102135901454371) (lf 3195211) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576115755) (lf 131955623329876) (lf 34638576115755) (lf 34638576115755)) (lf 6107586627) (lf 110016824881924623227781164))) (node (node (node (lf 79174032212100) (lf 135255098540210) (lf 79174032212100) (lf 79174032212100)) (node (lf 102815948431523) (lf 3211649) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405471) (lf 68725718605901)) (node (node (lf 46730922074131) (lf 8389599297) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751766697) (lf 15704580202) (lf 106114751766697) (lf 106114751766697)) (lf 5704818755) (lf 6778806307)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 138549740404776) (lf 105015642841239) (lf 105015642841239)) (lf 6241787981) (lf 136905372803301)) (node (node (lf 55528894308389) (lf 3440987) (lf 55528894308389) (lf 55528894308389)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 12544200349672429731908) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 136905708339384) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 12214255621) (lf 3288703013) (lf 3288703013)) (lf 9371810785588751548574) (lf 16980353237)) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 12215001142) (lf 12282405043) (lf 12282405043)) (lf 1630279) (lf 57731139018789)) (node (node (lf 2080595991) (lf 3391797) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 109412288167125515646877738)) (node (node (lf 8412490009117514285188) (lf 3424615) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221977629) (lf 122610110882003) (lf 69826438324303)))) (node (node (node (node (lf 1335429) (lf 132507192107241) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 3391859) (lf 57727112241189) (lf 57727112241189)) (lf 139100905971885) (lf 136354006221012)) (node (node (lf 139273) (lf 139104127525053) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 16912449541) (lf 7449485359) (lf 7449485359)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 84628054252200188107194376) (lf 3162391) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11363464594523139899412) (lf 16912621692) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12101532535098593280008) (lf 7449944103)) (node (node (lf 10805829789) (lf 3408193) (lf 10805829789) (lf 10805829789)) (node (lf 136902151184565) (lf 14362869824) (lf 136902151184565) (lf 136902151184565)) (lf 8781650092566125297862) (lf 59930565189709))) (node (node (node (lf 1351813) (lf 1007699) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 3391869) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956063) (lf 122610245066955)) (node (node (lf 10134659219) (lf 140204243271902) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 12482723847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 97322144410151951708749891) (lf 14832771233)) (node (node (lf 120409073868947) (lf 3178785) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772698647) (lf 17046683672) (lf 31339772698647) (lf 31339772698647)) (lf 129206509461699) (lf 8121032745)) (node (node (lf 15235063971) (lf 3359055) (lf 15235063971) (lf 15235063971)) (node (lf 94905178124558541550665754) (lf 14631485530) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14295916739) (lf 132507057873069))) (node (node (node (lf 237573) (lf 17114783959) (lf 237573) (lf 237573)) (node (lf 129204361715875) (lf 1089543) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117047) (lf 12839352759550854397980)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 7084346957107568115856) (lf 16644104312) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6778626117) (lf 7181459523)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 9076653869361651925142) (lf 105565196386356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315628109) (lf 136355549880548)) (node (node (lf 88255274414894044026257412) (lf 3277151) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 846779546229620890) (lf 138553766936676) (lf 846779546229620890) (lf 846779546229620890)) (lf 12544200349672429617172) (lf 9298240007368015970476))) (node (node (node (lf 253969) (lf 8523849851) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 12885426181) (lf 7315234853) (lf 7315234853)) (lf 1581121) (lf 139103053717709)) (node (node (lf 10256524826167014998022) (lf 3383707) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550856883) (lf 12886089792) (lf 12550856883) (lf 12550856883)) (lf 118211393151171) (lf 13134550210374361710628)) (node (node (lf 6375858207) (lf 3522869) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542169) (lf 128655075131446) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 130307900334251)) (node (node (lf 1368103) (lf 3359083) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 122609976533143) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1597575) (lf 132507192074417) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 3539315) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808194401697948) (lf 51133398278171)) (node (node (lf 1187977) (lf 139104060407996) (lf 1187977) (lf 1187977)) (node (lf 4228243495) (lf 139271) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3293463) (lf 50031738740763) (lf 50031738740763)) (node (lf 103915996995749) (lf 12080021528) (lf 103915996995749) (lf 103915996995749)) (lf 50033081278531) (lf 1612345847780524070)) (node (node (lf 1335331) (lf 3359043) (lf 1335331) (lf 1335331)) (node (lf 1116998273120780468) (lf 131954281152576) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 132505178595533) (lf 68727060930661))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 3539325) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705583) (lf 999920078253867162)) (node (node (lf 10403111059) (lf 1148553160883421374) (lf 10403111059) (lf 10403111059)) (node (lf 91880723694654925561987088) (lf 14227767303) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15235326147) (lf 122060556402848)) (node (node (lf 981886983952621714) (lf 3391779) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835947558) (lf 105564391079976) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1053955576194228418) (lf 62129454227497)) (node (node (lf 15235113123) (lf 3375445) (lf 15235113123) (lf 15235113123)) (node (lf 105016045559979) (lf 16644751480) (lf 105016045559979) (lf 105016045559979)) (lf 14430134419) (lf 139104127639757))) (node (node (node (lf 630829) (lf 2039929) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 1089553) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 105015911309471) (lf 16980353243)) (node (node (lf 99516339626131) (lf 3227907) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 17046757502) (lf 3959857203) (lf 3959857203)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 14832345237) (lf 3260715) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 125356405981236) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 1925227)) (node (node (lf 99517413499043) (lf 3375461) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222026781) (lf 138554169589866) (lf 35738222026781) (lf 35738222026781)) (lf 119311307415701) (lf 7584211051))) (node (node (node (lf 9961593105864873607174) (lf 8523833451) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 1753093) (lf 12684992683) (lf 12684992683)) (lf 4362592289) (lf 69825364451407)) (node (node (lf 819742003734659206) (lf 3260685) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824083) (lf 1753233) (lf 12550824083) (lf 12550824083)) (lf 963883583311200390) (lf 128108474425541)) (node (node (lf 14966595743) (lf 3473719) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119897) (lf 139650191573046) (lf 66524279119897) (lf 66524279119897)) (lf 7449731143) (lf 129207851638955)) (node (node (lf 3691307043) (lf 3539307) (lf 3691307043) (lf 3691307043)) (lf 106115557187741) (lf 9076770979996205891734) (lf 140203907735759)))) (node (node (node (node (lf 873787397950718084) (lf 132507057660081) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402149) (lf 3424633) (lf 128104447402149) (lf 128104447402149)) (lf 1564735) (lf 104576584825608357357961290)) (node (node (lf 1204243) (lf 8523735135) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 196615) (lf 12819243183) (lf 12819243183)) (lf 869299194036617376) (lf 14967087321)) (node (node (lf 102815008792731) (lf 3473689) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 14227767320) (lf 103915996881045) (lf 103915996881045)) (lf 12175328513094859710530) (lf 7584161893)) (node (node (lf 6644080675) (lf 3457353) (lf 6644080675) (lf 6644080675)) (node (lf 1531963) (lf 14363033684) (lf 1531963) (lf 1531963)) (lf 1728595) (lf 68726792429645))) (node (node (node (lf 1237127) (lf 2023603) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 3441023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96111964126363120197550110) (lf 1810525)) (node (node (lf 14161240211) (lf 8523817073) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 14630838362) (lf 132503030849709) (lf 132503030849709)) (lf 14161633475) (lf 1859683)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (node (lf 101717107957911) (lf 125355600674856) (lf 101717107957911) (lf 101717107957911)) (lf 5167996997) (lf 8121098345)) (node (node (lf 55528088969251) (lf 3490133) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399583387) (lf 128657491050586) (lf 103916399583387) (lf 103916399583387)) (lf 48933972369477) (lf 132507057823917))) (node (node (node (lf 1679505) (lf 136905775456441) (lf 1679505) (lf 1679505)) (node (lf 3288703019) (lf 11274616837) (lf 3288703019) (lf 3288703019)) (lf 140200551833775) (lf 121510733455517)) (node (node (lf 810733704834072708) (lf 3293443) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405347) (lf 11275477032) (lf 3691405347) (lf 3691405347)) (lf 1026932878448541828) (lf 1876069)) (node (node (lf 2214846491) (lf 3244337) (lf 2214846491) (lf 2214846491)) (node (lf 66524279136309) (lf 138550545711156) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 59930565173291)) (node (node (lf 125905692598437) (lf 3506533) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860085) (lf 139654083887216) (lf 68723570860085) (lf 68723570860085)) (lf 990910679573217428) (lf 7584210991))) (node (node (node (lf 1302663) (lf 8255266875) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 15301640197) (lf 15906250925) (lf 15906250925)) (lf 4362477601) (lf 14967070927)) (node (node (lf 13745439023113) (lf 3211535) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339638579221) (lf 15302008932) (lf 31339638579221) (lf 31339638579221)) (lf 7047159877) (lf 130307766132933)) (node (node (lf 12819095703) (lf 3440955) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 119859250413626) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 100616656707747) (lf 3342701) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021045) (lf 8120901717) (lf 1144046262788374734))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x472685c2e707020d3a683c5ab0c0e1a1c2fa4ce394ee341c429804f14a6338c41b818d198e33ea671c04f14a6338c0c64d0999da1c9c5438cf1859a127a671c72d10a629340108cf110b607fc50d8cc717d623bc41985a113c629cc38b860719c533fe67f8d0794be341639780270046322e64582169a071a4c2fd4cff809e294c0008d03109e2a4c67f82dd02362494468892f11820632681ccff05a620d441b82d505ba298c65fca6b1a0629bc1c683f3197e29fc0f08320997f1c8465f4d03998e216c3938721118e2a1c53f8a8f0f7634061ff8892998f00a40128a1d11ca26e42e58a730b56181c6634cff866e25c44778a1b19f533f616684a099f71cb442d4cc79182331a679c5ad19e533e61e984a099ef14cc31e4cf58cda01b2679c6530c6d25be476896e99e329540108ced1986298c53f82e7070633840f08325107621441908a9302aa22fc543874918d50c1e1838a770e5a250c5454cef87260b3411849438e3a333248ac39310cd237634d87f9011511d6205806c860f29dc1838a5f03de04040b380e7009e294c0018001149611d453380f110a6243c488891511a2235446e892f124e250c08d811d03f6220414b829119c2298c16b8c9f12ca23bc4bd83ad07aa0632676c027004a216c50e8ce79462259c1864ce185ce0e0c1a8447594ee0c1c52f81030202059c0738029004e0094199833508ea2a2c4258ccd0e9629fc3608ce7105e2fd46704ceb8b9633a647589be99cf212c3058ce58052009c01186ef13ae276447788e5141a267441c850b0b3e338e27385f699c329cc66fc6ef19bb172c66dc9dd141626f266cc9bf19af27544b64cd5933a334e51889b899a30e444354ccf985e25aa666c60b196f212c432447594ee013c5298029004a00045258475105e216c50e88e51372172c5398cb703f201dc47f88d517ea249c427811b199721ec5494bf58b56181c2fa86870cfa2a4c43c8a7a88eb29dc23a8bf51993213c6654bf594ee11d45298a4b03f2216c51188e9133e33246418bf49993008c014885b144623a44cf850b09ce286c4778a0d03f2014402780030002249c4a9811b023a332411f86c9107231c42cf8a730c0e17da664c85b143623bc4bd8cc8999723045494cc988fa0eb2663c5f50d0e2a4a115c38d03c208aa662ca3b1471330e3608cbe88eb013c5298a4b196e07e403b847511f9330663e8a1a997f00a401386ef197b310442d4cbb8d2217ea65cc4eb0e2532de42d8a2311d2267c6414cb58d821bba659c99f1416288a62ac895079e224c336856318a932c62cc86b8995721346554caf8c1a2192656c2f305e2007a4a0ca1912810c1e398830699570e244334ca990ce329e1c78ca5861a298a651c11b11020472650c8ef12f53216492847591a224bc0c64307860e07bc081810102ce039c0278027004600045258a7703ea299c0788853121e244446888d5124e046c08e8881190a2a2c6448a63193e259c472894708ea086a64fc2d71933009c012830c88f30e24434447583de322453182d708f232644778c9f083e11d41a9838914dd11e6158818708f1327e158818712f60eb423cc3d308f229bc1c484a0990b009c0118c850436322e4a588e912ad268628583ab1299255e511885a875723ac4d043a58f62224a183c1ef0522322c0fa873114ce059c4ab83a50756040c08080e7004e0094011821b128e252c47288e912ce288c1834c9d871e219a645c16703ea322a64dc6c910713266013802512ca286c183c30714c6322442d8a8a992f0e046464c8b8002292c0788c8b121d32562d085ca9927216c648cc3f12cd320e01480231905323e2d08a72991b10242504c8b91a23212644c2e7109a0e141a84c878812224a642c92f009e294c23f818c9907142c2b4850e92af014402780030002046c11e892b1406255a640c2d707be0c2263fc96518fb28ec4f14c7b8abe01b263cc4d10ddd31de36086ec98eb036c2ef4c7389b6175c1938407080a01b2638c87d0b4220e2625c555189531be2d586090be931b6145823c98d71c2438385610f7e01b2634c7090e0e158426e4c5d8b163172633c2530f01319636187850ec9318e4dc89d90b961bbc06181bb064d3186361878d0ec5317e51d89ee98bb0ab40454c5b8a66094c00f4c598d861da262bc55718ab09e40364c5393c6314651d8944989f18cc626c83d1165312e2ab88909893090c1e64c4788ba116c0454c458dae211a621c7f7115d31064ec8c3f9462287261ec3370e2a30ee4bb8c39941627a261bc587115d30d606185c898670f2c0c18636986304bc31b4c2f91d22772616c1f5066d30ae3b6889298530f2c41f88b0984f23944b3830a984b23944dc85c898471c744324c09801607246044c218cc201b260fc40317fd30763bd8781050a155c0364c1b97fe224a60cc2a90371305e42488b2982b1ff43fd808a982723fc479c05911aa23ca608c7d70e29303e467800a981b1b64299877e9817002c604c059119e28a44784c07947625c2602c7330dd9300e42488ae980321244584bff8f721edc0364bfd8a621a543194bfb85d20fcc1e54bf983ee07e45fbc00b00ee234c51588fe97eb23545f9c8ff00ed2fc64738a3297df283451d8a1a97db12dc259877897d716d42db801e97d32d941bd8b3297cf2f9c5e6871f17b52f9e39087271795) (ReplayFast.packedGroup 6 0xcbe33b87e711490cb653b8101022200940118a671a6a29bc197841f065a0cd4198894b15161814087891b11ca259c6a5841f086a29ac0138025061a2fec531494b94de009c01280231096339c087891b123e23944748967129632a438e821714be0e4c6884ce7909629bc01380250bfa31545318d2b19ce251a4c2c98507e134ae2fe884b004e008c66688690e3a0e4c6954c55871e21a2199ca3112cd0cbe08080e7004a008c62a832f06663564087891b123e248447288e911d6259c4cf8a251aba2a4c6af8cfb1515357e4278029004632a438e850b09ce1a1c30585f89953009c0128ca89abb357c54581f514be07bc0138025117e216c1868a870e3a1c8453182cd1ab932562e58c950b3e29ec6b0c67d0be9357e305884b194f009c0128ca710d134de5498d3b1a6e2a2a6accd591aad35761158a7e9ab317f469ec84b10d20e4c69e4c55820204446ac8c5506ae0dac6898a8a9ab728c44ec4c5580520094011810f1232246c47788e512e226e419b883705aa0b742e58a6314d629cc1f98d5b151631546728a9298ab008c012810f123223bc4b8833705ba29ac16988b918aa2a3a6adc6091aa535662fe81051aa6355e3028a8a9aab1f0c0364d53804e008c425886910ca0e3c1c9871d14c6297c16a8217066e354660389449a9f28946a6c9d51241351e4258c6e9a6b29dc0738d3514ee17f452a8a4d1a9a351c549884f1a762a2c3438cff0bf205d462e88ae9a9b351c6a5cd251525351e6a38d4991822a2a6a3c5fd1a8b35143008a729a8b212c5268c6f0b5617dc2c48d43917a2a3c33384f10962176a6a0c7e10e3526364b88a3b131934de42586011a6d34fe4738a1e9a7b07d452f4d3b909e180c69bcd0714e534d653383630202039c0128023021e246448d88ef11ca25c44dc8d371a6a34fc54788c7151634f420f8337109e29545268029004a20dc16e8d3a9a7f107c2378a67022200a40128d391526230419b8a8b05a620dc16a82dd1096172c5318a6b14e60ffc1e78c6f054a060c2354d3b8b9629ac5398c470d3231ba69ac0e70666044469a891b11ca26e469cc84f005200943438d0714e632542e585cf14f6167c31f86369a6f246447789711a6e34ec69c4d3d917a2a4a69dc1111a4a2a4c216833705a60b5416e8a631a5e29aa69bc3331a6d34e654788c7117a2a2c5498d239096348a69bcd251a6b2a4c4608a8b1096182c652c91b11ca259c013802510d207d452f83911949328e0278001194534ce3cb871f18ed34c6526844b08120b9c1c084a106420d440d4821d040934be1ff83ca9a5b0bbc1a74d2b842e297a62aca5500423152694c7f718b716644134c2b89b601b2492c84d05ce0e141a748ff92d6085c183c8e91295040e41c896514762832080c18702ce04440738a55149a013c52980210002292c53b89250202107c1d48a6b0236249c46a88ff122203c40818a6f18562a4c437887910ee10ec5478a7b150601dc1fc85b30ace0f2c1e682f704a2316c04586930c79040e23b8101924a0c1c08181011a51347e34785310c79305652a8a4d109e1124228845314d6022c43f8699150630544574c2b909e347c53d888110e621f45358a8f15060fe41e68c2b116134a6418882f14ee059c08880e7009e00a401280011496349c549884f1a0e349453985cb136e23bc4b8833714ce03c422c891114d6235444089270239349e4378879151e29ec2d986570cfa18da692c84f1a471a1c4594d1789aa176a684ca5500422254449866f0ce232163e3806c9287213c68349259286107c53b81030202059c073804f0052009c01280230002292c492884b1a1229bc6428a6701e20e246858911069e298c46a82d3108a0c34493896712da047447288eb133a26fc64a8a730c1221ac2fb871d09ce142a642c16701ce013c52980011a2e2a4c21a8c850235342653b818701ce29346768cff152533b60b3804f0002292c213842d023603c44938a2b122124964a18a771516107c18381030202061c073847714de341452f892514ce214c1c38d0b069e298c1698d08924b040408183071516341452f80e702ce11dc1988a8b124a298c3968cec9a4319bc448492594de0e344924d1f94aa29342d986910c6e18f42fd8185116e12e42aa8583182a14da68aca1d145f28c4517492594de107c0c3811114aa29340278a530002292c0c6892f11a223f4492811b086a10c454980770d0e159c0c2849f0582022a671c60b10c9308e4528cc512c9250e53b8ce315160c1c081810102ce039c02780011496250c53380f112222354493811b1a2a308c52f4d1d8c1221a2611c84b004e0094011860b1a36298c16b830d12ce23944a38c23042d346e1c288689a33314451c4d17830e293467f4c958052009464a4d158716344e4258d118c1621a24a1c94314be1cc44258029004e00940118217128a251c47788e512e2278c4dc8337106a20dc38b85cb09ce29cc687c6090b5617da672c44917f5250e4258187149a00a4013860b19fe2a4c672883505aa298c66889430e961d3453f8a870dde1f6c4ec87151a1b23944f24ce59096009c012833712e223bc4b2830d14c633444a1874b14fe1b046724cff8c16212c34386bb0bea17e42be85b509e1338e53b8307020604040b380e7009e00045258cff14ce03c4487891111a22354497892719c6)) (q (ReplayFast.packedGroup 6 0x299c4908a6f01ce298c53b88531a16113c5498a55149a1134225808b05ce0e041a8802112f60dfc52f81ff17d622fc45c8a87151e166416684090d0a0c842fd821f18ba20a24bdc10115160144533892114de039c5318a7710a6342c2278a93020a009401188b91a6e2a3c08781871a61252e078818d121e28a4497492182022a2c1be8a7700a2299c429810501ce0094011894b0a0f2a4c490810f030e141c67d494b82023522444c59f0bf50146073810502022a2c5318cc714de0dac53b8a55004a008c0108051107e213c54989d31a6e297c087838d030e222454784091126225425083230ac60b1c0ab806c9113040445c8a8a80a3039c08281011516298c0758cc714de0dac0288d3b152622245478409112a18fc2048029004a1cb442d8cc3143a29fc4728d091372252a444ccc714de0dac53b804f14a600940118889021e061c0c6892f11a223f44628a8713a625ec52f841f19070e3467845079a0e29cc3438029004a008c50e8a2311ca23a44dc899f0a0d25ee1b58cbf19f60dac5298a4b1436288c47788e912e2267c19b872d03f2320c03b48898052009448c891b11de23944bd89b91a4a107c2248d0714d629cc16e83af1112173a69dc0e7020a04045458a63198e29bc1b58a77004a008c69b810f030e22fc45c8a87151e102467e89d314bd33f61c68cfc9a6f00a4012891b11ca26e445f88b9150e2a3c2048d3714e6173c31f88949a6f295401085ab0c0e199c2ef889b01ba32a2695c7c100d9331e53b8cc914ee23045498687115e1f541b58cfb1436331c477859f1066278c2fd84e70e5a1c4a283c5cb0b9e167c31f85fb0d72139c2c885069a4f2fac4234ced85d20fcc1904cbf86d6274c52f82d3106a20dc16e8cbe93a707d46824497871a0b3424b490793a6238e03b88e3120d329e4268868992b0f7c1d749a1938225bc188494b8b9e29ca475c8430ef504060738a770202212c3058ca7152621e453d83358b663582080ca770202182c1ab884b10d1040653b860b14ee212c08280e7004e00940808a6f18aa252c5318a6705aa33b419a89a114e60c344b688eb137e32524d0c84b0052009c01185ab0bee21a443284e707261c7452f89a1042d33b64a58a671a7a354a080c0e700a204140808a76994f212c52a8a4d0d0e17e445988af18ba05d467f4101994e29cc42588650e3a32540148025004626dc4dc88ef11ca270c48d899d021e142c287818709ce16442fc85f70d7a19d433e859f0c7e0402653c84b0b5631bc2fb85891a0e2a4c5268d42992b00a40128c94994b12c42784105820a355a651c66717eb0fe444a494f8f7a01b24a4c40911292356476894e820b29dc08285fd109623545378c5514c6252c53382d512920cd4695894711ca259c653494b8712252a4a4c5fd020a35646a949279442252246aca7701ce34dc2fe80e71a890ea662987168203188453d405182ce0144651892711aa244441781010222039c0148025004600045258a7701e234ec1d48a8b06d6043c48d88e51372172c5398d2717ea213c54943a99a76059c0288ca3124e23544888a4b000203c453b88310202044401380250046357c0878ca51236107c1d488e514d6259c1868a6317f629bc6768d4a9abf212c417882d0052009c012835706ce0d741b18a5f14c629bc62a88670c121c743a58a7319be29fa652c84b105e00a40128023021e246c47289b90b9629cc3048831123223bc4b88ca5066d34ee53b80510222039c6af8a8b1a76349c5494d5f81ce014453b884b0c0235765fa8a72996b00a40138cb49a731ef44154d358f76224a696c10f124324844758a2519f5339e22183ca99531f046aa492590a2113c685491397e225a246ecbf113752366360871288471b0438b43a38d821f6c38f8714865b110c69640539ab6251a028c10102ce039c0278001149629dc196832b01e2243c48888d111aa26c4493811b00a20e8c4298a55149a0084029835706fe0ddc1be8a5f14c629bc67081ff04020b9c6858beb089e1134549808b117222fc5478a8708121a142cc82cd064217ec10f858b1051014e42980250046043c48d891f11ca23a44b389b9133e327c531842314de342c2278a93117222fc0298a8e8847230454981111a71014e4298a55149a014c5298029004600841738d0b070210241a8844b089a0c8404581a90ace1a145f585930bf6139c28343a38c0a014602781670002292c196832b01e2244446a8927023629dc08080e71516014420f83a3124a298c2118ca9004e0094011810f06220ccc48d442381ce0cb45458051083e24945318001009e059c525832b01e2244446a892702360e8c48988d9120229dc4298a55149a294c0138025004617f4082831112ce23944a3894b07160e2452f8a6f084633b403b8a930ace1cc410d82b5150e0cc645888dd11650146545804f02ce0004525832d065603c448888d5124e046c53b810100a20cc4654c3570c16252e429886888f30aa4045433190a60094011810f123623944b38c9f14c6182c68d40519516013c0b3800114960cb419580f112222354493811d0236244c46c890112a629dc429810101ce17f408284790bfa2a2c53b885300a2294c0018a4b14de346c5318c9f05ae0f544b2896711de23944bd8a0d1472263c1d68481051601dc11f832f15261b24638894314e5) (ReplayFast.packedGroup 6 0xd946468aee9bdb367c64bc09b0132325a697cd2f15d537ae57b805f00b619f43394de991722c2a6f3c01900361b726f2c8b9161d378e1f9846c9bc3071c1884ddf8e3a1d1c58381f51bbb0ad410c4ddb81a22b6a6ecc37f1bad346e4268d1a9baf1d1442d4dd590d2120c03d807907fe346c2314dd3813a026c3f887ab104d374626885c69b9f0f4c1844dcd8faa1c4a6e5c5bb026137261c88866934b287442d48f180b214744d288f09b8f31043764dc58e422fbe41c8bef10b5370e32b8894997714dc31e4993909e32ea476c8ed132536363f0871291bb23744464d858c162bda6bfc2dd1859025e57b80970c162c2a5f8c2dd0671259e4468bf113b523461c282e70641025e2fe88d111ca279450e809715de1c846c6885a812f06ec5818d851afe2b7c361809706ae365a04bc09b0132025c114823303de1c7442d84a108122b8c4b38b131b831f8438a4d7f813602640e3873b15c610246bf4d9b870212826c2c1bb16061b0c36f805f00ba2c3c3e88d8515be366c04e809b012e216c1ab88c504522c1c0f78dc1104d361604d80990e76216c1ab8369117236126e0c7d50e2936fe26786ea9b631e344464da388420ce252ac6eb0f062242468c9d91b6223446d18af316162c0c36186df1b2a1d4c52a4dbd83ea1c5a6ddc5a30b4a302a6dcc6c30f1e134c3754db191a22b7c0df81c513b226e458186c30bfa36c457b860915b62bcc39e86eb0f061e343c78b0f112218fc2e785c70b4602326c5c9711476246254cc0c30649295604e809b0f061e146c5408d9532295404680c7019e302a0dac351108e06d41024db785a60ba441c887f15d536d630484d115e536ce36187850e661baa469ca2b11a5304e609807691a3283c4ec8b030d861b7c02f805d11a22c1c3e687850e3e1bac6d88b0b118a232c5878aef1126224420483f90cce195c5718aeb15e62bec16b8c709b6313443068af29b570b5419c4da78ed21d942a1851c91a306ec58186c30bfa027404d809700fa01ec3918da70f061e343c8878f0dd2209c4158b0f0faa201c3a68b0b11262244468822903de1c544f188ef1436216c4b38ae308122bbc6c6c37d15b5259e04d809906e20d7c6c68aee91a30f4c58589b90e46083450789670d8617f41ab822310b6286c47789e30e2a1c4c0cc84e915ee36ac32e8afb15b621f446888391b5e2b8c1c183ff15ce0b745754daf85a6213c16a82d715ce2bac22c83550bd622ca468ca9914aa023441b85a90016233c46888f1127201640e58dad819a0c2a6d5c63f0bfa2bcc2e385a10cae2bea6d3c9d916061b0c6d386ea9b530ddc56d4da789a2368c5794da5953229540468337067a067417080eb17ed368e3038af69b430dc416b83d50611367e4608aee9b3b23c402c4d9b813a026c38e87331b15366633a88a49b2f1c8442d4d958e72364e26886ea9b2333743754c0f91a2303a6c7c8b91625361e04d809910b6231c45c835706d6361a6c6cd8315cd36266c48a249b1720ac5834d8999d217226c3caef1b0b2b9c5898d83889e127a6c0c0d10615239e438809b01321b0c3c684d10dd627644ed88e511ce2874519888d118e0f4c5778d7f90b60d5c2504d7d89a21bac6bdccdb0b8d347e2d98d1e9af313c42fd4d77846e08ec310861f022a046428d8515181535d666786ec934b28a44d244178966154c2714415882e019c20a4d738b5a18da690cd7108ea1f046904d71912a224c3388ca899f30c34187835719f134e62cd8d38817302e407b4475881a11d26b7c55d0ab21c126b6c5b30b5619ca6b5c3870699359e6b38d698cd61f144484d67990a358a6b2c1930cda1ada6b1c891112619b423a4d61989614d26afc8af1166114c62e4d5d8ac601b433687d09ab3157c26e4d578c162ec26aac55f09c5341668287430e6a2cfa6a9c099013a2bdc30586ba9a971c7c5d84d498e621ca45a14d459a8a1fdc0458731154935163988ade9a8700fc02185fb157934166828bca9a7734c43e287c71a7534f669887c30f8234ee610806d1a6f103444a4d319122224c2058c209a570dcc684c045021d341e5dd86091759341639e8b4299e305cc0bf849c9843198c6104ccb8b0e15ec41449ef911a28b447789ef141a1d8c30d88389993113c4594cc788120c8a61fcc3f10b5330e34286b2997f054c2b18d54996b0b3424c499f9416267a64fca830f1a29fa60accd314392fae140806c94d7334c2e74a6791de28e44524a4b86ae21a24e9c7f11805262651d89d692f70ad410d494b98fa275a490ccb514fd10fe03b843f0a0f240c5018988843f20ec082c1e10e921c1a080c7c300a3103c449404f8822103c695400182022a2c0738a770002013c1ab837706d60df45318a6714de214c1968d0b14d63054665404f94ee0004073810502022a2c0288a6f009e213c10f8a92809f013c53b421f90f621bc43c8877117e29ac5478a7b15062a1c1fc87ab0cae225a028ccc9009f33ec4178029004a287447289b90b963572000c0e7020a04045458a7700a2087c53388530a0e29bc1bb804f14a60094011800114962484472891b021e05844a5492190a6009c0128967193e0c3453582d3065a110c1c3835514be07bc682450786ee009401188c10a0d087e0808a8b06ee0414013802505aa0c344b388e5143a216c080872d151501460808a8b00a2))) (q (q (ReplayFast.packedGroup 6 0x22443c189b915fe374c58186c310960fe41ff8aef15c638dc407886710ca0d5c3048db5012e2bcc56d86f101a236bc4f0896f061538de4dc8aff013a026c458882908b21c743a68ae715be0b541ac8e4a9b5f0b5416b883505a6212c3ea87f70ff2393c02f8891137236bc3c18aff03de13443918e370e29393e7278e51007e01047168aac9ca3022c6238e4c9c9f2ac45b1808b08c2393634d88b29c97071c71e89889c932b3c0454e4782fe17ea722c849109e2eda70ece1d0bf5390e31b8639097e14da720c14b0c7538fe029821691fb28a447e4e3d999e0c2271dc4b30a6d38e63898e3792961baa71ac02d02aa32a2027ca81009e2d5a719c02d0062178a718c2d7061138be2e38cdb0ddd38b622c83549c4730ec19b4e0999aa171a6f4ca331119379638f86ea9b4b21341778354937728844dd4d8799b61baa6a9c2ef108d276e51089da923b288448e405f80be2c2c0468d52995b1ddc31e49e98d821c946d2405f95ee017c5898e1f1bc925e636487e10ae5239e4ca897880bf0c5c32b805e80fb139c07385fa80bf2c3c42783171c462c1c2d9808d013a026403c8a9d00fa017c31f865315e61aec4598ddf0bfa1f546f487f115b62c0c39688e71b0e2bfc5118a0b13d21c4c27385fb1c5a382407b88470daa296454e801f195a3112716c01b016e32ea715c77707a138a605e8130995b296454e8cac9c4f0b9c4234e258d821e5c6c94e239c3e23145874e218faa1dea70fc657062d3876278801b003a12f470dc2f9108d38661ff8462862f0c5c0468e15813a026435d4e0b83ea011410b4db78da6211a6bcc6f9108d0d1e1a388469413282c5044d2f909e17c264bc2ed108d30fe29a877e93731eec04e809b0e8e20aa39fc5ab0be10c5e57d808d013a026c03d807900b62a7403e805f0c7e17f457b8d530c0e2c2c579867315b6168464b8c3f15fe1cfc697884f0e5a22cc7058dd31bd21eec41588931606216c6318a1d15c628c420483ff1372283c23185c70b9236dc26280c3062e210436a86f91af20d041924e0b8c7e181c5798adb0b42325c61f8aff00f601f470a872d15b6325c3038af31c16318c5714cd7937e335c1854e0b91262c1c20488cb15dd34be2d0807b00fa2c4c4028c97013a026c3dd882b11261c746318d1995c610246cf473f96161cfc0468ddf1a5d1cfe38e873f1a322c1a6efc84f115d34be56d85a1161618fc64b885b143a28c44dc85c7098a283c6318ae3162634bc41d8d27013a026c41387051bbe1c2a697cb1310f2023452c8a9d00fa386435f884110861b5436b88391af2007c05b80f315ce382c6974e19862e349e3dd88bf160d0c5e52c8a9d11261c2c18b81db1a4d30fe2fe873909a2171c61f89b89c2f1e147084d2f85ba34ba646c09b01320e3c6464e158f62200a709cc07136d384636186ec9203240403b4e0f95b6325e1be836b06ee2bbc5738c9715c538363ea882692eb25d419c4e0b908601ec03c805d08d611b41fc83cf11261dbc12b4e0980f22a741a380b89c0f006c0978cba9c0b213c2fa4e03813602642278dff8712127a6fdc459116102360468af69bd31fc43648b0298a3183443443a99072085c6288a0c811b02342d58687162637fc5878de915ce22e445d88bd16162c1c577860d109621943a68c5510d21c743a38adf15c60d5c57f81f50d82071c56d8dfb008a17dc10b84e7075134764258d1c9b7b1b046de4e0185d20f2a6f4c687162637fc5878de910a6023430488690d0e2c4c6ff8b0f071222f45774dff8cce02326fec7d70d921c4a6fdc079153a017c52c80f7003602bc26f85e09bf30b541844df785de0f226fac3d30f06224a6f9c41f116137362738dcc9bb7030c6ed4deb81b60c9a6efc1e10ea9376e26285e09313071c63b4971931225c2046caf70d0e02326d2c1c70ddd36263b983d09a33027404d882893c71e0c37548ef837623a6068830c8ae707d438a408d962637ac57b8af30cea18fc34f867d15f616840468b0b109621a4432857315c623bc4748adf0e9a0e4c4f18b0691d32bfc360871d038e134463c89dd11d226f46ed85cc9a1b0b5451cc1f510721c546868a0e91df1c743a5874715be2c1c4778ae70712278e4618aee91df1f6c43c85a103ea230c5778adb01a218042e489b711de270c4f18a390c3e1c542888d8892eb28fc472ca2112e915ce1ab88791a3631541c88ae715b62bbc56f842d0ae62bfc3a38b07008a1f6c6ef8d19114915ce0fa842d0e3a21e42d086c109a2180402285c7136e26e451d88e512e2270c4f189470c3e1c5438b82170ae61fb42748da49be328fc4f3ca2113cd37be0e38309199e31e26f6cce90b8d362635f86c10d922bfc58187b111261de41fc87d515d610d4452408d95e637ac5898af70cfa2bec2d08879011a2b8c33a88c11b122bba6d4c839141a23bc4b289d7061a17143774d898c7e027404d80991b522b6c30180d118c6172438e89b711de28e445f8b07105620a444787d5093a107c4524c638c0603446c4885a811b2bdc33e8afb15e637ac31f8b1310f2168433a809b013201ec03c8ded15ce37bc46088bf15de2c1c2048cfd1126127456f87830f761eac2368aff16060ba456d86c30e76180c42d8a1b143a23bc47289c3141a26e44ec8c630c3e31c42e48db90dda129c16f81c5011937be04d809906ae) (ReplayFast.packedGroup 6 0x3f601f80fc81f700fc07d42098082082226ec03109b9039601680e483db00bc0f642078082081a105c04104150816020820489c700c427144df8062137a272c03109c907ae01781ea83cf00bc0f341e9805e07a20f2c02f03c938de2a98e3a882f00c420b486b8e9621aa467c6c10d961b3400581cd119e28a449c4af380d6107250fcaf314ea396c221844508922eb450f8e3717560fe444a88930cda32a271bc2cd15722bcc53a88b917520e4c3a68e36943f287c72d8449175a2e9c45f8ba91d3b212c5cf4e938a6218ca71bc047046208cc0d4820a9937183c3594a1f9cb6110c5b38449175a2ae45798445088e022c20f8e9d059a3a8c1ab839309160e342418ba9163e2d4445c8bab0b32326c5108a1f173e1a1435c86bb0cda17f4752885a993722e45d58ea915e629d451f8c9b19521eac3368ba50d7221dc6cc4c9b947e27cc45c8bab1d520b541ab8ab915e638dc4158827112e1c743a482271d26195c5d18287174a2e84302823510ee216c62c88a5143a186c507ca31141e326a754c7d50fc2209c3d58ba49d473a741668e5b08922eb45798a751cb23a8c5d488b917560fe465488929d4f1a1435d4ea595e629d438e87211d3e1f2c5d14ea387ee064c2504e5987263962750c58d0afe20a274fc8250b0220aa74ece5b08922eb45798a75174e22fc45d8ba917560e4c1fc8e6f10d2225467a86ad1d3709fc25049f5941627d274cc1df046525a6510896893e328c44f84e97828e126a745c243055d39de0be83ca9cb72bcc53a8e5b17523a2c45f88b9174e2eac16683f91cee224a74ac59b0d713a4e3fa87f3011532fe4498cbf11293a463d687af00d93a3e12583c891fb23f403b4e8d8a4a1de2745cbad1a4a2e7a744c27904ad3a1e33a88b49d0b03341f7830a9cc3398438648f980b2274447c4e8390661baa72dce5b173d3a06358882a9cff20942ae88289cfb21244334e7b82ee127a72dc3931096396c1c98a7515e639ec5d58d2511762eb273dc3f91126225424c849b04fe158c0a9806c9cf3039c19d4e7787f232a473ac193093939ce3608ba291a7234c00548eb91d60f22738ccf5112939be1fc88929cdb1e145d24e6b835607aa734c1b303620f22733c8430da61b5c12b83c89ccb09d41e447dd83ee1b3438a4507866a17d42db813288831f743ef80770a0e1102731c253079117ce41e85f29cc306ec1844e5f83c233b272ec191025a061272dcba71cb31d344334e578e96219a72ac8bb1755394634c88b29c9f14bc261494f87a20f240a58c1c8f971efc4a747c98f9201ac3e54e3795e629d467a88969c3b0b7421a83ae9c3301a403387cc98df16b432e88951ae6119e31982850296312c036446582fe060c637435388ce0214232434b86a620fc1a54e0b854e095a6eac6710cde01b267ac66b19e935f6034806b0825348e424886498d30c94190815501c126fe634833180621c220dac6c11af9016e425805b036a26fc198803f008201fc0408a511552322467f8d231baa22544498d710f061eac3e18ca902ae1eec52880151586079c19382d31c1537562048e189ba70d846dac2dd08420cda67fc74d1b910cc64258e3700b60cc467f87f9137136be51885a11a87283c41c4cff80b6212c71b8cff011533560fa8c718d9230f2623c1d50e0d2c0e0fa8c3c93b3335428549bf909638dc02d86910b6622cc45789d31a861fe4045817b02fe18dc31e85fb0cc22c0a0dac84b1c6e016c17d81b50d2216cc45988af1a86311c3fc808b08c205fc70e41b5909627640da89bf15862b7e3a38ce2937f212c71b805b066227640da884b1c6e016c6238dd315be17f43048895112618fc3dd8bbd17922e045d18b250b421b2416b80d1137e172223cc04108f127663f889b8836b212c71b805b0d8231c430488651b5e374c38e874d07a60fe472989d9036a3942638c6c1109638dc02d8dd50f062244449863f07a62b7c1fc8e5313b2394455f8ac7157236d426885a10e9a21942fe85c7137f26fc63889d5142937564258e3700b637547278e538ff2116c4584e4f93b2382c7284e378d32310a705c6c1157e2b1c55c872300b9380e16187f9105137563058dd395be224c4258865101e26e26d7c5ab1ae2323601680310bc12c0e25c853695bf2c0c4478adf1096016c4dc87f70ff227643f883d3191a018c140840b1b5e005c56386c91b6a2b0c3a38d0f10ca174c6ac4db58e4606d26d7c84b01161a6c4598cff82ea05fc67f41b5909600fc0218ab5036a2a92646cb0302b22b7c4dc82fb08261a1c6464d4589a238ba687c7470e193236425805b0fee1fe44ec83d311663324241845310d2219c0458d450c121d1c5568aa515722b0c360835b1bdd2c0e42589b91122203c6714aef88c222ca56fc84b0e9a338a4eec5b30c6d276616982d705aa393a4dcc6871bbd06d61b68def1a1e2ae203dc2d705aa2d8a03cc5ab0c12177a02ec4d118e21bac6178a1280b7212c02d805d0136027402f89b91ba6224444a8aff0f060f4c5778aeb13b2377c45888290e3a1d3456f807915c6104c16b8e031c960d6c573407980be225403d8079153a212c6468dd508c6218c2f585e705ce06d24ecc78316061b0c425880f10ce21941ab8db5012e2b6c39186f113b227745188a0b128e25ac7188ae307220e1456f8e0b15cd2bbe02f889507a6)) (q (ReplayFast.packedGroup 6 0x1fb47914467912a224423386369c8338445d24c6f8cba225444882850b5a38cc6378e410f621f14036814b02aa18ec2f18f398b0a38da720c65d112a224414285ad1c6631bc720815500da312c31d80b11d65390614285ad0cba38cc2f1856109be01b42598e409e6f1b2c3668bf69e6b0dd4788c2d71e213cce18685c39066170c3774f31837a070c6dd4f2f999e0c32796c5a30b4a303a795c0d116293ca60738d469e4f3c5c4cc8f258b52235a791c6ef17e615344794f218f4a01644ff41a78476069a78fc609196d3c760e38ddb9ab60ccc3778ddb06193c6e06185e09e33214c39f4f178d9e3c562d389989e2707cc0f88bf69e230f6c0e183089ac31ec46b08dd511213c3e2d485a7022e2fda6b0c7c70da6224c14082770e161dec3bf84d90b0e35826bbc97f138e35dc1d64f0d8e8e1c1a785c43518593c2621a83389e0f16bc26c84c29e0b1b245e44f038fc22f22780c439086e304a77fca8d1616358c5ea4efd909a21a41c48b1c9df70464605490d921a23d277cc54f1b39358e77986710cde2ffc6b14afb95f6005c009801513893bde47383369deb0b5c4cc4ef3912222542068bfe9de30bc41024eef9896130c2b0855f1121147e28f88d713513bb6776836906ea2d2a776cb3106be2cca54dc3d515353bae43d887916fd3ba616e83369dcf09143be4ee5896217da771c253129d3b865d98bb510e21f5c3b24edf81ba101c1914edd9dba2ccc1bf8b189dbb0dac1b48b149db720f42ec84b30c753b665b7878d16d93b5e0be81329dab0dfc022821a9da72f4439d8b489da31f2c0368ecf89b61c2a766c2a7055606e2765c2531d221dea764ce910ef13b1e04485851d8b1e0452882549d8721d44388b829d83010c01f85f69d7f060407e4ebd90e621c45df4dc18d92370275dc0870b1203dc2fb4eb9884e10d45b24eb19d623ade5ec878d17a13ad63eb87629d6705f40984eb197b23aac5e84eaf8d821e343754ead941a2754755c6c30dd52b4e5698bd30f1a2f2a198c02f066136f65e88b491b7a2dda754c08510093a96017802d06493a8e36d82eb108d39ae43a886f1715397e2d786d9108d396e0c080f89c971cdc3a08bcc9a870c8c19482eb03cd2b5e56b8b3306c62c5256bc37906c22c62569c7870f2e2f22567c00d001e0be2565cb6d154a2d2a563c5e102ae176a561c2ed0b62211a55fc0f3069d2af6439887516fd2ae6139877a955b12cc26a8aac956b01a40984ab1805e00b41944aad8ef229443e94aa98e1629360d58a4c954b071c6404aa1864a0c8c14081e6953b16b4299852b0c52137c2ed4a9b85ae0db40e38308952314cc2614a518ef209e43c04a4d84ea079251dc1c518ed28c63928e4a803f2a2400f4a2994f228a2510ca75144128665388a18942f29a450b4a1595222852509ca8d1425284654a8a10941b2a145064a0b94ca282a501ca5d1405275654089d493a329844e849c994da27224e2ca7d1389022e52c808a938729644e149af94ae26ba01ec02b007900ce5278032931700844c54a2b805e396a023c02b008d022e528808a802f005c0454015802a022a009c0130115007e565801e94532af400f4a219572007a50ccab5003d285e556801e942b2b4c00f4a13959e007a508cad7003d2836563801e94172aa400f4a039542007a4eacac3003d2746552801e93932ac400f49c5957e007a4e1ca9d003d26be54d801e8103020400f407f80fe007a021c043003d0106020801e807b00f400f40338066007a4c5ca4d003d020e041801e807f00fc00f405993160162005c98b0015258e4c5896280ef274403b48df93a2237a4d5c9d11355245e4e8891691ef280c47b48e19406238246dca0311b5235e50c88d6927b286449e490d943224324d3ca2b134d254e5158952927728ac49d495194522542487ca29121d24b6510892c933328c46a141a79462069a056ca310159265e51889c492fb28c44be4909947624222bcca3b0af1240e51d890291f728ec47d49959476270a0a2c9950289260e4ca898292472654491493793aa2722257ca0b095d20e650b8838926b285441c492d942220e2484ca0d1071241650988388af326bc2bc44af933212ba481c997095d069e49b81a691f724d40d34145925a0512056c909015901de482807691ef240c03b405991f6016247ac8f500b1238647b80588017238400548df91be002a46dc8db0015235e46b800a98cf1b6c63349ef90e227ba6bbc87f1aed0176361805c98e700c463944418fb611026f7c73d1bdd38e63608e38836b1c8c0da4bf980722fe265fc099197d38963948e2498c70ddc6314e078b76381a6afc0431abd233e01388ce809f1eec0274d418d92350248ac74b12292626392898881df00dc07742bb81260aea15cc09305710636048818c81ab009406a42b781260ada0e7c027039d072e01381ca839b009c0e640f1806e03c20fdc03903f5164e04a859298c321c46304e5b84ea39aa232c84b08c938ee1c78cec9ab30e3472f4ca5808632926aac0311ab133264288cc88b3b00c46aa40b9807e02e227bc04309ed13ce02184f289eb010c27a44f1808613c2270c03109c10b4604e859c81bf00b406f40e3805a038a070c02d01c1026e04d82d0859f026c167419581320652023c03d008d31b612f8c6c98bb010c62e40f7807e03da07cc03f01f1) (ReplayFast.packedGroup 6 0x277c4f08ce912de0c2c7b885ce911729e48418a7521322a0426890a1212e427438e883f05a60044007800d10d2422c1f48a1914ba0e4c068860113a2428c0e3888b1e5e1bca845ca79210629d484c8a81212e4274169908b0022003c006801f14f2420c53a90991502134484e87511c4a277c5018ce901a2427a84cd0a1213a0044007800d0e8e007c84c8a79107e211400880231d773aec2fa85f10172021c2784ebb907e2114008800d1d761a2427880b90bed414e41f88450d0e414a851c011001e003426885cf137a2704617896f061a071c530874d1c4a007a84bd0a106ae425a850c60b14f1427e53c908314ea20fc4228011001e00341c58a030c02173c31f8643138a19f431b860b209617d284ecccd14f13e167c2830ca1371d1c8458a80a13323245385097907e21a284ac8c3003d424e50b82e714c942460fa89d0a11f1124459508d9176007a845c011001e00343a68f7913a1422626984cb1815421e2c2863aa10b299417489c885f3003c006840907f20be2841c8450c123232840c4f10bf541fe0ca86a702ea22ca7f4c6071fd138460e48e10a0fb1ed43d9806ca0f701a403387d0a0f3103c208806c98f7224c448840f082231ea5f5c89311221c1c0ac8beaa0eb10042019074a0ef239c41c50759baa01b42b08890a0e731bc32e889511221004201856100d941c64f28714a0df05341e7506d90962eea20ec83f07960f4413b841ca0d70f2c13b83d088830b5438f86c1131228c40fa89d707d231f4603871506760cdc0b58440a0d30a440d0823ca0cf38041e782a51d1141960f087069c2f1b0c7fb8e16a0c70ce414b842b11f9418641a8308953b16b480186531f4a18dc54e863aa01f199c4488895050a403c036855d0d661af4248905f82ee0652807c15102aa403a82ec4590791416e26885a120b33fdc3754c098382302282bc6c705b2266282ac3850699414e6af85f0a0a3301c4848339066e1b2c07480eb17f1413e1ef8643209b0c2c66c85c8a09705e407b429786720a5c19d5049818a0b6c1854c2b8bbe17840ac8c2a98231b2460850478e021c0c2b24ec590863b12822c015002e00fa821c02d00621792661c599198541062fb903f8b12329281ec605176d40ee3698806a073183401150378d822a0281ac4c50bb540ce1868ccf1f1d40c640d86bca05f0254047850e862f199c3358657062e29d423a8b8c9c831e0c3d58e40a05b178c5d2502b8b361af2814ca5d08e9409e165849ca04b16843105023815e037a810c2cb104d407e648830aa03b066c130823ea0371ccc59f50199a9e042280bc19f03994056068810aa027172c808cce9126936061b78d80a01f199c2f286bd0d6e15fc806c55905a1402e1428412a01301e4803c5e10cca401625884dea00716b432985dea0031cdc70b4907920e19ea7ffc66d11293ff635b86bd0afe0b4270bc1c71c2d3fee66c85ca9ff324c40c64fe39fbe1ec402fc05f11213bce779866d1fc53fde61789049feb214c30385ab1aca3fac2fa80f301bd3fce01a8039158202760e382168133026404e805f0d7132163e28c849ebb3d740e38afc9fe33f7c5df8a851a753fbe0a786bc9fbf3f7c70ac6d30f6200bc018870a811b023470a4fed805a00c453a86670bc9023604c809d011a1af27f5c6671fd316ac2ef4fe78d8624227f1cef31836102c67a4a7d9aca003453e86570b663f8c31b819102613f9610d8217051a0aea7f1c6570cfa1ada7f0c6270c3e046408a864118153f7e1d2840d1acd3f7623a88949fb7064424e48f791ee2fcc4e7867b0b4223cc2668fd98c82171a7d3c2f11f4d0a3e147829904313f5e10c821704ce0aea7eac2e5075d3f4e36681f10e293f462598fcf8aa6137a7e6c5a10b8d3f2e06185e2814302840774fc98aa618ea7e3c4dd0e153f161b98d809f8732942f04fc18f4236727dfc3731b5a3c444794fbd8b0614da7d5cfab0c653eee3d487049f731c2c7dbca4d0efd3ed65ea86c317993ece1788fb18db6211a7d7c0450a153eb60be80c09f5705f431d4fa981ce042a7d3c20306993e960a480b101bd3e8e0a485e29f433c2c5b54f9f87ba0c2a7cec7b111313e6e25c858309e13e660de830c9f2f1ec43854dad85ae0f746d64f95887210dc5f94f938f4228ea784c2dd1e112b8e5718013002e00545054f9182d6058c0864f8f8d821c9437749cb92d225fa327c64f11c2272a7c6c01513a13e2e00a8a129f1325cc4be83ae921b243406a479d8f421e745d18ba71f0f1d1c6554ca78fc22f52011c389194d000601280230002042a7c2c96d1a9a042a7c1ce311e223e060de8c0a9eff13642ed4f7d8b4a032c2e44f7b987224127bcc6c11bdd3dde3cf8c0a9eeb1b0c5ac4f73819e043a7b8c63f07a622527b7c89511261f1c6104f6d89a2142a7b5c5a30b4a234a078c0a901e13da636987069ecf06c412a4f659e9a2ffc6984f63973a10845bb4f619212275c3764f5f860a31e27aec08f0126086a7adc4d10e7a171c4198c789eb30a3c14c8212912f225c31b83d302220eba7abc5c70d7e13143854f558b3e24227a9c4d10de53d463618bb29e9f13442e74f4d8cc634da7a5c0d114b93d262d186cf12593d1e36d82490ef53d1616b83dd1e87034c1854f41802e004c0204f3f808a086279ec6d30f6a1c2a79dc0450a1d3c8e0e386c11312)))) (q (q (q (ReplayFast.packedGroup 6 0x224a73dc32b210a0044007800d027e284c1ab8e7b06be286453282f91561424e514869113894216008800f001a0c4c00f813f14263dde4628a149ee320fc2248f278d0222ca756c20108960d2a73dc011001e003409f8a1306e20d9484944fb84a21dea189c313107e13ec54a90b5115d17064638a1489f7170485243318022003c006813f1426210c19843b5885a0cda198c71d06621c8454043138b8229c4008800f001a04fc50990bf1cf60d5c27d85c114e239ec008800f001a04fc509806300c2231c50a88931ee20c4c1da841289f71fe43fb808b02ba1fc45428011001a003c364813f14261f54421802b005e1e0c407881306622a043908f7710b628745118d5b18723ab463b871503de08b44e884fb038e21fc84244fb8022003c006813f1426210c1988a810e421b247bb885b144630e438a8a1d1ab631dc0cc871313e20b4c52b8a4f004213ec3b2876309520a442b7853f17e624044d38f270a3913ee008800f001a04fc509884306622a0439082d3120a242482c8c3914361c4c27d885a8b83170454a90a90ff21fdc04584531ee142a641f88af1162425e0c1845101161a6453c45c18022003c006813f1426429c42290a91c6629d484b8011001e003409f8a131cf60b4c4a48891112a282c3c187bb0f560be45408a85070e274439d85c0a153425c008800f001a04fc5098f771cf60d5c169863f11722854333865714ea27142d090ad150a42a43dd8a810d863712858ca1b1b2d42a6008800f001a04fc5098843006200bc38590a8a15b39ec008800f001a04fc5098a590f563f7c854c89315020c4c17c8a0b070e280c4e8873b18c5425e008800f001a21dc437887b141a28544e487ab1cdd3dde008800f001a04fc5098845006200b42fe85e1215e29d2370ccd313321b842e34e7b8022003c006813f14263ddc54a90a7001e00440068e7b144240a6018802d108a199c2f14f77a12e20fc7b890b7217a00c40168845001a00440078e7b1442178c646883f0fee1a7c4574e7ba12e20fc8549029152a3ddc56788b111661fe43fb88131cf6022a567c449089e2b3a7bbd0a920522a547bb889305f2113c7b84f77a182210c018802f0e162a048148a95216242a4007800d0022425c505813f1426018c0308a151eee0dd41af8a61142e0b34177844f083612627bbd0ad0022003c006813f14260b4c52b8a4f00560084017885b143a288c6ad833318720c2418581c70382072406580d314c20b3411481ef09a21b0438b86eb09d23dda860d029152a42a4007800d0022425c505883f07a6224c50a83df1392112472988b11166126c3fb8177011540a685490ad0022003c006813f1426425c5058a5900ca22e450a90c113a2430c44988910c7e195c4e285a118c640a2861c011001e003409f8a1305a61e0c3d58a8510ee17043dd8a808b830dd40e386c30dda275c4f08c2f121225bc511830d0b82216a860c011001e003409f8a131172285485490ad212e282c4218063005600bc16690ab04521d240f78a810bfe134436090c110b628745118d5b18721bac6e087150f0628343ea877b1cde0a8c12a50c18022003c006813f14260ddc52e50ab805600bc85550ad8022003c006813f1426210c015802f0e3a0cc4540873b215942fe4608a94a173060c0be83cca153425c53890a9152a42e47b850bd8116394c22f8acea1771a2c6214f71907e3dc285cc83f216a22bc62187f9011642de22e8461159d42d63438a78a167420c45750b18022003c006813f142642be3018a5ca1530044007800d027e23045095097a12e2a548529097152a0044007800d027e284c8548ab0a15b2984855c2cd046542a620490a791722852852c011001e003409f8a13213f2304538509794f21a1c53c8011107e211445988af0ff21fdc045817f2101420e3fc87f701153dc645888b30ff21fdc798c68d01153aee3058c54827f29e4305813e9c1b1b040fa8ee912e625dc6ad8307133e30e437582190a1e1c543c182b10b223832445c687115d04fe09f8a6505ce29e441f884500223aea23ec6c50d8e303a09fca79107e338c53c908314ea11f409f860114b911f653c90831e9629d209fc011001e00347b88a810e9627443a3801f027e29c415a8a79212e222c50a8843005e01948418fc70f622a143eb86c90f061c7453a82fb05a6018c030847d1e62285c1778a6d08260f5444a830b0c7e25ac2e78a091872203427c87129e6307d438a89e513da0ccc473830b08e60cda23ec011001e00347b88a810e96274409f8a71212e0b4c4e0892312de0c2c23e8d2b14b904fe53c8011001e00347b88a810e96274484b8747003e222c50a8843005e01948418fc70f622a143eb86c90e3a29d452e909f099a426430080d105a6295c527802114d20be40fa88950e2a18fc4f289eb19a60ccc6a685c906160c34695813f1e61427e53c908314ea297430080d10022003c0068f7115021d1c00f888b142a210c01780651f8e1ec454287d70d921d2c4e8871d213e29a417c81f5112a1c5431f90a394d6279284fca792133182c011509786e629727b8ca79107e3dc41ab8d109ff7134463c830d10663fea845c011001e00343a689e913a13dc653c908314ea134438e800d001e00444458a1505a61b0450180d10c023dc437587831122224c31f83d319af335c2e74f7185a6) (ReplayFast.packedGroup 6 0xb5427b82f9152a0044007800d142a0fe450188bf15123be46e18a7501a2180c008800f001a271443c8fde8dcf24d441c899919d225bc50e85cb061a1b9c42d4fdf94ea0034008800f138a168444a8893216e1eac3dd89b7150a3f9c5404ef98cce225253ec5ad0bc5261e068860314ae008463185cb0286152c1f8c3f111c2261a27bca6905f229b427b8a7d14ba0044007800d142a3be45108fed0c0e29e277cca95001a003c0088a1514260dac8638a0b086a0b74018802f0c0603447ef8337219e3be454087bb0e1a1d2484850cf8022003c0068a13152a433645f801e9fbf25cc669833306160f4c85b88949df300ac01781ef1df20c341998a1d10b61c7439d8fde9df307bc52b8a4f0056008401781990392071c53082cd045a1c7442d8a1d09a21b046ad8cd30666172c2e786eb1e8a3cb477c4a7d801a003c00884f7142a0be454a8a7d14d1432e3048c8d8b56323253eca6d10f610d416e8a7d2142424e007800d0022431c5059093206e26644b983371452212c4348393212140de007800d00221b245068fe3206d29f684b8011001e00342d08a29138a182c33e8a7ca12f0044007800d144218347f644f794da0be4534909714ca432c27b8a8ca1970be445c8a94a12f2a54008800f001a425c852c8b91425425e8509093152a21ec16e8011001e003484b908d0022003c006839313a2424c16e909d07be00c40168011001e00343a3909b1502288455285e10d823d544b2509787be00c40168011001e00344369097213628842f0883d10d1425e54a8011001e003484642f9a14a425c17c50c3864a120c1934de9925a37a2860c4a70a390be617c8ab1116142fe473833aa14b0be46ef8a78a1270d7452e5085918a007a37ac5a10de940a624586b69c9b20f445742f98022003c00682f908a628a44278e4c9fbf2984166822c9c2f1a5c3194a0788a62124406c68d11651cde39b8e168deb034482744f7827e00b401790848663114c45942f994d20be404487f9054e11443fe82a10556203437a8011140e0cc427b884f1165281e2cf8031005a0044007800d21262884646869f0bc51bd654290291fbe0044006800f003e00ac0178a071076429437a822d13a242a639590bea14b40a47ef8011001a003c00f8031005e1c3438e90a50022003c00688c521522852567c9091435281e008800d001e2a148148fdf003e018c0188065005e2b3c4538a0700620044007800d005e1c2438e90a9214b429454650a98e3a1b248618999143a431442d4acf802222cc42784f72151203653482f90ff20a9c22882ab00221ff40328a85001e1b7456780630f9a40a47ef87d5101940a609f8011001e0034438887f142a432c4e4480d95020044006800f003e29a4814880d15192b3e09f859f159e211a849c011001e00342d09092959f229c56742f994d2018c007808b0fee16342c587fb0416095c17c833121530044007800d003e1ca454287d5027e018c0328fdf21521f3c8658a6d10fe1b2456787d50022003c006841f115230f453089151426430c41c899911ce287419c885b01ce17f42fc8a28987b07d48608c3ca1971124864c3f90791431e09f802d005e102419350c58bfa17fc7f650c3827e0d5c1af90bca18304fc1ab835b217b3a9453250a98d9200c40158011001e0034017870d0e3a42a450a870b112620ec1fc8409116629b4505841f090a120c11489d103ea0d6c38a8c3b1dd142a638e8011001e003443888c5151a2124852c915218942161c783249fbf0044007800d05ba3f7c22489c8940f1f3c385433195620cc217cc08b0ff62a14007820b002200343fb801f0b1616343ea8a6915020be4546884906622124459844914da0b7443f880d8f0a1c7c364802b005e42fc496899920b2298450389e507261c4c11482b109f313e440642f98116163417c8acea0531c7c2378011001e00344628a151126224420483170c7e282c6318a029fbf04fc008800f001a0b7416a89c914ca3dde1f983c89cf7181c2f84acf91662ac64278a7885f3022c3fd87f700ca018c3e68011001e1b745408a850416003400f8a69089222a453682dd10fe0be47bb43318b3e0044007800d145203dc2fd42f98e3e0be2189c5fd10b50be609f802b005e211c449859f090a120c85f822914c104fe0318011001e0194006813f14260c4c00f88cb117e286454a82f90662429485490c30f9a114422987fb01150cc6008800f001a04fc5098313003e22fc54a88cb2182286217cc011001e003409f8a130626007c45f8a95119628648428a591fbe2a1417c82e7217a1f5473d42f98022003c006813f14260c4c00f902914ea22fc54a88cb1432421419882d314d20be444a8657138a168443e90c3159e2ac41c690c5a17e2742861d0a9210a003c008800d027e284c189801f1196286417c8895117e2a5441f88b30d161a34351808b05421272854c011001e003409f8a130626007c45f8a95119642a450c50bf8fae1b2451c4e7b8022003c006813f14260c4c00f902914ea17fc45f8a951196286419890bf1872288c42d8e7b142e430685a8cc8a17f1b24008800f001a04fc5098313003e22fc54a88cb14320cc441f88450e2628a427386871a4a17ec664817f017142f641f8acf116140a68149084a16f0044007800d0c7e195c4e290ad8b421722852d08505f2)) (q (ReplayFast.packedGroup 6 0x282c5368a0310b60b5c50e83331f8a0c5a53cc04f027e0044007800d119622fc50c8a9510a233242278a790d1a1a1c45882ab01f20d52031c04f0022003c0068c3d003e018c70a8ea5071229c44618a95214242d4030c04f109a018460188b3055a200c23085811eab065435d4ea5809e2134646d0a110d1018e008800f001a30f400f804f109a04fc50a8063119222ec3a58a19152a0e24011844f0c160d341a78205010a03e261ec04f109a00c4008800f001a00bc7c38d0f0e8e29c43dd870910ce28541c588bd0f9f2a54534845f08c229e4859406585520812031c06300620194017870d0e121b4c3e74a699076013c09f800f116222cc84187f903022996102835494b3013c09f802d005e0e0419245c1827e0d5c1ba90bc872f064435a42f9809e0e1c3a490aa856b1eec84841a383460664184420f8da63e5a027c13f14b200b4008800f001a00bc17c8a71041e29941cb8a1321b62a247528a81064e0ad45309091009e170215ac011001e00341cb8a13041e29947528a810e5e436c5448c8d056a0be45388a69006200bc46388c1142a2a5484f87bb14da1c2c44882dd0d7e20ec34f88af0faa30f2752ca69041e2994006800f00220e5c50982f914e2231c50a909f14da0b744608a9521b62a2464682b50bfa3a9439c885b1436301c19c80e714521a1c4278ddf21761fc436084f1150a17ec43f8f54a1bb0b842d289988ad315a42c950db8022003c006839714260be44658a70a1b3131c60550d589a2365441985ca991b0044007800d191942be53c88b4872f0044006800f056a182c51442b5841e299417c8a7114d20044007800d056a0b744e4909f142a232445e88c715122a545468849072d427e09f802d005e3fb61ff8326856b0044007800d056a32366468a1314d20be453884211392083c532813f005a00bc19383ff0b813cc64388a0e991b29a417c8a71085a2a544248c8c856b083c53282f914e229a409f806300c200b4008800f001a00bc19283271fda2a341c889d1056a285420c88c9117a2a2454a909f0e6221247298a810d8230f43ea8c0314f31a2c79842b594f23a947f68a8d05f229c4008800f001a007c4618a951092219438e820f14ca04fc016802f064a0e444e882b5140629a402281f5066e354410c4a799fda2a3484b820f14ca04fc016802f1d4a0c9c1ff8a6d00220034007832507222744534909f0e622a040fa86c1066e25cc4bb8c3914f22a546e0887b141a26643d585a11122195c4e24a7980b629e27f6c20f14ca04fc016802f1d4a0c9c17c8a7114b200c4008800f001a231c4658a1515123fb485790d510b61c7439c8a81009e1c3286acea505f229c4006800f0022232c54488c1152a29a450d8c070672039c514884f0d0e42ec27885f89d4b083c532813f06ae3a9284fc031005e1d1c86a509d8b42190c2e4509b84a20f42849c93d0399083e1078a5c9def07d477b4f8184a21e027a1c2ad08d53b5e465801e991b0be45388a69027e0184008800f001a107c21088b311622724345868d0d023232719c25108b60f42558c1c31f0113de1f38f4288e7232400f420f85f20044007800d09ee284c107863f05f629c403180610022003c00688cb1182231c5448a95142a22542098ab1072f42ec729808b08ba2032107c011001e003427b8a1314d20bec17c839705aa29c41ac802b005e38cc53a80d10c063b5c4e285a118c6172438e89b71382301c4b7830b061a11cc19b81ef041e08bc5304ed7801a003c00882f914e213dc50988c7142a0bec03180610cae230454a86811b86104c51485b31a4a0ee431b4e339dae2a5485a8e329daf0044007800d09ee284c17c909e9c670044007800d09ee284c17d82f914e217042de806300c2199c7f68e33112a20f4726841320fe22cc35c845b08ba16040454c8d9dae022c15383d089ef13dc53c4a558e9a0e5227bc60b191a29d427b863f01a2212c53482d505f229c41ac82fb1fbe0c2c52a8a81206f21a4432874b07293f7e008800f001a0f4c1f48895142929563058c8d14ea13dc31f884b0022003c006896b185e29547ef8a1494ab25ac61788650e3a1b042688a5489ef0be4538800d001e004427b8a1507d2182c4258a6905aa0d64068830b12d630bc7ef4f4f8c023d3a7efc2f914e20fa453482d506b20bec008800f001a21a4432839521361d2c00f8e25150113de305884b14d20b5417c8a7106b20bec84b886910ca03441ca871d0e962a0426886010d82173c4de89c1185e25bc3758df506150be6534813f0022003c006802f05f22a5427b8fdf151a38ec50582d5213a28541fc88950c7e425c6e189c510f21684514860b206e424c496841f138e0f2c08888a320494276007800d00223f7c546909d1442429e018802d0c1a17842d58a78a13b3f7c54682f9152a429c84e8a80a1af042c6c5833aa0e3266439881f520e1427684e8011001e00343a3908ca1ab1c2441d8864a1a7160c2fd50a794ba29a4007800d002200bc27b8fdf151a38ec50582f9214e2a527fdc1c70e7a3fea853c8bb1512429c530839321a31d3485550a78d8203441ae82d5038e07d4392830d12d6259461c8c070e2a228419b4fdf85f22a54008800f001a3f7c53290c7214d046e051811a9fbf0be454a88b91fbd433e21e80eb06714246018802f1fcf1d243864fdf94d2) (ReplayFast.packedGroup 6 0x3aea83cc2cd105527de4c189f6a0eb194c7f45073a08a2e6c4608be4a08b22e44638b9ca08717fc86a46f38052009c3795019a1ba0b7c46b500f80b227fc3d14ff58dc641827efc0db01ba04ca56dc5ad210e35ca05dc0bb1cb5280e56d8015002e004c5014fdd85aa0d6419b4f6f908a20f41a6835102fe03e27b2c0b501c53d660aa80de9e971f5c5ac4d7f9afe2df27a0c88113313bce2688d9098f70c9405a8c68801b003463d4ee3801a41ca768c00d20e93b2e00690789d9300348224c85801a3212760c00d20f9306e0068c1a9ac700346b14beb801a2faa615c00d18553a96006900e88cf00342334e91801a3dba738c00d1ec934c60068d309bab00347a04d71801a3b426b0c00d1ac1359e0068eca9abb00347714081801a020269ec00d1d9101fe006807e807f003401f4083801a020a020c00d008134ee0068ec0808700340214cbf801a32fa690c00d1ba91f2e00687ca99eb003467a494f801a253a654c00d1a7532360068e9098d300346344c6b801a35c262bc00d1ab930860068ca8983f00346904c1d801a359a23ac00d08e930560068d3c981300346104bff801a315a54ac00d18d501b6006806c951b003460e4a85801a2ffa540c00d183d11060ac814d07990c661ad844080cb199c44a88450cce271403289c30bc6055418c49c38ac2137a032c9c300ca183450949c3801a27144e18c850cce21142ef81551129019633389c50f8a1eec03243198632037a536c5530a6929860a5813094bb136c2f149c58cce22423a0c27504a917060068a6d081202042e08741071a026c13f88928e8300342e08a6d081202044e189491126297413f8563013601b43e6815703c20ca22e0c409112a003420485c113862a0460d8a6d112632142b187cd05060ca433380e08b83003420489c31502306c50685c114da007c1ab838f071a0e0450989d11406285c3a08893190a29844ea8a110d8611244e482dd10fe370c33389c5144216843018bee950300344e1806719ea252253cc40902a622522e0ca6d003e102424c849d071e284c53c81530b8129e60068a6d0812020404189c31836433450889490d4629d640188b494db102453687c3112529b62048a6d112929c60a7849c94db00344e18cf494cb05340994a61801a270c3368ca92199297600689c317fe10443dc8e7094af0c8c193839103cd261e0068ef2912f134c2658c088b8323144658a15129228621f3c1f31eb21c5209fc1c5037e302a045c7bb1121019600f800d138623144658a151fba2862030c00d008200fc16982d505ae285c4e488511c59013e0e082d9061900c6227802f870e0d2a016c065069d00ae42d8021982a172a008c373001f034466e400d8022003c0068a29001e0034008804f0042007c53c8a8d0c16008c0308a7080430f9c0188a81009e00ac008800f001a00bc0108a19140600b45308387059a4344855822914261c7410086c10b82022c342813f083e110c2278a6d152a21ec45c8a15218e3fd45058a7506ee216c16b80d1143a26646ad8cd312fa167c2d08d95216e27143c18896827f003c008800d00422864027802d14c20e1c2e0802b005e0b34114820121a2284c09f8a1511722a5484190ae827f003c008800d00422864027802d14c20e1c166849f030e04fc429834f01ce00ac017822904021704045868521a2284c855871d14060f9c8638ff5141629d41bb885b01a240622e0c04f10a604fc22680f5069d00b6008800d001e008450c8a0307ce00c4540820d0b82284c39d837f130e2a5445c802d142a216c30390c7143a29d45058d5b01a229a24c3c00f002200340108a19009e1a1c2278a65210622d2016c011001a003c50c8a0306fe00c4540873b07ce00b445c8a1510b6431c7f58a1d141629d46ad8cd30666071c068830d062220d441b82d70dda09c44c345c180220034007804f00422864429838919190086027803115020044007800d0042285446388bd151a2a54865860b0d0e29d468d89d314162a141f486c314ae27441b68f4b0b81295e027838b149f1d3443645c187ce00c45408cdd106e37ba010c04f10a600c45408011001e003450185c1152a2304546860b212e346c4348865141613441ab838b01a2422c4e881c70041170602788531a4a42ec2e043e794ba0f9c3008a7480c30044007800d003e11bc4618a950d0e349460180610ff617021f3c3e7214e2a321f3c00d001e00448218a15009e231c45c8a2914320ad454a402180622a0452b8a4f0042277c4f08ce912de0c341888ea5106e0b6c16c83e71fbe18fc84485cca08717f43339042a123011479d85690a153fee0bc80f89f2f204435c4cdd8e7a134466e8a689d4b0f940e483108f9f01143e741458316033c0a24e1587aa0b5c5184a65809e214c09f800f010a03d45324c3d87de03341884a89853a127a534c1c71ff620d463c4a5989921b1437745c18b82013a3e7c4e90a150c5e3fd88ae85f318cc2c68778856b113c692406381a24272018c011001e00340318a13056a28544628a89118e286417c804f11722a542278851006200bc534870b0e12203c45842b58022003c0068063142600c40178a7915120ad43dd89d10e161cbc4488893218a1f3c18b8a188f9f20ec53c8a89009e23043e745c188be1184045431787a60044006800f13a217042378a5907f2))) (q (q (ReplayFast.packedGroup 6 0x1aec2ad82d0a3b737f461d8338a3b3017c3438d251bbe117462e91d79a5e17e48eac5b701ed433602f90cca3a70a141418328a3a3017c542877a9f1b017c00b8f8ca39f161c8e6c5b30c7a264c31991cb829a45728e4c8c5118e2e5a73bce3f0bea16ac2db80e09c7f02bc07b4985830639da238ce3f1f1d09a61ad81f50e4a1b040e386ef13ae278463e8c0711aa25bc70f8717066e0cec1f3821306120c342bb816b04d211c40a088fd1309471e26f85e2a38b017c332866900d9470e179801919120e140578aa0a383230c5cd51bf8cb618ea8ded1bd17ca21cc5e351bd90de21e45e251bb8efe1de41538254a373017c00a8013002e27228d9c05f235e46cc2078cf4a36f1de43be86db236b0a9412a51b380be46bc3368c1aa3632e144408bc0a35f017c8438890a0e741cc5f051ad96f223045c351ab80be22e44c38b5ea353212c5a951a7872621a28d2c84910d1468e0fa87310e2d293e1c98a4e9f5b210c42081811f59468600e852f04ad467e02f852b00da1964090863694170bdc17a8a0aa2bb05e48ae519d8d8236528cdc14f032946662ff873909a214128cbc1470d7146561b58b4aa32707d40fb81caa03340644cc411b8c4a187c0b4811aa3230afc413518f8d862fba8c6c2cb0941462e342868915c5462602f882510460b2c2cd8cf508ea226a8c3c2d10d6546160c886b6a30722ec5ad518180be1aa40c98c8d104d45fe1008d6a93b301144ec517d8c1617c28b5c4d122d545ee21a9179933245de51e88a4a2eb14446305173a2e22d8260cc05f0a6614ac093812f00da306404051718fc22d628b7cb5b11762d828b6cd5b19a61bac44285c6a2d71c8c71c5169969a0b745a551678aaa14da6d1c3591b4545965c081c716692b2e5658b32a2c705fc23151618c7a18cc0a68130a2bf2e143cb8b80a2bb02dc098514980be22cc8a488ae9d93017c0098ec89bcb1b046f24f4b9e962d6a8adcf7b1bf94566100834ca2af0f440d88204a2ab06048a3515388be453a8a8c699062d453e3fe88b0a29b0ab4401514b80be005400b8013142945260bf8c5c9ca321247285147855637528a2c0f50be9375602f8dd4a2871e343cb8bb30fe22ed27f0c8811fc1413e2d0904e95ff16ac57f4e118f22384255fc2f3157d200602f814900d91ffe3ff808910013f862d08fe0a03320d480c4a698e7a29a209fc027027d225e0138896a09f0b5c8274f1380723c4a37ac2d70de92ab625b8aaca1c31b0c8704e1586da385251dc72514753c5e43e8f169d8f16347634ed58e8a3b526c6c6c91b193e4e3928f929b271b0c6c94abf90a62afa70ec87b1c39435636d90d4a28321246284ead870e3ab27f5c6071fd54176177905ca1eb212483640f182ce03c2783c6d51e0d3d9e1518f668df71bec87a474183561d02825c0b72095286602f80150026005c50c4ffb816e3fea23cc05f08f1375600a8dd4a27f248c4e0513d85ba0cea89dc381089e0d3289cc4351dd144de426838510cd44d600c81db18d144ce1f48df986b237e2898c4b50b561372897c2f5108d44b642785ab108d44ae25f8534a253006406f48ff808a23fc474512785ce31a48818019005944963a38c9ca24703441ae830aa24310b47ee50bfa17e27b288fc1ab03cd44761ff8898a237030c194511984a61dea4c9c5b313253a0e6698d5b1d05445e0ff834c97e310845f843198f2e0c6288ac4491161444e00c81a918d13a0e74185c6a2230b5419d510f9b3a03a4607510d8d8e0664376510b889e35aa884c5e50bbe16bc26f51078676354410b50f398aa037a82ac01b01bd3bc601180f686230ccc1884e1f8d821c52707c2e720a9367e2d98c309b1f06a40f34d858f363672693c5b7108d34663d588909863214c6a94aad89b22ab2589c64b099a171a587c34f1de20d2a585c5b9108d2c1e2dd8c3095ef076c193497b8e8601141bc897a80bf2bdc02f90f3161502660dd821680bf017c58780991b1d2bfe42285b715d703841934097837631da046c5330c65017e6c28b0b1c1e02346c28b0b01322c4c693805e811b387c04c88951b0a2c2c5898d191b0a2c2c70f8099112a0f4c589805f011a025c1fc8d9e812f17f457f873910b628741998aeb1c6222fc04b87ab160d36166c2808ca20b20143bd5103864a02bc63444bd897a13c2880c12f079d43fe3c686eca1fb12dc2714d938e6a364a87dc12f0c7543e625b84dea1ef0d6c51850f5896e270a879c60b011943c66208d9481332bdc34380989f330b647cc50ef8dde20d418650ed888643ac0a48bfaa1d70e0419150e9859a20926bac73d038e35d454d50e7909a1d34872c38b10cd438e1ff82e9079143863c287629f9f2fb47e750df96c62e2c4bc8b82805b00b41a850db8036038286ac2530efd431e192832102aa431a868c2e9064243361fd83fd00d9432e17586d7064a0c84383870902aa1584863c28500d9306636d876b050630644a750c585ea0bdc50b50bd90761dea85bc83f07960f440ac827700d9364e3c28d92a16716ac85950b58dae1c2a859c6090bb542be2dd85b9142d42ae2b1815900d93c962d38f24a14f051c09950a1a12e19b467a8c21213f10044495097912a22442018c20a11716842ff8beea10f2a142088894a107181c39f4dbf8f3e36fa83ec2cb09312b9e57380150026005c50b4ebb9096) (ReplayFast.packedGroup 6 0x4b4c56d84db078a0ee40938755037201b41108286a5a71a54224801d09ba154c31985b325a34b445ee8b9b11962f82968d1c9176d4b3e16a8336a59b007426e85530ab24b2e279858ea59318cc963c5ad09c14b162ac84dca0a3049c0aa83ce9e6f4144484843b1e6d4b0e846914aa58305fc0bc83d0a57f0aa423552bd8f0a1b0c82c52bb80d201ac20d52b9838e0db410b52b785ee0f4295ac67d17754ace3018b2e811b16e404652b1886210cc5f94fff83c20e341944c1d9ffe3072957c37719f54ab642085f70bea162425e52ab83e61f9438a52a98d121a14936c01524d94a9e2ac855f0d79456e364915aa54b0b04951c44b093d3fb61748feca54316b456d8e370c754a7e32e85ad1d2222443d88c850296055456d863b1c6e178a94ec8cb118a2e746548be4a537209c411829b04e61d241675045a08a2e6445e8be2a533171c94bc5a1175d4a56042808710054a4e2d985b7029a35b409a85630aaa4352948ccc110b54a3e65285f0a51b0b94484528b90860c92944c1d5137d4a1e0ee8328a50b0ebc77dc1151df54a0e3fc88b0a503011c114527f8bc22b1c06f527d8d1622ba93dc0d116f2413c5cd4fe1898e3f8293cc6bd0d0a0b4293bc2d10d7949d64918fa906a949ce23a889aa4e323145ef526f853e209a936c013002e28427b9c58d03060ab400a418b83163dca935c0f30b6e17ea934c2c704b1499e226847905ce0e042258ec906a14996063813ea4c72e744658bdea4c3181c5d6525f927a23d292ec1510329496e00b8013002a28a2290c5210b1e1564261525982ae0a0c2b1806ca4af055c07045698a1615a428752558ff622da8acc2e707064562929c06d09b6176a928cc6901c2019c0f34d4f9a9e042a927c27b0135467e341919ea49b0bb41758a10a4971c841af885aa493158c924849d02a601b413c83cd079205c417b8657026549262b1827f00da053422083cb05360bd404d87ab04ad491e1c9849909360b1c0a9806c9017202c44641b78efa1de40db82548bf3394c45887f71d9117ce2f985f8a48b190c3125243880e1014036524180f242cc0aa856100d948f691e8636a47f16b46b9923d8c66049c295806ca477212c304873ea47310047475237a46e2c741b28b18a46f0df41b58b64a0bf1af482f86b2a46b21fc43e8b7ea4673dbc0ff8040a463321437f81550bc9488e635922311262244917c66f1d9548b68008ccf1549443e16e8ca1180e0ecc19c8237221d48ae1c79140a453102441f83211126252414185630f99489e0e98320a44b225444892238f823b2a910ca9b0d82040a90ec3931aff2da46bf8b3aa3ff076c3854ca38b56328c8ff8bba994716ac6518bb90b6216bc514921d118a2ed490fc83d24261fe43fb8015101b114c406521d8b56328c90dcbb92433231c5c751fb849e0052651c5ab1946358c5c788cb176a37163d589c4994716ac2d68baf19462df4440859f176648645da8c1f18d62e3c33388910f761f0471a8bb11d961b0c5a991fb05ae0dc42fe8dc4a43316ac8ff8bbb0b5a2ebc6518b7d110216c42d78a29108a20f42cf884111962e3c3338891112a25243c1840d08ea2d4c642855d05ae2ec436187332426485c459858d0d1a005476681bb1ec1485e24388ad0d71484e41e8e4d1162060c345845100293b3e0ff87548ba3174420784111d9d17464228327242617446428898994716ac90b8bb5119623145c78ca31771485e2d591ff177616c42d78a29107a485c9028bb8a42f394c4638b8f089222c445987f70d1a005290ac3cf02f604ca909c84501ba0c9a908c3f707ea01b2907c899241b100c905c40100d9482644a889108063212903c51518253b3e420806d190a3b3a754c0871d51481684b8c6b080234821cdc39b0641480e3eb8bb49fbf3f7c193520188860d328ffc5ab117222fc4608bb9176a47f660f8b8ea3f7199c88451f9916222cc153858d002547de3f987f5002542ae390872f167d017e02f90aaa16f017c85b50c780be431a868c05f21a1421e02f9086a143017c850509780be425a865c05f2195261e02f8986801b017c0064ee380be3b8a768c05f1da13b2e02f8eca990b017c6424ff180be3fc2760c05f1d81306e02f8c1a9ac7017c6b1505380be414a5f5c05f17d530ae02f8c2a9d4b017c752446780be119a748c05f1d2131be02f8c6e9ce3017c7384d3180be34c26b8c05f1ae1358602f8d609acf017c6b34d5d80be357269ec05f1a79005602f80148027017c009401780be005a690c05f1a411f2e02f87ca99eb017c67a494f80be253a654c05f1951323602f8c8c9c6b017c71a4c6b80be31aa62bc05f18ad308602f8c20983f017c60f4c1d80be30726afc05f1abd11d602f8474982b017c60a4c0980be3022639c05f18e52ffe02f8bfe952b017c54a404780be011a62ec05f18b901b602f806c951b017c5464a8580be2a12540c05f150129961e783c902f629928fac5a30b4a2fe28f9c721039231dc1388308a3e31b0439086eaa3df017c32f865b00d9044e47a8113120143fe36190fea3db0a040f551eb829604ca8f4c6d50dae284a8f3c05f1d96224c8f2c283064d3e2e02f80171f15392602f86950d2e39228f1c8b1228e0d528f0c8410ac2158c2f1506580be078483287090ac2431a75fc5ef1d7d477e63e8c07234620d419d51dd8d6e)) (q (ReplayFast.packedGroup 6 0x182469d535b9c6e12cc0414cf991224c3c98e85ad269633e496b93598c1a4d6299ec2e706494bc68b28b4ca21f181c9b0510993b63b6e3758bb099f34d6c9a58ec3261e4c7420f84c50e3a4cf423682ad053e443c41393510cea19f42ac86a909be4dac3a69109018618d476d8c5510d22eec1ab8bb925e228fc4528f0325de27844b7917100f633e418583df22c94dae987931d26964cf4236910f26d319f49b3cbbb26cb2edc45c8bb8a6c72ddc1af8b60a67b4d6c9a5930f263a112c81c933d26914d8642985f50e7e3b249afc0f309de010a9add34b26b647029aec38b10d14d6e987931d269611a4887829f055a16b49a893598bbe4d5e31a92a0a6ab22949a9c7e117294d463528826a21f4c3c2d68089010a38dc31c86350bbe443c306874ea69f02dc07c510fa61e16b404286350bbe17f4088829f055a4d2c761841f098a1c749a7844b0c1a181c41385590d62137c00d84a3026204e40a58f050ea6128467e835726a24c5496c8b89179e2a3c5688b0d17ae2dd45af8be1165a1bac37781c110b61e3c8878a1aa5b322e496c5351985e288c42d8bb6a69f4c3c2d680850c6a177c9a5860d20e54d363f08bd6a6971a049a4d30f268f16b47e88632a68b07a414353438026007a6a9c84d1aa54d0601f802ca67f28548468a10a61f4c3c20b930509c216e496d8016a67b19fc9368013229622e47c553398b72429650a90a514214c9e0fa8c10a61f4c9c20b8221055a111422d829f264218ec31983b911364b54413867d261e2eea993c221264e4ce299dc2e7198d4ce620b930526722ad499a92daa673105c31d85b909c14cde34a8633266b16e42dd8082956b005c0098ab509c54b7e764880725be0d42999c67f002d4cc633f801700264cbe93690a522954cb60a5915ca6574cac43d887717054cae5c5887f17b14ca65e88bd917be36cc5f15327810a105c110932126074c0c31d4635816218d264acc95130620e2992c8c917194c8e4648b8e9d873b0c5c4887f17ad4c862dc85bb01014c7e434848b0d794b5e96b9271a4e22f8c98bc8bb17b54c567588be4a6071384272801b15694b562ac84e4a4d31564413441980d201ac20c422184424b5498e801524d24c5498b9302a62b1b5c3819314a60749a411092d5263a005422d92a107722264222829f055a007498191c1a61247045f25309a5ce4c22983c1d7050d4c0e413855909bd49a611092d5263a005415282ad0b5a4c1c36b87030ef649a471b92a10c664c0c0a588990c1a0054156829f0d0219f43528827176e4c7c938c8b924e14c7e5f288bf17b94c760c1817b1ae54c6e1a08868a633064c03652698b5a006493492a0a5c32b4c9708bcea60f4c1c98bc6db26154c1e04292d5003a0064950813100d2137a96ac221003a4c1c96a86d70e064c5400a812d030618e471b852b09b94c5617a82a9262709340dc531188b6117400a530fa5ce47068e08bdca5cf22ec97352e197ae1e145ee52bfa57e4b82983c221260d4c36735887b17114c2e15682a50ef54c265ce88c917bd4b869708be4a60f007427084dd0dae1c0c034855326074c0c982c18302f618e2981c019002a11e409882a50c7621140dc52dd88c2117c00a52698c6a177a61bcb8b11762e1231ac1490261088661b822125ba18d4381867f24d109660338258a4d316b474985ad010e022423686d708d24c0c81c804724d14c0e044808708d2166435c8633091a4c062c38826a4d30bc43aa8ecf070e06e493482288c6b021c61b92dd0b5a007400c84df00d2154c098863484434b742d68c370112021c00c869517fa18cc56d85230b0e04c4033814b028e0964110422385ae3252110c5ad003a137c36b87032606300c3aa9301108e06e442882230442128423153038dae1d2497a9301907e22ba97ac8470372214410452dd803a4b7497a52ff8b66214c2f852fd8d921c5297dc6c917494bd661b867f25e94be692192f787020c8297ac087003a0064974c639026201a426e520f8d2a18e231ac67f0c6930de04482f5186e483c56d85ad078a4bd436b87030e924ba297ad20f0b5a007426f855325b54bce78289db0dde2ec2978c9db17624bbe78292ed8dde3abc5ac81c716814b86437887717ad4b7e2448826a59b4084839520f986e0074907874709c1483e33f8c3725aa4b3400e84dd0aa61d2438186d705ea02249078639078a06e4104844320e7411483952cd8d2a1fdc96f92cca5931a5496452d997aa3abc5e64c3785ea022461b92e115b616b41e292d90dae1c0c3a592ed108d09a65e78ad1161a2d1c5ba8b5f05aa09a218ccb1115aa2d245e88b6106322dda976c84d25d708240dc4f058d823c12974c1b904120d2442352e797be22f45cb52bf90de21c45ec4c37986e0bd404392d90dae1c0c9708adb09b60f141dc8127037201b476792bf050e0b1c3aa52e18cfe4b82972d0d525c71ffc2c752e1a5be30dc00e84dd259a154c86a87fea5bf00742d9863325bb148c26e52d9803a4b6429184dea5b34b642d692db8cfe18ca96cc67f082e007496452d797ba2f9445f8be0a5a7400459c4c3785ea022400e84590d2a483c9698849186e1b5c381874b108e08242d681b909ba0f142a98638986f1a5490792d310924b542d68c370c654b5600e84e0a41f4b54291920ea5ab18e41dc8898a5a70bd43a786d70e06) (q (ReplayFast.packedGroup 6 0x4ec61cc84a0a75f30249d6c4011d214eae2e98d54a753194c6aa462f8b7218ba9d2c8471d460bb403f539d90a2389a317c01b0a6618ba9cdcfef017a4e6c9ce93a50e8e19f432b9380a74f2d245b08fc5165d4e969ce9391273602f432b92d703064e8e33f86a124de005a9d0c8c1117e2e5a9cfc65900d94e76340939b817a4e4400d85b9096618ba80fc8b917162cbc5b08bad01a20ddc80f92aea733121c35d539782ae05641935339810e4ce29cac38326794e4e9218ffea72302f43298d5501794e3e24586baa5f30b9c97c538d8c062c829c5c8c517694dde16e90a8a6d747245f08bdb11922e628e4d1c91736232c5ee53598b1a005a9a7c3df07b22d3a32fc0c100fd08862af84e51fa2137c2d6865f0c7a006c1104fef817a194c7f7526f855a49ba9a5c38b0ea14d269ae8750a6730224236533787221d4298bcde70c5d4bce043817b1c6e18f287dcecb1c353fbe05e8fc98abe13927cec1750d7518be317863c956b1aec24588688c5f0534110c17b026102f611080bd156a3f2437b870326163e7431784d90b5a4c7426d92f3262e43ec04193310e8e0b44402877b04960f040368db710ba3fbc2ef5317a5e64c2c583923f1ae6020c12583b90ef60a1c40b8804a5e716b497988ad11561dec1e08846a5e716b491f8d7304960f0c3bd88a91b6d3e767ce840108060edc03685530efd18be9798183156a02f47e486f7261618bc110937d262e163499c93308c5f3f2437b8ab5017a4bcc45688ab262e1dec31783c11b6d4bce55a80bd26fa4bca987d0cd064d3f2655a930f0b5a4cdc44c840108060ee47e4806ca66f4d2c9878ab526924cdc05e8221263a43ec2d68fd1262e18ec2c683c5002e1dfc998883b26d6496a99bcab5017a0ab47e8931686330c645ef53178ef21df442083c50c754bce319863910820f143bf4ab591222ad497984d904424c7405e86f72616136c99b931725e64c7405e8ab50dee088426c84db0d024cde2d6930b1ae618cc74981310a62019c0a58147236a22643bd8a15266e284445c8a1326731d1c40253378c6614c43f89370a5e702f455a86f72616088497981831d8e005c67c52f3817a2ad437b8221011a33e2749c5bb1d26004a7e7c17b00fe16ec31b4cf9a6fa33e426e4ab59122088405e8ab5268e3f3c11080bd156a4c74979931788da11a481c9330a5e7088405e8ab50d024d1a7e7c0bd055a3f3c52d501f85ae407a87ecbe3262e2f8255ac417260a296c55a93350c663b1c2c690fd00d646da55ac417156a005c31d84e3108233e603591ba94b70ab477391b6817b22441108cf90e0602f497993770dee296c26c85ad25424c8409783c3108e22ac9988747267d296e1108cf90e0602f4979937714b61d1c9be8e49266e4cfc2dc80170cfe4c8299bce4908924cdc50c801708e711cc8a54a5b844233e438180bd25e64ddc52d9331160e4ce4990cb0726b618ca52dc44914b54bce04482a5053e4c8471b8e490c7602041dc812709ae4bca87dc0130b0a39262dd90fa94b74ddc22d8a5b0d2a392450c92e9918e452a52dc45b26ee2c1c9ad93371432452c4638f8a817b22449bb80bd0b5a4d6497492d7017a4ba452d9369269d37ae92182ed1bd54d3e9bb846d011238dc2d6863294b74ba452d93770442112c998822114b633e405e84db0b5a18cc9508e370b0e15ec9ad8125204201b2961c75b075902f69748cf90dee0884961934f0e8e02f49c4c84b270102f605e93878cfa4e029c2cbbb11762ed29c1cbd716ea25e45a340bda6ee11b499080bca7032eec9bccbb511762ee29a7d2e926ee4b0c23680891c6e088499093690c654cce5dc92df91722eea86fd0df16694b0e9748a5b26ee088422592c3107a2134998937ea587296c22592e926ee33e411092df0e8e4df4999867f24da005c00992c2a6671d2c10283890dee18e4999934f06a2211405e53338b664de4305935ea5bf4ba496b8cf914b64ba49c082210cfa112c3a4820525be16e42dd8a28a5bf4df4225937725be0bcc31d813100d24ccc26e52df889619fc00b92c525bd4e069748221270216e42dd90a4a6bf17d49af92fea70333e411086f701794de67648ca50bf54ba652d8cf90e060884228825b25d216b426d92a126f222a442488ab0c6638dc2bd935b024a01b48108755058e0a1c24386b8a6f333e437b822126f14ba69bb86f725d24de4455937f8c664df62a984b309b94dee9218326a5d316e42dd935b0d024ba29bcc6810179296e4488a5aa6df2e1c5ae82d7075d4bce143806c94b74bcc67c8a5b0e8e470252dd2f320e500060008a5aa5e733e437b822125e616b4340936f10a202f2979c68125e54dde0438e3726094dd616b83d5075d4dc616886b8a5e70884979936f0b7216ec990807f08c54dbe31b863302f638dc9aac08908c54bce67c86f70442118442880bd0b7216ec9ad92e8817b211c31b8633017a4d6a67cc221083e131438e930f0b5a4c7467c92a1025e0ee444c935b0c6619d4979844508924afc33f926d002e452c50689d51d5e275c533c7e114cd4bce98785ad19f20884950812f26b618cc33a83b91132049c1e2931d083e13149b7937108d60a7c04084d500da0a1c33e81bb257e1c745dd8bb925e622f451f9354a6e71f8445253718b5a1a04319536f88aa116433f926d22964db645e8a18a6d7) (ReplayFast.packedGroup 6 0x1674627860d2006036c06e80bd275216b427190d1223a3f4426f939b1f5601ac2ac867f28a24cfc3a681e71c76417aa28c2e9002a09341e483f320bd434617486f70e06136c423885f21a14d6e5c9878d1729313e05e859d0b5a138c9ad85d728a20ba47e88e4927363eac88e8753189e514c0e993fb20e55146381944f89b64c3a9adc59d09c6447405e85ad0bbe4d6c06d944f1fa21d4c023939b1f56313c33f945128a70204998545185d2074c00a824d03fa0b0c1e4831d0451513e3a7935b81ba16b417484db219a01b41e48e010496090c123812d264231a634093308b3b35549ad84e10e06138c05e859d1c920ba4a27886318d1513e05e84e30b3a392427084dd00d21c0ca22911d189e41caa25c67f2895313e3408c4ea89b20f43195313802a07f4989535ba6b61382a25c01526263b3414e8826a89300541019312a88f04b43418638a6b7138c05e870326b61d1c71d911d27524702989d31300294d6e27180bd0b3a447438184dd00d24d6c7249073288b0ba41f98aeaa8874354041943d8ef24fe4402535b89ba156434086b28b3b0ba42a98417219a1c0c1e48e01261e04bc400824b048e4d6a271c59d287a18348018e2909c616b4a20cfd1279d50fea00802ca87b1384714ce29253e38a49f8cd55112138a6714865327e150be3ed8718a7e338a426d85ad0b3a1d1c37b942f27e218349e385dea7e318342d682f90bbe4fc49c38d72a8772cc42b98b4aa78f16b49e792a11c6e021c31a4e298b3a1c0c37b942f1f8e01a49be8d550e8e1bdc71493c70e8e16cc9c0542f817a4ea42ce540985ce0e1499e8847035e2a82714c8450c763eac71453a990923c9a6f5cdeb26f60bac50953578be2139c6c64dd389e217ca626c1f51ba516769d48891189a1674a04942f26ae4d9aa1cc367165550be9be942f286f16cc33e8632a86b22e49c1543390a6449aa18c089040940f681e8b20a85f31349b3542d9baa3b241a5542b8bea50a62c484f0a84f32cc79d5357a6ae41d2a11c0b7007d50262ce80871c6e508ca044f639ec62e2aa11c5ad1f5550260438e3709ba1564a0f4d038b66340a9e8c83d1f55465e5118b2f133e3cea67cc42d16f116762ce86f719f2136c62691970e0602f4a1185ad05f241cc997877b27aa50246b993d1204209dc16594258d5212729e8c25527a20b149a885dea65f1fd48fb932ea81350246b8824525a1508e2ce8cf909b6465ca10c6831ae63d1c0b888150d7133e62ce91970dee4df426e8cf90ef21dfc2ac87f323f6507e341863902e21ae217cc53105f15076122941b857a0a1aa0cc03f008200baa0bcb6106e22e729f8d3f10c69502e173838306410b061c3801304020b0494052db8a624b6a8cbcc4d25ad385e422883d06aa3754a058040989b02f48cb8697189a385a9eccbb7271b4e345cf423f87620ebc149823ea6ff21d49ec4e17a32e1a5c9bf80871c2e18dc2a9817126e14dfe34b8087017a22cc41e8e170c6e154c71b87f11e8d465e2ce86f7017a4dfc2d684db0d0235cc3199415280e2ff416893ef232e04c29f7c013024a4fbc03654078d02501c31954158d02501ca09c7f11169504664c8a629d2f052c74b540f875e0ec42108431086608ec5378ab317ed50365be8b69171e10846bf537f817a1a04626868126fd502e422883d04060d52538c15514e15026033812501020952a03ce3727be1a5445a5405a4be072a9ffd3ff16cd500e16e8b72a80302bc01f53ff88422e329fed3f7271a216a9fdc38d06494fe63bc82a70efd4fde1af837716314236009914b002a423493653f583fa06e29f9cb7116b60d7c18553f1810a20147a353ef8ffa4fb6122877aa7d704ac03f53e98d024b5a2cec59d0e9d4f9e0ee8320a7cb19f439f53e391762dc29f0d34725424f342ef53df8b0e38da9eecb79085a2d8a9edcfd11f554f661ef83b0a65f005499753d78bee02bc69d53d58db647ec3bd53d38db609243bf4f47824204ac7a3806ca7a301b412a80d901014f3e31993cd0c753d1e7a3807ea2d301ec8b4459da58e1672964c43516cd1676964859d11214f360be8634a5934b249b4939aa79722e45db4df19be222929e4cb89086a2dd29e1cbe316ee4c545978957985e0dac4ab53bb96da2dbc76c8eaaa7373f4426f855f0c654b2605e92c9107a3c9a9c8c1c716bd167632e859ca6b31fe41628826a5a3004c09852c99fa2137c270875300d215642af91bf2592385c09880130ff20b0c4134fef88422e4a05ec0bd0abe4e6c96893910b7212cc25b935925e63fbc38187471aa64eec9cf93c3002e11ac737867f0c7a0f0c9e3d389108d4f163ed87e117a54f0e22293b7080247029e0c38f06454ef633f858ea77716e49de88492775138e2af865309c507a617481e8a7471d1c26f52d1a73602f47f793af27224e6c2dc935925e612dc25993a325a24b5a9dbc2a5053e0a1a968c5b908924ef431e83c3108e213c96853a39fde1c0c9cd93910b724d6497984b1096602f42af865900da4e8c2dc863d078a0ee41438821276d4d6625b84b30b721dfc9858bed078a18f40c19358a77f11249b553bd88b61a5400b53bb8c7a0f0c42353b984961dfa84fd09f18114ede143926f102e163c00b52f383064bca7a8cf5117614ed682585f283d30bd40f4465f90861b6c32f530f85d24c3a9d9c17f1d91)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53409881710abe01b425880bd259a2fb4606881704ee127483952cd8c7a05340988085010e201c9b3855f029a01b48ae85f30d564b32745c629017a515c60b8e8aa75f02044014e8b9d164ebc06f4e8ba8ae3a2c05e8d2517724e2c5db54579d161c0c37b84170c52037c2af94571f8e16e4258865727025166425917ca8af037c32b8e8b25ad4eb6357849c9d17105c31480df0abe02f43a38749275a1374459801d10a242dca038207029a04b400b806d0ff20afc74553ad882e18a406f855f26fa137400d85b90c7a05340369459275a515aa2cc70301c24c3aa2bc41701be157c9be862909ba16e431e814d0dee01b43a480bd20e6512c6cf9366a8ab2ce40fa8b66a8a722f45ca544b859648441cc8498a77b16649de4a29a61e0ba413a8a28a8872144459541b8fe22fb2a03c7f711694e463648716a607010c01f85f298530b2c90882868c5330a405e93a901be157c20b84e51852037c2af841727d202f437b87030e963f1c00e86290cae1a7c32c867f0d464c0c8e0806d287a1ffc9c853e98e8e13929f0cb4917b22e745bb8b8b264e30ec62653a1a4220f329c8c2bd004612741038277055d2fa61518be89853037c32b8c289893100462451918ff2464220bc65301bf037c2dc84b31122105c31953878c1a1ada884cf0522114cfe1c783209c1f213470753038cfe1a0c00b44d785d2211a20bc41709ae02f49d49386a5db0ba41f9838f25ab0f2414d849889c74844271806c9b4b090c0364c69858a127220bc89101be12cc25b86830cfe005c9fc84d70e8e16e420b93030e8e16e430693e0882f037c25984b70d0619fc00b93f90cfa02f426b93a90e9a1d1c2dc801d0036131438e863b024e31a4353841709ca01ac0f38da51d672eec72dd32117713696354839f058a38ec4138e5b228e2eec6d28eb304d143ce5d1860116493ace7828bb125da275c63e8bb3167625e45b44417882e006c26a85df21e60652634c4b30b7218ec093839f0d0619fc00b867d27521d343a384b7098a3acc96a86bd10ba354c4238bbb05d20ef41348c69264322f45c750f3a42243cc7d5c83f07913ace3a684b7003a183426a8d530d7a01b41038821102a3a2a26bc0df096616e431980df096616e400d84d71d6618ec7d58a6111353ace9f484d701be12cc2dc801b017a18ec7d58eb314c21a040a38c6920e54bd6061937aa4d330bc7554fef9fde2e02634c67f093a0b1400b44d781be12cc2dc863b024e30a426b8c68a4c744145f1920b97b6230c5cc5105a742498a79cc8c1171d31a684b874e98572d440e38b3889af135c905889898531a049b44be9853a0a1a514d0cd079116760f483c889c7090ca0d44e196e610b45cc441d97d20d941b48b36882f0a6c12182a724d201b217cc5b91f560be49fc801681bf02f42718a29082e224406f8b070c664e4460b841d264238dc7e882f5048e02243818c2a883b138c2a993a3017a470420e83f51cc5037e20b80bd2752224406f9386877722ec5dd40df89c628a420b859d11220eec79c8e490c76049c3a380df09c10eee05e8417275202f42719105082e167497a83bb185231a297ac74709c24bae3068a9c98571bdc3a58c2aa58f1bdc423516f9092394a615cd5325d5037e06f86318c1a177a20ec55327464cfa1ddc0bd09c644146348fd1017a138c88284171452167437b82f925ea4df41dd85530c620f446db92110496217420e8155185543461e3877e98d3392499f4c298c620f2c17b933e882f28a427180bd22de105c6148c69247a43441fa936a98d322449f44c2991364b5c6148f27116a18cc41f87750791105e8b78a2909c602f463484170c6e48f486883bf07ea4b1c8394417817a138c514916f18d24414a0384171c9218ec7d58081077e1df444887f12661105e2a984171da248443409072a80f02f42718a2922de31a437b88910d024bd48398553242131a6731889b18522c1c91e8a13142a092c45c92c7142130a67318c291c923eac0408c689853398c31883cb079a0bdc128877500fe30a49985105a1aa18c46274e2b908618c47154e6385ea398a1ddc2f70776020488252f58c760efc3bf4c4f85ea313a963c7f1217a22da8b7c89122de4b1c9b4516fa2de28a49cd516f8dee1c0c8b794070e924bd42718a2905ea211c05e94431e7218ec7d5944b048e0f2413e943710aa5124a28c57f0b1a209aa25c12705ea01b42ac944aa8870bd431993911c6e4f7c123857b079209f441352f589c628a434082f50c664e4471b824701124bd2a03d2c711224b5a9c8c6330c6e154c093806ca58f28a405e9406a2df28a427193211e7239247d580810d02224499850d19452138c91e8401113128a62d684e10b5a43442dd884109c602f43a3937d14524ea4a214a299122210486885ad0e063f1c2ac85b309e64df43a58747108a167c271859d017a28a496387ff283e4ef4a248bb922de2f4c45d8bd8a2df45bc95f937926272f7c5a48b7725cb0b5485452c78e8e1c0c422883d108222cc60086951d9a200a514c5bb0b6628a2868d0d1258d44769c88b46a1a316cc2dd8a2909c61c0c2d692c526fa16cca238845108243442d6937d09c616cc279883d017a1d54732867f11664b92868d44b1935399642288412625313e12983d08b3b138c05e82e90b3a313c2af85d923de4334732930e989f) (ReplayFast.packedGroup 6 0x24c4062818d021d24be022837510b628946a68a23060e238c03b88fd136a258449794390576063427482191a560314789547196ea4f24616528b87be0b5c1d64ef7a7aa00fa6ebc37506fe2c5a06fc749214a1c7406f90731dee2e2c94583811bae2eeaa37c165021950e61bf804510b6288c4cf94358a1614342a28592a7970dfc597528b97b21b245a48be315aa2c44237880916ee0da40fa8b2f0c0a011442d8a2314360c1c61c8c07042e086495591a325fa3ba413385770866256a77bc7490e3a3bdc5f0928b0702375c5dc528b968e2e24a1a8b75279227b41b481f511ce3ba277bc7490e3a22e477b83811bae4f2a77bcb87168a2f545b982dd12f207d421a89ed11ce50e419b4e238a7601b26ebc2e70b66214c71386d50dae1be4a1f928a934f269c7ca4d4f8dfe02f206fc749214a1c746eb8d4f0dfe037a6a7c71d214a1d246eb8d4f17c62d245b083751c463bdc930ca1d10b6407e3028b2e9def2d845f28b8b07be0b5c1998bbb0cfa50dc7cd93a724c24bfa711cbe516c22e2c1ef8be30e3a375c5dd85b30cfa50dc31b8f9b165e412c30285f30c0e407a6a7cec31c463bdc5f08b8917ae2d1c5af82d706ea353ca36c85b1f9318145964d4f8d92287451189991872167c6c684e71772214c33e85fb0be2039c2fe86071a9d3bde45c8fc90b5a176c3038bb69baf18fc77b86531bae2f8c5c58be526c72d845d683df0bfe407a6ebcec31f922a3c5688b0d17c22e245eb8b4716be2eac16b87e10d920dd42ff8dd7143a288c50d8cd3133230e46628f7d0b4636349558fd311a613ac7ca8bf3114a05b46a74fc991722d145ae8b8717520f7c16b9363123627947e484e7176e16cc429867d0be217ec59585fd01ce0114068946b86e6042a9b1c3331f8a2caa77bc63f1d8645a43298e2316222a4c56a8be317162f945ec8b4916c22ddc9b18bad0d920f7c2ff8dd7143a28bc1998f3121ba22347a285a30f263e0a711d1691c463bb4a1a88b913da2d1c5ba93c91ded388e8b48bd5168a2d745b98b8706b625e40fa84351c45429685292d6a8d348446735467a47a18e44228771079d4da61fa82790791429685287bf0f96206c9b4946699cf0bbc6735467824e51949b386370b66326a270c4e117c551968f78d72a8c71a5462150a5a14a517e32b8890a8bb115c22a8014a2030bdc88050a5a14a4b5aa2bc5b9288b18dc31981270a4e01b26fecbd71bfa2f72998c12f160e41ac9b350a5817a1d2485286d3259a13ec998926d0d061b4c96684fb24da04b4a2b82e90e16078c0ed945f0b6618dc6db863d0a5614cc03690b7288a2842a2bc6d3259a13ec936812d28ae313c9cf870aa8af111c839539f949a515c0f25331a73e429436992cd09f61a0c00a9330a73f429436984fb259a1d2405e871d273e3e2c096945d05d21c2c0f181db28be16cc8cf863ca88b05fca22545d8da64b3427d8f8b0e1604b436981bb149a30343bf94630a560794a328c4f247e115ca2e5465949a518c0f2806d05ea05641e75463850207641e782f714253e2e0098f8aa73f429436980bd273e1c2c0f181db11724d9c5839461811a2852a2fd45f0b7216ec03f545f825a36dc91e863d10aa14ac22b90b6a88b055c060539fa14a1b4c27d92cd0e9241cc45c91ab229604b4223819119e606145d580e70bfe353a862c2ef218913ee3fa84faa6cf19549cf53659f3617ea999c0171d924202966c5310fe61de2852d0a5259a4ad2634c44518d14b369b2867d214947a6429926b2599256e47e895b0575429685285ad017a194c6798b070c66176c2f186071f4a4ccc8f4870b03c6076c4008527142523ee0de82d903e223ea296c52d002d4b3641d92cd0bf5434e70083cf054a095a852d36721a62c1c3a480bd0e3a16cca1b86371f36049c09690a50bf64b346cf904a9a9f22e45d58b47165a0dd402292af01a2353a852cf9b1076214c38580f7037617cc2fe944503c6076c036852721495116a2e8eed10b6288c61c9435175a2d245bb8b61288a2cbaa2ecba9168a2d745b98b2b28970d6ca22c2d503ea23fa869d07321a64d9a9d8c8b916bd434e32a865900da1d2405e85b321a616cc32a92110cb201b441d883f10a61c2c0ec81e3149a4ec4a2583cf088a04bc316945d2605434ea2f82e903c64deca22812f1c0e02bc869863ca8bf16cc32a865900da1d249d885f1066a3e6c31e812f259a367c42383c328954ec632a865900da0b2c90890270d5a110c9d8545d898613bc20b545785020f32966c6d50dae00fa7e4cd8d17a9105e2dc8017025a18f205ec417017a3f2406f4e8b8ff222d253acb9907d22d72314d04b0c7902f606f865714ea02f49d486289c53021c0b991dc97d32fa4102462981be157c31484171d1638a42dc84b314ea4fa400d80bd0c7a0534098806d010e05c48e091dd10c6126c13e849ea39b09dc4494a7581be195c53a4eb99d723d8a813c6590d5a409c0364a759d1638a425985b9003618a406f855f017a18f40a6813100da021c0428171259a473453a8c0d04ee09cc24e936aa39b3a2c71484b30c5212c496691cd0b7218f400d80df029a04c40b880bd0e3a1d24a0d88b3116a21443ea8815102e1aec2fe9457093e0d5c5db885b144630e4a2dcb3b17662da40fa92fca8af486c5db52cda5ae3a2c71484b30b7218a431e801b01be)) (q (ReplayFast.packedGroup 6 0x3a4c0f787831b82252c8ce4dbb8d820b5c06892af06ee1b9c50e8d5b066636e47a2804f1b753a4e165806b294a0774a5693b708da0a1c0ff825a825701ac5c480df179e2eac38e87af011a1d4ca4a8fc916be0b5c09582771d26064435c88150ef63d1c42086369d2702343d78067293628542dd91f725b618dc3bd84f122ba20ec2fd8bb882571ebc16586c128c22cb42dd92af06ee18dc50e812b1e663a4c0dd941c862322e45d5907321462c1ca5b82cd1f925274a5c94bb0b36326c35c85b3286e0644a2285570a462854413914b05ea0934156914707920f4c1f98491008e2cb45af822901a24abc1bb81bb06222872a5dc06d024e2774721857b0c7152e65839475011a48f40369211142a21140938253079d527683988b9296e3f2416690a3160e037c5e786c10e3a0fd4a3092bf17ae4d34a4e87831036467464d89d7286e317c77b549d960e0b341fa946117ae2cb40358bab0d8252745af92af143a356c4f88c79177206eca1b8c290a2208d43b4546180ce32341249460a96f037c3a950a38cae428ca5ac8b90cfa2ee2a59cc8d0fea3b9aa58d211088a1272851c65701be1d4ca58863f11721c748398bcf175619549b382cd1f921344a598bd72146490ca5a50a3808e2cb45358b5f071a0774a56832903de030c8518dc0a9673f2431f94b3296b2d7c5358b2ca967196464682cd26ce1954a52924319fa18bc124949314293cce6ad83331e662662a58c8b90cae037c3a9863f20e62f3c5d586590caa4d9c1668fc9242213440238b2d14d62d7ca52838d03ba52b422184450652082ca57c01901c129ae95780d114d62872a56c38d03ba08a2a0cc853070e445c55f9418a9572df416b8b528f4b1bbc2a687a4a22f0bc488b54a98ca650dc7e886530b5a49aaa3cd21128f146662bb856d23310c0e18185caa94f51d4a5254a38592528aa52c2cd071a490c24c54758b3651d2a51c38d080a12624d3c9a70a3952163d79484a943092c88082491425527e1fd81dd05d20c82a4ecb0700ce0ba41fd81dd15d527769b386b30d72051c4ee860ea9371b6c9669499a932005288dc1bb223552663fa93d4a92f1b6429984c31b9a34f2a10c5ad00d6194c679808d284218d48e3424983a20924143549583ba019c035838d2486523ca0e83291d260382a49c1910d5e47dc41354918db214cc528548f832233f28ced19d1755519e093936728ce52360a886b8a91714ac86a54898db214cc96684fb082d521e093863ca90b0fec164824b03ba0a1aa41cecb1129357636d82f51ab94cc617b9330a47f47bc91f530784924c1a7c6c0131f1952060df821aa8ff1fd4162844523021272a3cc3cb0792049ca3c54758f5a02f4a3a4a918db22a42a3ec1f30fda387aa3dc54f0dd551e6125806ca8ef1e0c37654758f5a14aca39c6550ac951c601d80390e2d278e38e84c513c602f288fc275223d51be269879f0dd551b632b9224a8bf15c4860543f87f2226aa1cc171028e0652a1acfa514f93c8e3f58f22a65f071c87f529d967e15cc5b6526b8c0e176a930c5ff0c0a2c7a905cdc117a546ae933834ea15f17f49b386b70d66064c2cd806c93a30dec1be8b1481bf037c8578be3253a27445ef510581b629f2857c0df19522744882920aa14b0b749ba8da302ce02a45fc4f11810e1a0c7214ef78a221d8a64bcb410ae62dba4e8c7bb28bd037e06f92d6939f233c4cc492f95ea2aec483450b85ce1c2c192883b0daa1b5ca1f43458e021ecc86341ad829a18f206fd0a51a9e1c743a480df0da61ea40d68b8b1692142c38581bb03c6076c8dd852b0a6601b49268a110b76049406b884701820d140738be316ee0b740fa8369220e0114597450b97ca2e2c3a487a90da6353c5b082d707be1c2c5f18b4916c20dd438e81bb06120ccc93041ad81be1ea43698749214a353c38e81ad0e1606ec0f181db237614ac299806d0a162d145c38a130b760bb409280d7108e03044978345868a0c8c2039072925f039c5b982dd03ea2cac0228367220d142e6a781ad01be1ea4369870b03c642940ed91bb0a5601b429987490a160b9c83988b90702490c50a80d70645236e4298e268a1746ec299850b11b6215449789cf13a216ec64b49cf886a1c741b481f51dd222e44738a2728d924be8578c97142d236e8dd85330a5601b42a2c5b311724d9c33e8a15024a18da285c8b9171106b685280df0f521b4c3a48d4f0e3a142c2a281ad176d19ee1b98b2a835b1ea442985b30da61c2c4238a4d035a0bcc6068a128ad7238c4da94348a8b2e1c5ae82d717c20f7c5a28acd15164c34966861116e607d421a835b1dd225cc4bb88e5066625f461c8a3f19020c2c9b783ad037a028c11a8c0d0ef61f549978719114a057427584e90cf6236c4e7450ba14a4c3406f87a90da64b343a488090e3a41cc8d588c111722e245a382d706ea3f2442d8a1b180e51c45dc837510b628741998f11161a2b4454785b30cfa214c5968dad0a161f543f587ed0ef224bc2998f9b02ba17ec9358ef68a1701141ba885b144a353450d8cc5144630e44cf8b0d15a22a3c308850b114a1514681890709d615ac2864d0382da51ba2a2c853051207cc8a5871901ea139c681450b86ea216c5118c391fa628741998dad008a3c445128d4d133e10dc21c892f09d6142c28687130a8a1b2c7df88f511ae) (ReplayFast.packedGroup 6 0xd7c6d54e5584a606e22eec14f02a20c8a0f4ce55174d074663581319c6a224206ac0a701a904ae09592b5236e30540f4812b03a22e2c5f291b701be2f445f1875302622d8459782d707be194c2d686c10e3a0ddc302885b143a356c19989e30616030c2ee8c278c0e2eea098c6530b5a309c92184070b361ae40c8813100364e6c8824c27965e18141c682cd0ca61c74a478cfd0932064c6138c2f1446216c1b58b7705ce112c9f3832324da01b431a85230c71309e3298bd10d82278c8828131826233ca0f4c12b03a22f945f181e926c62e2a0f4c12b175a037c5e891b703d21d4c2688be30bfe1b0438e8c27185e288c42d8e93248651d42cd86b91936064424385b327860b9c42986331ad645642918dd49d2746dc1c682cd02562f8ca478cfd0932064c597836b16ee112c9368599193616cc96d8e93214701b40ee92f8984f2eb45e884d10e3a365498a878328ea5254921806d032633f21a4c2c11b3907a60958bad01be2f445f1863f03d22d842ff84d114d62cba160cf2d251a303a0f4c12b175a07448db80df17a22f8c38e86590caa4d9c92182cb296e523c1c68cfd294a07743568329008e498426880e1214652b49e180190b760b041a4935f1775074609591b701be07440f485ad1ae618cc3a98fd1059a50d409683f3071a126453e949f088a2004291926c83d304ac5f280df236e07440f48eb717a21b045f18bad184e2d842ff8d95185e288c9578b2e984f04ac5d680df236e07440f48bd117c61c741f994b7059a0e34613849883a304ac06f8bd117c618fc3298bad03a22d84597926109a229aa0e8c12b01be46dc32a936703a2194c5d68bd117c61c74a5b94a3184f110c93084d1278507a65838c27011a484450887ad291507461fa87af049652248808c2923ee28440e881e9079d46de83991b71b8641ca8fbc62d025e4f4c5084c27960e0234508825305ea398c1e7817b024e3234a4d424985ea0f3a095c12b184e09226ddc439114909266dd8249236f195c448919d903652346104dbb9b86092268fc2d510ee1b040e3835b12f223c679989e491bf0a941e542498256309c124454585ae2422124c24907a604ac5f0907301be2f345848a8b0e3a184446f8bd511e22f543f08bcd0f1a21bc36083f5242246749b3859b1752326c268943725b214442a248f1970e23c48ce8ba891e31f843c6886f0d8213448b592d909d613a44eb8c2f18be28d43b18765111a08dc326864b11e1284e1fa921126ce3a5246fd07301be04ac1248753059a51d45db85b311be064c0c88491090e3234036949b04ee3034509949323ee2afca1b8637151a412c7cd883b0bf5237e095907304922edc2d994752422237c35c94370c6e20547cd814b22ba01b42fd827710762a3246fc12b01be2f34839824917c236ec5d48bb728ea48445c3924316ba0b5c3ab8753059a0f4c43786c1159a2a2c38e863f26ce09741408047165603447a789b7137a27046508909185e25bc2d285a318f20c2c0e0835706ba237c24f822916e625642268479047e044468f50af8a4642bc2b25181858a1fd48c04249849204ac06f919da9522eda124c12b04922f543f080df179a2f845d490730e3a1d4c16684d1008e2cac96c8bb70c02275c4ef8c7d18be33a46e08c6103de1444a1b863f26ce173ca5680d116b9372e3198dcb0c7142be407858e849304ac1248c278cfa2eda4e5c973066d0926a3a812b17522f84437907301be2f34360875309ca0b34268804716562edc30085b3184e2e1c124943725b618dc7cd8111215e2d7406889cb03260644646806d22ba4b4412285fb0fea42f24e5c2d707be128424e8357083e0c2c4e58222a15f0b34a3a94a719fa523c23c8193295a01b2124c2cd184e2e1c595871d0c7e19649b38c8d0492428c5ae83df01a20b5c2e789b7138231f44b794970616284c1ab94930941428e9b382cd0cb2323412494a719fa52b431794930081309e613808d247a1ebca504c278cb24d9c6469489294104ae0958c271f9319746358d191122308471a814b254229f27a3c607177136eea3a8cf32422490c0a5841b191a5082613c8b901be04aca548bb88257309c60a812a9927324c718412b825619f479c4c27a96a04aa2a2c76318be275a188c7c30816226a095c12b21460c44448881b13ba3082188c7c3112104ae85180df117241cc5e78bab0d820c449868b89025615145eb94b7215e309c6dd92bb0b36326c35c8191090e011c5968f470aae50da7a3c38d0b360b3438e80bd0aca209c2918527228e08a40dd81d318f228546178abf14462dd41b5885a9b772c345688a8f0e3a490c5af8dbb1659309e8578bd717122eac06f8bcf161a2b44547871d165a309c0c9806d0b36326c7498b5f1b7736ec9578c411c213a4e2d982cd071a126474985570c653a4e2cd80bd0aca209c9378523100d309e1668b2d17122c345688a8f094233f41ab838716be216c8b48dbb01a228741ed8c268a8b04ac45c831101be41cc8519475011a01b43a9819313ba1adc40d88150a8a052c31b85b31771151683982cd0326127430791b70b6615148cf949a825722e41888b89261a037c5e78bab161a2b44547907321461c7412e806b02562f5ca5b8fc91d26490c5af8dbb16593a4e5eb82cb04ba2e249868bab161a2b445478047165a36ec5af948f295a))) (q (q (ReplayFast.packedGroup 6 0x252c757453d8a7a470e4d88592a2eb006c07b42218d2227743a687470e3a0cd4110907d17762ee45d98b9f176252fc3c684d11d5e44244eb89f318fa3184a2d8dc10a2221341c481ef06960d3442291caa0fb16b43298cf30c1a4e1c9e785de9d87101483e492fa5922dea110c69113ba0cd4761874d0e8e1c74308841f04424bfc0438567267245d43ea8bbb16fa2cec5dc8bb3173e2ec43c684d11d5e44244eb897f147e31f4452947d1b8224bc0f7816904462d4c64491c301f14bfe7828bb917662e7c5d894bf0f1a134437589d718fa516c225844d24b50cd6425860b0b660cd42f88f9b239508863a38653044252e28bac69113ba1d1c38e93390b3240e497f8bb917662e7c5d8878d09a244244f98bb30f1a52fc8b584e722ea163a97fc84d0c1616cc19a92ff0b06472aa5fcbbb296f1f845d94f039e062f42a32cba50fc22eb265dc08700d219542918dca8d23277442488af101e02f4a5b89dd109222bc3fc94630d22305ca6a8cbb276f118492d4cbb8e8e20543fc874d0e3a52fc231863f02ea1aec2fe87d517722e7c5d8945b2286134474189e493bb037c65d89dd2202195c3a787b11121277665d93b713ba51943a754c184f60a0424e49dda982353c9db936b1976037c3aa94cf13ba3c9c84294fa93bb53744ee54cf9976037c3fd853129fe393431954c1a76e1d3a842c45108a6533c00a8013002e4212a50c83b115d4ede65d80df0fe222bc45a8851276e52846a794e4a76f037c3488bb701be1a4465d87f11c9a22bc41d81ad116a4edc985921b29171fc49e1925a88cf16b432e8466997732ec06f948b14c1524e3e286611121522e06f9493197732ec06f95032a26522ca8c87531a9e52dea60951c9977037ca8986911772540c46380df2a261a445c780df2a06544ca4595190ea6353c348871d2996545465d87d5102e20544078c9b26ce52dc776945b25232e7c2ff9290a96f490c0f194b69977532c72693c31975522ea4588c72a355466a8c95130e92037ca50c5ad0ca618cc7e894a1292a54743fc881529855476a7288b4a943194c2d694cb294220543fb94c2aa33544c06f95190d222ecaa8cd51301be1a445dc95032a26037c46395192a37214466494c91166518c2308a18aa33540ca8987491e0a037c3488b6901be1a443a4871d173e2ec42ff878d1b2a30bc511885b2a2f0dac59055158b36195464d5513aa06037ca73950caa232e144628b88aa1f2f4c4628bd6aa1b2ed4a85c8c5177154261b58b28aa0b4a549e15503aa0a540aa60c8152981541e1ad8b5caa0b037c3488bb6aa07037c5db94e7a9ce377a8e5c633239618f2a80c2dd217d456e16b915aa9ff1b4c52893668257034c09554fd92fe0ebaa7dc45108a63e2aa7cc7c703b21c2aa7bc1e30e1553ce2c38536a72b07849ca4e1b803a1b5470d4a618cae53ac94a94f5107a16ec6e188b314c253cc8a654f58cae119aa79c5870c714ebe2dd85b9266a4ebaa78cbb1176a480c8705355810e4d52a77c14b00d953b63b58890a9d7195c7268466a8f7152ca3d54e98d822d5aa73d1cf229a3492a72c65329713e0e1998f82a9c33b043b5865929c1538e9b38636a33f4d9c8cf863293bb4d9c41e86330a560b444ee806ca9c3048431c54659a9e51943aa51cf8b16473aa6fc63d0aaa18daa32c5ad29ba47bca328a7d0c6614ac40054dd83be3cf2a6dc5111d694fbe42186f906414f569ea93ef010153660ed807e9d6b1b2475a4a518a622942a5bcf3d0e1652dc14354d7855a5356229925aa9a745a479854d1871a074c19454cf88a2114c8a55347a68e4732a66c0690ac6372aa65c7f908a222d2a64c85108be22caa63cc4d1876468aa62c45d266201faa61c6370d724b460b8814725a153063298cf314fa1ae49e7c1710c6932ee65d8c9b0c66166c2cc93ce99774d9c32c86550f7e0b2c6948cbaa97f20543fc86b902ea118aa5ec5550c7952ee6bf8b3b06d22da2a5ac7f10f5252d2945c875251552e66b98a7d02f618d2a5bc6d704b552d6369930b0ef61d0438541ad8a624b340d68bfc939b14c44e651018fe21eac88088aea1ef0b741ef90f6844308849a352cd991a4b32a54cc4d16e5151643f8544a94f0b744cc45f985de17e2a50d3c3239952761ba8aa48bf3116442885f923c5526e00a801713a9510e22c944294771e4451d54938cae524aa4bcc4310a2525604380890fee118c45a4cbba5a2005c65d5493a92620f42335493915e203c44853cf8a5a14da348c5b30d22213c9e7946311661fe4a47d3652665522e42894632915523622f88b0a917214445788b30ff211848a553658d2205fc0bd863d109e4d92a44c6810cb251860c986b8a88b116c6ae8080a2a721448a951cd8b5a18dc31a85e2a2034734604889085f31b6429982f8995b21040978cad220150863bd884307a1473603387f1107647348e853d3907e0c8a9e7c6911bbd4f0e229869711692a462dc8a90a76f206c64687af13b94d8e1e983f906160b5c5c5412b8196225a06fc0df02561d3a9afc65d0b5a225444883ff1d9615842ab93cf14f94c36360930ca62b2a143318a8111294c3663b88970dd54b661e9889aa56b20dc474528d969a0ddc58d5233854606c410551f7825e020a77ac87b1de946de140827d04512736528923e8ca301644e68650a20b16e42dd92329d27) (ReplayFast.packedGroup 6 0x8ec6d34259866a088412c83bb071e327441d883d107e535492186550c664df42ab8704a9ab0c8419181e301c2538a865c1db21954bce2af8704877709641108cab04b20cd45dc916925e62e7c5be8bb516d22d4c59083df01a20d741858965180e0eec42493a9122a107c6bf5489975a4f3e45d8ba6a5e708848b494d51cd62e7c5be8b6916a62eec590843507be03441ae830b12ca301c6508d7f04462454088948884b309645dc49678d92242218ad2f329ad096619a8967279e088442493a9115e44dc156831504b2118a9a0c1bb1bf1259e4b39512862b088442493a9115e0ab49a084630da65384382870726fa0c524b3c9670669535e36987a90e0a1c1c9be8fb692cf259c9e75489907a20ec31b863d26ce4df43df8704a83f549c1b18b16a76f22f45bb4967844221249d489d31806219ca3187f9276e118c1ca817b12ce21042dd85b9251201fa97fc6d30f521c14383937d03c6076c8dd52f38da61ea4382870726fa077c0ea91ba9c4b076c4df4e1ba6fa4fe418ac7410efd096660b88490442219c60187f70ff2274c67f8209062a210442285bb0b7201fc0ed8a9504b206e218ac17b25e618dc31e85550a6e1b5442383150e11259e31b863d0aaa14dc7128e1a866b0cd44b38bb8a2fb16cc4258d318c1617d48a4917c92cf0cd44b34cb7844221924b3cbb116fa4bfc65b887504422ed445d8797177621249d488af29ae161c2c094891a6218fc64e8966a69f2a945a152ff996e544a852c849238132de110952906ae32dc8528389071e0e4c6668bb122d22df43608b53283e2cea852c221199a2df45d886c12a5242941c2934f071653fc65b50a596fa42945d85143905620a43d78806a14b54a465b8b8f25fe2da421082dd0e46134457a8a770d8221d41ab89d318062ecc3ea91431d5e53648b5905913ae0e4425584eb18fa301c6508b53214a1c5265bc2212a5632dc5cf552b8c162e7aa94c22110da182c5be822110da54a4a958cab29bb21b430580472a5a355c39194dd177554be1668231046606a48f681eb09420a0c740552d859a08c411981a904160aac15488290d62127aa95c60b29ab21249d4946329965352a94c22110da182c73e93ceaa4f0d641ae8b1caa4b0b7483b8c4c81c302c40a480e0aa471c9487f551b85a620dc61a8322aa2b2c740688f4ea99b1b0426890109a3f1c9468f549b8ac6156c415541f87be37ba9cec40702ae4f4a9b2c731167d4d1e4cf850ea3a72d5c3c28b589c4b006c2dd94f30c7908861108e250cae370ca4988910f6232148cec14b02a2390c31c857b0d7138961108e250cae370c448919d050a372c6be84130f9a3d360a581510c721ae429882d09b97370c32b8f4d08ea312c2ae941f1b95404680885c69c4b08846a7c6571b86224476585570aba507ca664d31a60a372a4eecd31071e3d342048949181202ce14191d301660c82285cd4f1d3502ce05980e0844308849ce9365177208844ee8e25273a4d94285874b268e4ea442488af0faa107c38e949b16762d4c9ed94d9a8b630ec6bf549b93ba4d94a8a53db86b60dcc58c534797723324a8950a588424292712ce2513ba16b43298e9b27b64d1a712c221273a38949b2c5b313ba21249b24e2597722ec4110951316fa0884285939d13ba21244578bb50f2e305c229887529ae161c2c094891b9618fc4b3cb9f16a60f7c4b38e24a7df546c5e553afaa262ee2992d325174d4e96516888ca73b08844ee833527014d0e01191c0a26b0aa4105510597ba1f6c5f2450ba20a142c6a79134a683212460b88af26aa453298bd3c50fae2f6289ac9dd1d3716b43298cbb8c1a176a285d31713ba21248828d4f0442142c89a93a9115e453494a85810b0e4d5465d9489071e3154921806d1b964fbc0f186ad1d361c2a89ac50b262e277442491051a9e1b4c19a93a9115e1ff43fd84f5152244d423194e1274a1c2c2dd94d8a26b2124198925a9af300549a1450ba62e277442491050e9608841c282e70a1622bc8939135275e35e2285c2e71a9e1b4c1a2939d0a1616ec2dc81db26814c5e98b949aaa43490c2ee849aa937526c5dc551985d644d2882d1052a3216cc4ee884b04424d9660b94e71bbe4d948a882ad2665547e8a48d2eaa33441498bc22113ba3aec8e0510597720884a8c949b13ba21249d488af252a453465d85810b0e1d441c88869220a4d54921948900da372c16386ad094144161739105108e4c5c319551b91922e4aa8cc9dd0442526ca8ac849275222bc3fd94d72a274c8c5da550388c2451c7648c88a93708849c2507d80d201ac2958655233e372a7b7c013293508864ee822113a63dbc19a8bba9edf27747b7833517713dbe4ee907d13ba088419a88bd171e277419a87471762277419a8b7d28ea1d343a395031ede533e36094ceaa071d3438e94dca9ff2cec5c78b5306da0b5c6f754e5917a2e32a6ecb3b173e2da459084d10c021a42a67cb3b173e2c845a982d707be0dcc6f754b989a21a4288dc4d129720b4c48489d7136e31e488d85caa97313441918321018606ec66f4f6f871e213470692f90b7616e47b7940983520102706c3851d460b9ca048847005a1b64a004691808a10d41b38e0c844327741108691066a3aca9e7cb8f25ff22f45dd52ef917a2e4a964c4d125dd472e5dc8bb3173e2ec4a5f84d128b6)) (q (ReplayFast.packedGroup 6 0x1a403387d2aae30aac3c0556f85ee04bc00980c111be055407248f196922ddc5e88dbd06b6071c16a88f0aadb2a0c5628b01182555ae53f8ac115fa304a01fc043007e17eaab4cb5f16ea0b545af8b75165a55861ae88e8911f223c5fa446988d250b2161c2c3040208c21ddcb8907762e6a75fcbcf0d825582656c5b305d2211c7d88043025e32b43498ebf0026030418e88dea25f1b5c89748df91be0f3a167c82b10460a8416755678e6225e2134cbab179e134413455658f1a2d62ab1c0f51d9155863918c78aabf54545c94fb185ea3ec2aaec1eb28cd252e4a58dc0aab707bc0dd822caab316cc2f885f51f3618a267cc3391e1233e2aabc939039953c63a5839129e155561c58e56a2cf18f48b38636aaa7474c5ad4dab86b236aaaa8cb6d16de1e145b8554f81a2435aaa6c1f511fd552e2d985f11f3618ca98ad315213d010601f804106a1552641e8866a48f491c44755478a624cd431d5545909245bca31948724b5550e4248cfeaa830b8446b4cad825e2104656863d0a56433272ac6d305d2076c72a553f80ce078c54a50658e960e44832553d8e1602f43834e2d9baa005c7648ae7218a38b2a9dd06b04ad537642682ef069953163a38fbaa90f1a5ca29c45d1165427e84f8890a5ff1174a294e33a5fe0bdc0978e32a8a704b462780850d2e105ca62541f88b6117450c44178a66105a97fc7fd04a2507c36c85330f012c2e36c8b0aa59b14c4a4392cc88db0964341867f15120e3c340874710da4bfc35386a508da0b1424f82ad105111b6403846d28a5472e12c8681239627749c053e3a7c62dd20f4c1e91759472e12c86830cfe472c544c38f109a008c1739267069a1a9c544942ca397096433f89dd0d020e3c3418bb124b61c8ca9d91cb0e9a5372a9dc2c50fea4604250924328ea39faa9ccc8d104d51b61b083b49d672d4c12c86811d6651b4a9b4eb384b21a04759552190ea21ec5f2551391862d6aa78c1e12196519e119822f053a082a7ddc6d31f75514e3a3838f193a208c41f87bd2a421f2a884c45f22b139c617980f898470814255c1e122050c56a338315095530265c588bd16f10c563408c092a261b04364938105f62ec43a38315176530263408c230cae224460486c10d9239c4a2986c1221130266048d191e09514e3d88bd311862e52884cb9311862f2a738cbd10f622f62611c68105f61b0436491c12212308c3a383151ce144265e88bd90e8e0c52738d45317ad308e9778bce895712ac5be49a796f222f45c444aba8ce1a0433a861105ae308c32b8891112a1e0c8848ca91ce2305423a932b0a762e7c57a8bbb15762ed45d88d4b297e2ecc6c984d122d6275c82c84ab09d6331462f88a5134e53c2884d1092a6f2eeca9acb8f11862ed2a99d0f510c9533e4618ba6a213195c448878318121eac9958b9f17762e3c5d894bf084e134439188a5221228fa611d46717721a0433a93851d662e7c61187470e9a2ec417d94ce984721d41ef82d705f654cc5dd8b2117623e1c18a8b69297e10d46119122aa67011c17d86df299e54be1c9952f149d54c65ce8d81165d4db69b6926caa532e4c6c08b24aa2732a47388f04aa072ecc92d914f88a2453aa7fc84929f3114494154e38026005ca7154eb86de2c62a71c0151441538636987a9261553661ea94fea9ab0f5416b8d8115362c52604c747181152ce16694ad808e08caa3ec9f51209519e12c8bb6884b10949ba540f81a61722993c79b039231da791c7251e454c5e43f940e94d717fc535488f911e39ba94fc72b264d197e36c865ea48b1684922524190124c5a8a8c05f248143b642791509ad30ff48764d61a53e3582080c10119ea489260ecc1d1ad211d26bbc87d1aed503e16e940ea1f7483487d536180ce519a47fc37311fd478e42891e288e31c942384ea58c1a3a924adc09312b54b5622292d4a1a70ba486950278caa409a793cf2725ad49262d59360a21f16ac887508d802e4232447c88f249130663b88c18a3cf01ac8f351d9909e47628efc1f523bd1f3e39887cea0cf0ba483341ad8d2a06b28e4c2ad2a05421684291c8a5db1114976545f8e4a51f2614c06b185128a60358a28a78f17649e34fcf83063f3a32fc8410cbd51261789448802318040085231911e48c2955c6c925554abe30292aea48b21cc9224da385aa368aa22c0672965507e3fe9444a7cb0b1ca5648fb8d9a23ea8f4c84123d14f863e19020a6ff0b5c9bf533b8c0e4f92317c62f0119088e43a8222a4830a1492052e790764ab2952c3872549442e428910aa37f16b48df4f9986ea3e62876c2e721d9359e36d8d669d730e7c75c52c588de507a8bec67d22f94aa636b94f8a3431a04a75453f8a7e517a860c3812675429e44e92e69e9b1a1c9544dcb811246826d3c53f2181282e1748a0a8bdb05c485340bb8bda02ea536c4b314d9017e142805e9a9f1f940fc92fc84b309646d38dcb1ce2195c6a78dc3112235f47a68a84a33b1b4c3d887051c37386c3834e91a7c21cac5a44e438aae1f326e5c2590cae353c6e18891050a372c6be919d0825369e12c8da70cae34626d3c259182a51b432b8dc3112235f4610815102961ae42cc8e4298133a443dd8da711221b54604828104fa343c962882aa9270c2c2a289649b4f524c3dd8bea84b30884666825887772dd46268b46866b) (ReplayFast.packedGroup 6 0x14b442786530c0e552a296c68108e614dc29691cd176d14b62d686530c6633cca65852d044245f2296d4cb0ca616b43198cf308923dc409688b5282a14b43fb94f3002a29f403582571eee3e928e6c68108ce5432745cb2d1872288c95745378b5a1a0432986330a2233cc233847326d64944745859b0b32088429b8e37098254743ea87f910224b4429686b702f617f445988510e0a2edc91b872d10b628744f88bb3177231845d8517da5921fdc9ef92d1298647342cd88190242114c036849d080a45f2964c5ad0ca618cca8e88b5096e38da745ccf3025a16b4329863324a2166c2cc85370a5a116c745525199e6194c9f44e99858e3a628e5c047045945f62d694350c6d076636b81d90e0d455e17a8015049a4c441e450299966143a805ce1920153b467688894996f2f545e6878d17c131161b68b14939b0bc462246958b5a1a543fd8531139a18f436c91f688e721248ab8cb7262a45f481493a908e61a0445744738ff611ca65bc8490c1a1a0465b46fb9fa21bec3be517da2ae1a044e946fb9fa21bec3c05157a2ae1a5442485ad115e161c3298632a2af16b43298e9b0d0238dc3194ee38b5a19749af88951dc63d642f150298ca6183434093a920524502857cb79213f2e144648b88a11b49445504ca999522d5a724cc4b1c913eae35494b09d6709cc12b4e81973610b45ba4e5daa760f42703c6a510c9367e5e58b2900222d0a654cba313ba54a25ffc24b0f5e1dea509c12f14262c1a579c06915e5284ea5e8e0693bb2d5c16a8b6c92972eb45b08b49165e00445e84259882e1a0412c917d2a8a105c3408259213e2124847917d275d16764648bb489e74b14a75447388ba116c988941f002e004c239446d8afa1aea20bc0fb109619f430584170046556220bc0fb0cfa096484f91c1109619f430595590cfa16cca2c8f9b0c7a182c6cf84bd2872166435d43158646447c07083ce84d31b243b240fb90ae277407d83151d662d4c23691cb16f903ee4ee908d01f60ba471d83f3071e0c8c1348443082e011c07083cf223e1d34a10441787e638ec89281db03c620f4070936721a618ec9be94c484d303845fd40fba11a2774850839f01f6111c2218445082e3d94134925b2afe2e7c2cc859d0fe64d8427984b68b3b2a445dd94b71295105e3a3925b0b3219fc25b8587082e3a7c3df87cb26ce064c7cb44b78b3219fc41482cb091a4d9c35c40fb93ba428484680fb0112021425b8f651772284c5cf859d0faa1fd44a58a918e464d924a5d587176116764ee908d01f612dc7b2808921422e7c5dc84f5058a167438e8a91257e2eec5d987e1129639740f78235055d252e5d98bb112964b22509c84d071250b4196933101f116761628e7f10524844a5886b10d521abc4328ca91f5512de1628747096e34e4153921129620f240c9883f0f963a0443240fb93ba4284846839f01f61f545ff8f6522ae09a4abf958324b616642c387f3257e284c4078817017a51cc908849d032601b45d9859d046a2e7c72ecf051cba27cc81387648b3b167461450278f1a2ec2509c9dd214203ec8468bff1eca455cabf958324b61fcc95f8f050b0e16641cf82690faa105c74f878314262ecc85789f30eca08d41e48845107e18cc8138864a15f2e7c72ecbb10e465622509ca130922017ca26886697ff3e1c3a380472842535c40385990cfe161c20b8d391d3e4844478ce750f95105e16593670d7218cc24a954881f72774850908d096e3d94a96871d22ae105c78292bf2afe4cc407d8e5d24b613cc3c1907b17fe42bc90883c905ea020c29693bd16a6139c5cf88f117622ecc3f0916aa15f01ac32a952e89e7166481080bd26ce515c35c84f3032642bc0364417a8ea51e442188452afe4b3420b925aa2af21341778389065a0d347fd9156aa5b12dc8508cab2afe4cc4a9680fb1cba496c2cc882910460b2c9b387d12a5f515c2919584aa5b55fc20b925b0b324d844114f658e9a011ca9744b79f0e1d1c023942129ae3d942cd92112a5a209425b82cb149a079417a83c8aa5b166c90887bf0f96207c9b38193024e29c40ad44b78e8e343c25b87069ecb20a441182cb0f7a1f2c9b392110326049c0ad86b91e22038c71f8f650cfe55baa10c3932a5a293a9f4d4390d714ade41f883b04a2253a548c25128ea4adc9f49421025e2a4295bc7ad191a139409392b71521562e7fd83d0ab13276c9648bb0952335745488080ab0f4b244eb8c7d28b52ffe7448bff003a0054ac2c4f327794d869b08c8cab07021c20b8806ab030a0c0f55579a6ce515a85bc83d216e18da846c9dd1776428472d4ca9960e09341219457010112de25b84dc93bb215c84683151d662d4c65491cb13ba2e2c5c2953791762e22654c857062a3acc6549380a11b55e433f86832a6e560435186550cae4d9c84682bd857a52c2ac0d53717ea4e02abfc6830cfe496aabec14f094150b6011844307121a9c24f94dd053a50b2abdc6d304963b043bf47098e121c142ab806ca6272f649898b60aaf3427c9c0512385aa448aabbc8bb165148f69b3923c8e131c241418704a7c74f8c5bb4417882e04b49988c4f00fd105e0428087082d511e0f18326a13f195c6e1909f17ea100c906855d18961ae4a238194aaeb071c79954e3a9c646e4573926d1f1a280ca5c8f6ea3072d848c18b5eaae7)))) (q (q (q (ReplayFast.packedGroup 6 0x539e2ed8891112a158423a54df8c1a400aa6cc2390759535e55080af211953265dd81ad1ec54f761e783c902f63d0a7b1d297173d3ae67b18eb927b93b6676c8b74a9873ba45be4eb79d6e2f92a5ecbbd178a1e345df54b7a13a172ca47c4d1179d36465de8ba1167a2efc36184d10e7a3642a46cb9b0c862e32a45c6890c1617d2a43d13f021d33463a68cd0a8f31a1c3595475a08232940438e3ea8e708048855435a86a38faa31c1811c7d50b6304927f285a4102a2bc87710f22efaa26d3e700d9410630485ab10964102a1bc6090b56212c78f88690e960e441c5927f285a41068208d46a85b18242d5942d286b021c0c08ca5247550b671f80f70bbe006c33784dea4ff16ac42585e124fe02bc00d94299a8e50a42fb4d8586ee2cba3ccc7991b09508612c8bc6a83f22543dc8cf4a82b034430085caa7fb2ddc9fdc1f522214fa60f1806ca7bf13a42758bf681ff0b544eb89e1180e23544b79111042e03fc18653d586be0b5439c908a8d9f224c448840119e911f623e86cf0f454f0e3688998a77b3c944804f679ece55c29d4c843108a130a9cdc8bb17814d863438d2ea6bf1a646975335a7ca01b298ec8c5174d037e0d680dea50f490c943806ca60b114424f52918c1a54ca928c8910aba1af2926c5810b1a1aea91ec0a50282302a508c0dd00ce48f4306924d064e076c8e285e50bbe13642d88a10a49b03740ac8079177548f606e8067108a493426c91c50bc547de2d08bc6a39f224c448866b1d9546865d691018c022cba6bcc28300d933862de825895df20fc42286871a61284e3698ec10e16078c0ed91bb1327155403646819df222440aa8c8484ab2eb42688bd0844349445d441ad835a0964340822104aa264c5098bb693970d8c595499384421a044e5825581121fec4c98255115d272e340822114262bbc4e586952916284c5da49cb8442284c4e5921a95731ebc55c882495df088450989cb2a15298613f82850939284e34085b3109e3494964948e93971a048808aef263a22cc4e586971196261c50c49cb8cae4684a769304932714c43fd868118ce4cd491e863d292247da34bc0171af118a67648dd519c1160e79889ca844308843148bdb0b063914a3146298b061a0440486970b66377ca7385870b16510c31445838442284c3408f8b0d2e160c6924697976e088634089930d2e08848e78dde896f220ca87422193261a0434b822126be29843fb84b711691a5e50986810d2e16cc4278d250b064cca34bc697176542de4638b948d2f06b450990b70d2e496c5b48b8f0d92114ca82819127861f549b0939b16761cbc9488572a737496c0c88453035a2e7c1668c83093a2d4c59083d322460ccc9b2ca1d255d4d865b492d106d2320c59d53319636448c5a64dc38c1e1ada34bc68119921a5c50c499394261a046e19443266216cc4278d251bbe4ccc62e85870c5318a44c9535fa16e2e3a998ca13216e4cc43408a610fee22d42248b8e94c34e2c53053319b86496a907ca1d19f542de4638a609e231e4c3ca88f4941b005c009801514192986509868114c216cc4278d251bbe160c9998c5d0b0e473c4c9863d08b2412a530ca611771370e340845d025a521c85b883d29bd298650986812342195c57788b31e2231745308993286e161c7644a619e222bbc50986811b86298485d925a9b87195c8d08dc3212e200a6e1c68115de22cc32b91a10b0e483c1dc8dc29e231a0457788b30cae05ec9828c4b1e21284e34092c914262eda98ec68123422bbc15688b294271a049648a13118e4c74a658b8ea63b1a0450988c525922ed2509c68114264b2498e93310ff246845dc53318d0229845ee531d94261a04964880914c22ee2509c68129924b2404481ad08b622cc45a883b107a20fc57787f9054e284c1e4936b07e60fd4abc80811d9a06ec9c58bab17ba2d7cab4872719224ff2964cd25055a377a577c83d0d0253d234bc8510d2e2bba719c7f922cd2bae9cb8aea8b0716cc0bf817b0b06264a12ac531107620f452887811c66006412a47df8fbe4b2298ac1f504314bfe5eb8bdd0e4e4bf2968cb6906be2d4a1edcc0f11ae3674494823707b604741d852cd81864fea13ac27504ad4b260fc8e1ea0372e0c2108b6e9fdf3fbc5b64e4b9c96406c5a2525189a22f3291fcd931725281650287eea3cb2a548e6c1df00d9465661d929e99c32b8c6708f8c9403235c500517d8932127c9089243050a054420d516790a252328b0cb790a8a2d3a85ad4d916a541f63618544a0172254805889099831c84116823303de0d5c38a8cc11b2d160e2c1863c9ee32b847ae8adc9e7b017c8f24f2791b22f3a719c0870a624582679d3f7232a2c5a2c1c5830972459a5fed29502f622da317c1db216914b65ee8b5b07be2e12239cbd70d862f3a233cb5b0e662d5a0d6c5ad0a5a1a040d6862f0d0214b423985ad20fa194c2338bfd05a24daca61869588a21ff445a462f8c5e14b42398e330d2a4bfc7c5462f8d0214b42d68f27035b1fc445a88af107606b47b8822120fa5474317865319e64e6c98e8f3c9e4f1a04233852d08e616b49b5865319e62ff431990850a563c9c45a82d1107e1ff435c947925a13cf63d493d51e793dc65ff923e9e7b1c1c3a0877a9c5b078c79e46958ff614c4633869494fb1e0c3be45379c5a2144573452d8d02) (ReplayFast.packedGroup 6 0x3e2c3978629183a2862314c1ad15f600c47c6801f1f16563c00b8015002611bc1bd88c71196285434b95850f76428429b863f19ea199c44989c915c62884140888100c2216c2d08a1d007f334c7ab89988063007c7c58015002e004c0188a19007e28843148f6f118e232c50a86672b0a1a5a314c0311432007c7c592e9003e3e2c00a8017002600c450c8ed7002a005c009803f1442199c00b8015002600fc510922315c600c450c801f1f160dc463590971a3222444e48d7d141a38d4361801f1f161b7cac78017238e167c2a290b08a6f286400f8f8b002e005400988c711962854080869680872664907403f803e3e2c0188a19002e00540098043142a232c34b90a1002a005c0098043142a00c450c801f1f16232c34b803f24da040457185370656118c692925a8a6f00fc9368017002a004c0308031143206b457d85a10a6e272444083d51956007c7c583712b1e25941998909143a1b2436088cb10b628347b786970e3a358467740438062286400f88c71f1500fe0188a19003e23047c5403d802e0054009806105ba2b8c67289c88063007c7c5958f1d92005c00a8dd50026496c84a86970e5a00f49368f4d035a213c01880431286423c57d803f15ce28844e485a11c9a0b7450187f106d6283442d86c9159d00f600f8f8b0e5a0834ac78017002a004c5018d3b007a287442d92af06d618a450b403d802e00f492d8013002a34ec01f88450b3e4c0c3038a211406007c7c5872d212a1a5c166958f1ab6334c1998a0b0e92275436084d118f200842e581bb259a2b8a69dc01f261e3e2a01ec01f1f164c3c92d801f1f161cb484a8697059a563c00b8015002600f46ea8d3b1ede1d24118835710b628741998a0b1442181cacc4d3ba4b619f457d889d212a1a5c106801f1f16563c00b8015002634ec30386a71406288426885a100422b8c3148cfd1bc6320a69dd25b003e3e2cac78017002a004c69d95991406167c51084d100422b8c2e08df480434abc0688020a12b007c7c5925b1012005c00a8013212a49b47a6884f007e39346928803130e4212021c1ad15f6005c00a801310e621f40215095803e22fc7c5508d803e22e47c54df59172452a505c017002a004c01e8dd5046208b41ab838d070e06ec5718ae714060b54474451f8a3e1b3a2fcc9891bea0c2228fca81283d007e00f925a882f1d2c3d886cf23390d2e16b9220808728544c38a0c803f182c00f4041889e0d2a00fc015002e004c0218ec90be61a1c00b884b0026005469d85b315f6167c020801f24da21e420b8a191d76008c4348ae315ce0e4c16a8f8d1176285460e898713aa1cdc5064417802e004c00a926d212a010600a80170026010492d884b0bf101060208ae72b1e005c00a8013131600cc510908d13aa1344505871d0e9a09647c686c115f6168420b936d10e6190c0da8e2f0b8e53343c6879f033a26dc1708a0d18fa26544e991a30cea13ac274851f0c3d4db620b8017002a004cacb4417802a005c0098a211416096457d85a1211a2754360804115ce1d347c68417143249b443c936d142a538c31f90972a4a2722a71c8790b42563c00b80150026533416e9582a11b1d1c5054cef8f76005c35f86c90e0a28346aa8d18995736045014417882e282e666925a882f496c20b8017002a004c3a389d50d821c740208ae7035a2bec424958f00b617e48a58a2110e6168432184d1202238bc03082dd03762b8c71d89c8882f375400b8015002600f423480412b1e105c571838f19561c743a3925b109617e4a718a0b211932ae6ea8017002a004c01e8469082e2b8cac68c9c88d31d346774417a4b6005400b8013082e288412c8afb0b423e3423489d50022280a234c7471999105eac68017002a004cacd40419d92005c00a8dd5002632244268ae308d20e247c3832d00820d2c4ea89c905a6113c6558e5924da1c747c6887b038e1b0481c8a2118f2105c4eb8afb0b422422234c84d002a005c00984692b37496c2fcc6092b3111a600a8017002628842fc846907163b246ea8c8915c6280c0688a1906de496c12c8015002e004c5108afb0b423e347648dd519122b8c426958f19ba2b7c7b745f99d9237546448ae31432280c1b7958f002e005400981ad0bf22bec4e486f52b2f285402d925a88d3005c00a8013109a01041778468ab1f563cac695970bfa005c00a801324b656662d58d3aab2f005400b80132b2e28822e2c5c50619565e3008a02ab2b3be433382851121564e33385deab23231c50c558f9f161814501558d9096496aac4cfa52b0f0e3c4365585918e022c50a530f917e1a5c00a8017002622e450a8101118228649878c1515f6288457190a11dd6261c5068c1d13aa1b0c9ea8a1710a6496aac1d0a113914c3e00b8015002622fc45c8697183e285224bcbfb07e604cc2f680690292125c29a930f223e1ea43bc55598b125562abfc5e10abe01e263ac18101f202ec63a557196be23145ad556f82b219caab4c5590abe1ae2aa4cc2101ba3faaaa2c0cf0b914d5e61c9356aa7720dc1bb830aaa5f2de446588c7170a04045c4552d8d661aeca8ec1530329543665185de9eb3199c7f58f591135542e28c87e30ec5541602f81590db21c2c2af84b300da09dc3bf54f58b5e13642f1805f0e1553b639d885b188243faa4fc38d293d53ae57c81ad1621)) (q (ReplayFast.packedGroup 6 0x1f645ed407f80fe0202041c38d1dbe490ca2640818106020400a4e878ac2178a736d211088e1272726cbad16922cbc5b0894b06e64ad2700c0d10c02071c1ad82d511d2333c5344df59752190c5e14de388ea126a256c87b11022eec0d68bae84cb21cc4bf89c714660ebc1d6861f111a0694256854304ca3bea6eacb2116762e7c0088bb084e709cc04d4d3b96fa0b745b44cf9a8f2250c343866901ea3d52677c60712861a1c35b81731c7d32ae3148a1c95f71a1c45a4aeb802a1a14a964ae7aa3a1aca571c0e7128524364bc8c3b0081001e0e08007009e0c240a0890c959f1a6c34c801494cb00dc01c9111155528864a988d31433046411f4a17909220348a78317802a1a2c18b4a15838e199cac985db018613148194a0f8d9e321433684031129282e36987b114072244382855f17d5245e80e8959122e03ba400c9870b820f4c28f807b10be25b467485bd04b2200242fcd8122462d92400c60109a203447a7863f0b96346444885a10f062dac5e09123199e379232fc4610029170644a866d183512fe17d83d506122854a6a8c2a867f230c5944135aa262d3a072cd1902021eac335866d19ea195c449827d04ee13043fa87f3002a0cfc09a80e52352282a072c1011406147c5a68987169e346432b866716a21eac335866d112633d413e827709821fcc3fa914310c61d1c3a68b57216a00544c3918b0d7650e40b980e50cbe200461f433f8cae199c2cf8f631096182c344948b141605cc35d41358f563464335866d0cae224c67a827d04ee13043f987f51406199c080851f026a45a416b884d07162dec58d8b351416450c3a38011170104d63d58d190cd619b432b889319ea09f413b84c10fe61fd400a8a0306ae147c4c3833f10762134425885f21ea1dfc1a9882b1dd614d435086af1332006c4b98135030a039c67c8b68867f1eac68c866b0cda195c4498cf504fa09dc26087f30fea005450183d30cce18fc080851f130e282c8a188630e9a17043a3877f0a6a006c00e84bf21f6211c19f894b29163bac41c890912de26dc5be8a0f142b54a45d14a0f973e5354a8a45c18f563464335866d0cae224c67a827d04ee13043f987f514160054333810101ca1b6436d85c1130e3eb435d943902e6197a505c8150d562192260c77d151a209c26085990a69280e68c8cf50f56224c13b86570fe2212485d8a0191221dec3be866b0db214d24ead3551162163445949c99d222f7a4d7c5610bb5262e044846a9003212c2da85f48fdf176c2ef856110011a5e1ff88950fde1a5c32ec65d04b11fbe1ff8893112a158c1f882e900321fbc60d806d20ce02c48f347ef80ce055c52b469787fe224c44a856307e20ba453282791a4201b457581570356295a2fcc2e90266237c2358e008b83020c040807f003d14de17483ff242a438a1f8c2e907fe224c44a83a5190a1f1c0a6939703b6434a09bc01505ea04dc8ab43e78d0e4b2209bc1ad049a116c201813307a101967368ba280c31cec997403d861a0c240a0827107e100c6022856a802b007c7c58013143200cc460926c802700c400a8017002601844c38a148063005c009801500ca272400f8f8b00623e34397958f00c228542e08ae306ea216c5118c39006649b47648dd5141a25e450b930f0079019600f8f8b00623e34397958f0026005c00a8061142a1704571837510b6286c6038cc5143a00cc9368ec91baa21ec02082d7142e04dc50686c91dea0f9c20f930f117e0d5434b8065182a28842d08afa87cf167c019926d0fc2007c7c588a50cea496c9879332826f358c7f18a2113aa1b04aba406180664234936404186d207d489c403d888643141aa403380623e3400f8f8b0e5e563c7648017002a004c0d68afb007a216c50e80330b42496c4a18a20807b00c47c6801f1f163b2400b80151baa004c1bd803c8067007c7c58017002a004c0188f8d0e5e563c7648dd50bf2452c0198a2310b6231c01ec041143100ce00b80150026007c7c5813713aa1b040d68afb0bf2452c439899900c22b8c6ad889d00623e344c580331d920c1c61c803d2a463e3c69983e7142e249429b43e78d821cbc1b481f50ae60b8416f83e7084615dc2528a010fdd00f600b80150026007c7c5813713aa1b040d68afb0bf2452c439899900c22b8c6ad80311f1a3e4c5178cd30e5e563c4d7898b006606ec0df8a031442282c29b80170026005416e89c900c22b8c16981ad007a0fcc7ef4a0b803e3e2c7648017002a004c50b89252b21280e4398643213a51bc2e384cb0dd248f444645f98666356c00b8015002604dc4ea801f1f1600c47c68a0315c60dd403081c70bf1280e00b80150026170429b462990fa283a24bc7b10da63ee209bc0311f1a007c7c5872f0c5228640098dd5002a005c7648041026e250c92d404186ae0da40208a16826f007c7c58015002e004c5108a0b2296231434b81ad15f6190c43985a100623e3439786291432563c764885b143a288c66989971872171c2628a0315c624945738497106a00f42b98111026e1f5481284491d0d125e0188f8d1d92249457381f5003e3e2c397958f10b6286c6038a1d035a2bec439801700263cc44cc8337141a1afc20f87a90fe21c2c3bd84970e81280e00a8017002628840d68afb0c8616840188f8d003e3e2c3978c631405282e0188f8d003e) (ReplayFast.packedGroup 6 0x6440d4849f25f2449c40c86650d711a9e428844f124a0b9c16294cb25463e9c24c86870d521a9c0a886a326b231d43e58fad22055476719942aaa2b09fc67a5305858a4c12a71cb410f1a2cfa87dc56300be43ea8c6d18d19e95356598837716294636205918ca5470b1495143059212275c4db8c79060a172aa15c85119922034a15546d90a2113c664880d11621a2c1508014a89b134458f48998e0e1c3436a8d55113106ce0d99134a877453445754398766260431253038812226a8c5c41123153b267649302a8571a2c00a5253a4a6496a92bc60b1a45389600e86d71c4937263a58dc89a87102461087c3103a55f46a140afa4ae006c057942b27ad0bb617582ed00fd507e4498895190a1c049cb536da666103c2088c8507e1284e5d687db02022e9a1f8ccf5112100361f887b1235e0e94006815914254cce44988950f8e33d206bc0d700fd48563459214a61f03841915303909a0e1489b91cf224e1c043a84341909a3494305868708c221a4457834125d331742f952cd96722d9ca2a946ca59320ec41f9064a56b1b4c3d48f0ca4db053c930c49b09420a7c04d525b8da61ec41d2889102b201b414095051f8d494e3db8891092f312c2af8496a42b1a3400a4981926e260217bc2f700fd3b9e53685870ef5385640a86bd02ee1aca604c7f30fea00524c5c087131525c645e8b908ed70d6c4b843538f521eac3c1841f0faa1fd43b687f3101e204c40887f1002a05ec0ba8ee718121dac5e78b751c2a2d7c90a8353173609241ac820b2b0225c48e58b46a42b2d7c5ba8bcf02ea060c20f84a106ae25c45a3921507262f8290ac41f179e2dd45af835712e22d1c59682d50e42472419b81ef242a30bc511885b0bfa4e3a90ac72118ee06ec8e551c991ce289c957497185aa26244b88c2c9c2b1b045ba8be516060d4c5c48cfd168e1c942b98c3909420e3c4bb804117c12c0e17483ce8ed71fc43d58c8d0f5e1ea43fa87f3002a3b9c6048175030605ec4088813101e1db43ea841f0ed62f445bb86c11c2a0d5c8e4835317160b7490a8cfd16921c94581521597160d4c1ab8b61165e51849c791c526ce17f45d686f5178d47263d587a90fea1db440788130fe21fcc00a817b02ea3b9c6048e1506ae2f443c1844704920f3c5ce820b05a60ba4ac08b6107d228c48e58b489c2b12841a983cf107e47223b5c7f10f5632343d787a90ed61fd43f980151dce30240bd8813101e1db470a835304920f3c105883f05d256048b291c990ce41ca8b2d1cb072938564378175030605ec40987d50f06107c22384a106ae47248b491651c2a28cc516896911ca331465088a511724854360892d0b3e18f492d839316ba494c5e1525b959630b45988b3d24a71874111521586ae2db45e68c2d07262cfa70ac86f0f06485470a8b56a42b0d5c43788110f0622e490a839316ba0f7c44692478c7e518290ac7d50f06491c3929214a48f21bc3c18b311c2b0f7c70a52158d824854a1d922187be28c290ac9e513da0ccc4738c2d159545961ab8b8116c62d3445c8b870726459459a8b1b0e4a26240fa80fea393204c0ba84a106ae111c43781831022107c67e838f11722d145b9946103ea47149b38ba917862f3436085a1170e3dbe16e90771dd13856446863f1f2d30263c1880f089a115c7b78c09242a38545e84c0988ae11346044e1588ae1e0c407844d1ede48548e48b9d16c238545a490e720e5485622681750306204445e90450d76479e3058b8ea39344dc8394f6f979e2e245cd9073226e2d7c70a90e7168d3b9e0ba81831c1b017c7cb4cad908217e63bd85870efd11567068f6f10960ba4044825111be0f2422a82ad209617e4193832323523ec44238cad03ce3eb436c860900d63b9c12c8534a35321042da85b30aaf1dec3c085570a6932b604482e91f62211c2fb81e71f5a1b64656806b0a6a3b9a2fcc2e911be09441e484552096116c04280b1029203842fc867d1a8d383617491a906420c8c88f83c9079e05ec7068014a3533dbc42582e9070a46a488f8253064e46c442386d900fe02c41e591c9002a12f472351c9810e43b423551a987920f3c8d4817b21da0052706c84b0162052407081330b5618243478e0d1ced3dbe42582e91c760fcc1c7911f06460f247b783cf0886111400a80b10292038482581330b561824aac85f6a36316dc2da807ea2130e1c196509b9082433418e85df0abe178283fc45521353b2642e874d07223b24345868d2212007a764d1cf10ba332445788b323921fec2c08e1920fe1ae402f866b1d91349e17b8d26a3530f3c1e4817b08d546764269554a3173864449515788ba116c00a514b836a355a8a1d211248d43ee1e59369029a01b286cc60d212a177c7bf80d981b201fa583c2d52ac102360468b0700fd43162d08601213a171c58980cf018e436267bc5b919ed092612982489e2b1b2c78a401388a6114400950b5907a42ea858c48724b90e5e3448396a12b4714929508d8e0e1c140f184db00d940ce06e8fdf8cd2177a7dccb290c062e9a3e6ccf50d6646bc448855d0f993eb614181e698f7211463d4f8da4c22cac3008ba88de71bcc53f4f8b97ba2f045d391b111bb427432188dc9edf111c1e44f57888e00527aacb2f06d62dda7a6c5bb0b7201fa76bd50916e1391e0c18e469d93386405987cc8103))) (q (q (ReplayFast.packedGroup 6 0x8944a580e516ae2cfc5c98bbd21e62c941b688792142034400782d7097e25944b6890919d23c142e4863f1a3103961388fc901521d3450a8225015209c43a685bd129621e426886c101ca2cc458a860101a2172c4db89092142347a072c225015209c43a685bd18d61c3c4a58879109a21846a18b1701521c74138887906f235d40e281bf14c62a9c57086c12142182c5a68869084e03948b88b5911ee36e46f789eb148624d4a2f8713114a0b9433c93de9bdf0de4300804509a233a46a683ab0b96062c3e7926491ef0de4300804510f2275c4ef8cc518fa33a46a688a528be062c33b867911ed35d6300804514c62a9c36084d110123e3c2388e2f13ae277c0f8863f0c820eac84b85690f9e2d3416089b09a8700441a590a116351c3e2de82711f9202a43a682251a861c3c4a54d43977a285659e8b5500222c8a387d0a110f202a4138874d044a489225fc2d706de12fa138c2710b4235d40548fc9142a3d8c02d874d044a37bcaae86970c02381a138cd7501523f2450a82252afa3d8c02d874d0e3a1c3c5c682711856284e1c784091a86224a387cb672aea2fac41b8833259a25dc91a8c390e1e284c2b94271942a02a43a68fc91aea51545b38a73044a55f4aba871d2aba0d9c0228217128e356c1388e41190e1c3a6bacfc9142a3d8c6ba870f2b03182c68d4d759f922854aae80a9044a55f43a69575106e20cc38e8373038e35d463c8ccf11d135d6054874d1f922854aba8f632aba0dccac082252afa016c5f5884b106e20cc417871d14e62bc455b8ba1171a169c850860b16f621a425f84271aea03944b58965174a51946178c39194228ec3c78fd31df64dd2ac0cfc9142a42647b142719f9228545d08ab715e202a43a69575044a55f40e38373106e20cc38e88091106356c19989890dde0c2418684cf1c8209c40668e6f16f620dc4198f2111ea3c940d3c1f1034d55f65de85a1174555d659e85a11671557658f85a11645285650a90392ab940c6802858e942b55740548a150c12346c7acd27f208203cc07a86671fd63d648cd9030942b557450a95618c1a346a50ac60d2aba2134054874d044a21a41ab88370b3e2ec459d8a1516a5557605482250e3a1d349028c1f2aba488ca16555d971e2ec45b48b3b16fa313491a922316a555664978bacaaab302441355299e0a30fc4cc54b9a1760052a08c27704fa1302635c0a90e9a31ac425860b25730e54434523592ee30e418389731ab61b040fa91a3038e4ae427e8f8ea3972e8444091ca98d73f246355171844a45c4a7480e4a44b2ec45be8b53171e0d2c59d51cb97462dec59c8b5106962e327e4cfc904b131ae054874d072a08949128869107a472c098cc6b0cce04c4ac9522581521d34112860d23973d8c3184e3596962ccc5b38011163137be6f78b6a9c0f2a445e38bbd167a2c8c5bf8ba129722daa6f7cbbd167a2d545918e0117411c3e5aa85a116a118c66ea8b52801f2d345bd8b81001e2cd2279c087010a201a167d0bb28da38cc32f40a989e6219430584f310ce48d444a83d3244a02a416787ab044a18c4610840d212e1e0c5d9870f17620d5c7b194ab16761b0c39e88611c0e37bc6ba8b7a9c0f2d5402e8b509a3f2cd416b8b3090c32c745a7801117191c3e12c8631995e13ce05482cf246a225471a92250f56089441e8631109a21244258d1e81530b3c3d59235212e1c3c424932b244a439c8b482250f86225471a88611e0a212c07d8f63107225bc610840d02a20f4c09c8b9f1ec645a40548b5309e6217c58e4861907a177c2f18861008e270c00e955c8183030403f470f8e1e2194305860d1c0709647b1470f859e308491a8895081a425c8738e030f564cac432886706ae48940a883d302720894305860d015255544b240a9a6563ae45c791690f06504465493312a5224b4482897f185e0eb45dd8b9f1576381c0dd819b04c202a45a5885f163102a6496897f075e20e447389910f063dbc19c81ef0152472c158881f09021ae40488675211245e43879058aaab45a47a88908aa533dd465486c3172a2c9c6c08ba49c0f13443784e03a46a0b3c610889502a2380c7cb8c029c0748547038e02a8db4a0c9b9d21511654cc65b1933116f548d616787c30f56089462b4d1f97762d4c5cf8b3b17622da468f8bb29eeb3dd45ab51f79162060c457518788a6127287ac1b516f5343e5c582d716c130fe91a8b8311022efa5f5d1f71759280e21a9372859f224433582cf109621344248a031122224c0ac822500da3b2c23a920d04ee0a0413e91691056209474f86670cae1aac7b1886d06ae43d47758beb23962ec4360883911ce50325f5d1150416201c00e8c3e859f22444498159059d280e448889302b220ec167c8650cd601b413e86ab105508963a387bb17d6280c41d88671122224c0ac827d091e01b42af855b1a1e08941674a038f761d1c5014beb8f761d1c4158beb10762194355889097d71eec3a3882b1ade2faa88ac2ab053a20927f6c849222914de17483ff1fda0f3c05881490a6d26ae6c98b5092b315c411e8959135601dc33c853e9f5b47740348153230d31d62b18283191a1f2c3e849d1a9aa27445a488b9117e2d1c0808b4293a3274459b8edd29aa0d5c22786a7168623145a3840928da1262353c2e7089e21441a686a7242a22d43fb9147040a) (ReplayFast.packedGroup 6 0x21f4507800f1a4e1b3c70c8403105b34945d744039092117422d8195002a49f492683598c162eba09bc783187e1a5c5ac800f0bce02dc5b78d27172a0d645808ac508063c0c418882d182e22c42c687d5252a005409b82a700fe379c9048895179238641e9920d0e3e04cc625856107a221149d484e70e2638e44f28d5b066631dc185812b018640b26f3c05f088204cc1e64d2797ea39bc22485632285100e6938403177d349e61f887d141e379c6938bb298d7116c90a4403987e21f45078de71a4e2eba05bc2ef08b2510c458858d252a200c8f182a720ba0f4420180b70265179ea2b8bd910fa2f1a1b6c2a904110d2e40491c083fb1d2c1b641ed8bce16ac2d985b70b6a46c4422859f1096182c0fe8ccd00461c744348357072631ac0078747237a252c7e4909709e23bc433a8689002a0d2c8b48e13037607b40358535288a3c14a94883912e627944b790df19022b2c7858b309c2745a400a85b3236221142cf88411d9a384ca948f0513ca28f4496883921be25fc4b78acb086a3dbc45281ef22e606e411a928a9de3003c666860b0b5616cc2db85f31de205cc35b86bb0b362084ab78cf0a12f16ac2d985b7010e1a142cc80f70be61aec359858b092a064c3398563104d31ae0fe860b109621a41c98ccd18d630743a84c6b8c1607f47e3884b10d20e4c66680230bce31aa7e4cb2d1f922eaa7e3c08703221a248ee4c6b8ea216cc1ab871d0b5616dc2da8845108203dc63585f309e215f49c786bb0d6612440c985ed1aaa19cc1e585631f8e1c2a635c5b30e3a16ac2db91b1108a167c4208685002a0d2c6358e131d9a3f1e0dd8d7522d23f1ca448e179cca2cbc5b08e1717153f1e5968b5f17562d1caa68b7498d745a48de8c6b262639945ee8b4716ea42a45eb4e65917638a65e08b2916b62e1470bc6010de91f1e95d84912ade49da1a5c24d088a0f448f583c883fb212c6718e290d0a1a2400a860b23622114420884b06961d2c3a681fd1f8e21a411381b91cca47ec1208cf520150d2e71486850d1202ec30585e70b5616cc2db85b52362167c4258a070f8e003c3a391bd1296295470b945d06951f1e30587510f8e3f1a714c60b1096156c95c8ccd0ab6182c2db85b50e9a374c2f98e2901ed3f1e2f391c0988b3eb4573d24d0b022b9a612cfad02ea47720c5c18b0c8a309448d4a07940e2c746228b16940f281c1b9836f166d281e5a783791661156e30585b5109621a41c58dd30be603d42ad8fad001e167c2f385ab0c16212c434838b10ca16d46e985f301ea156c7d6874712960d5c2d991b1108246f47e3806703da51241a5ce07140e0d2c45e8fc996be2d1c0088bce8697167c1a58b1a9f8f065435b86bb0b3619ca7d6d1dd1f5a06522adc60b0bce156c35986b70b32497444a91c08ab7182c42588650bce16ac2d98fc7032a1aec2cc855b0ea21f1c3394fc78cda054c35d85992381381e5c68b1d0c02381a6e9c4f10afa021ca9645e78b6a46c468f85e70c161a1c1f38ddf1ba64b742c58fc69ba71a1c8ec916326aa374a7e3c84b263617ca7acc6c120b53c0e5e0887d17a53a96591905b164929564328a5510d1394634c87f71bbd390643e8bc48bcf39442f38c169c0f2e3458e8b4f24f62e422f3ce071a3e46c442288411096179c34d8015116221944348ecd044e0e52709d1b123f646a2703c5b70b6a305c34d86990176385a6f7c7fb0ffa00526bacb2317422d545b5944b167926ae5ad89ab16ad35867098c2c9a3f16dc8d8884b101a3494305868724263bc497447c79a3e1f1c64287c5001e33d444a81511a8749e435b4d1f908216ac2da8891112619ac67a82811f8d31ae5d38b39174a42a45b34a43897e284e6b0800d801a494a25fc84b0e96338a1b6c6d7251109c69629527169d08960bf85f281531464903405b801e18347528868801f016c25f805b06da5604850805b06da003c1388fc901521d341128a070c123d62503d1cb16f50db68508b7d001e2e7c7e4836d175d0ea616b893486db0894054874d04e222041b6922486972c9458a8efd06962c5a1b6d56100b70db4911836d0d2e003c1388fc901521d341128ba317422ce45b38b1f16f65154360836711023dbc5cf805b2ab10db600782711f9202a43a6871d044a0db41d4920517422ce45b38b1f16a230aca2a86c106e6011416a8217128e2e7c199899900b621e472643a9a2d20db400782711f9202a43a6871d0d82281c5d08b39163e2d445bd8c2b28aa0dcc02288810751281e1b682711f9202a43a68225285a281c5998b6b16c6284c5a54a0781520894a16874d16760894a168b5301520894a16836d0d8245a41388fc90e3a071c1ad8a0716462c6c509c881069647f2503c1f5008a085c5be84ad11aa20e21b6c00f044a2e8ca168bb0801f09c47e480a90e9a1c7411285bd001e0db45038a132142261c8b48f05187e54a449a897313ca33a486f894b1486212c305886906ae31ac781929c98d716f471a8435185a2cc4621cb1509a25052521c5bd0c61284e054800f0e9a08945094a158d5a4632503c00f097f0e2405484bf11ef224c430c8910e1f19ac23a44bf8f82207423a8cbf09410db6007884929fe52e4503800f801e0404635400f801e2124719836d1166310c32f436d801e38cc90a40e588423dba007c1010b7a09c47e480a90e9a)) (q (ReplayFast.packedGroup 6 0x2e120b7c16902de4dba8c6d1c50bb545ce16e88d711a6240495894d8a2e325a46c042d185a215f4342873ea2b7139c33a873e857b19948e286a3057943660998846a16b521c2e443db90fe0f6a348c7230d2133063608cc0816f06b405b418b819e062a057d1b1015d11f643f915a800b001423e40ff86ce03fa84bc025247900863018020a10b1cf491a4a0390ee280a83fc13321b12ff60be8bfca0cb04cc83247c98f92037a0fec01d03f93bc67789458921b1cbc4864f7f8d92542a767c71f264d39f6341919e984746c49eb49bf85d639f2340c6670d011f7e38f87de81f706b407d45b7a52646c22d8c2ef20fd0bce2d78f7e826716bc17940db85e204ca03fc0db00fd048e091807e825304a403f40f381e601fa097c12f00fd02fe05f807e816b02d403f42f38b6201fa058c0b100fd04ce179807e813f027c03f401b803604ca00cc019026503de00c80f681f3006407c40bb8d0e0b9c42980bb0b6e0d3c07a9147116916de230847881770224a8c82e7184602ea20cd48d172102ee043951905ce02ec429834f124a17ec22c857d005a4e548cd82e703c20c840d6936d083255bc35c40bb90a621142d585b70b6a02ec1a8940918f646c4422885301760d441a792dd03da16dc2da9409236216ac42090b51d9e26fa7fecb7911962e1205dc0f5017617a442988b32362214c22792dd15ce22ba7c5cba711962e3278ec1d52501350e3348fe9029e350a732ce650f6200cc5f087a925ae43b48428d249ccb1ec45dc4e17a5ae381e8a9942a80671ea43d89097006617748b88d49233a4e0450b834504e2381c5dc88c91c524c926b0cbc1178a22ec5e34d49897e17723dac2f51b6d1ece0a88147049117763d487b10f663b042ee809b1ffa470204dc7c70136177401990970f6a3b043d987b10f521e0c8e0802303260e242fe860b24c20f4c9088bb911762d6c5948ba701a23e2a3e3c09b0f62425c2ee80331d821ed43d987a90f8e2eb45a48bc716c22f94984838903262cbc93083732422385a3e3c7b10f5218349a1409b81363c742ee87b1212e46f40198ec10f661ea43c18d491ffa1f1c5f28b5f16ea2d1c88282d506b607d4616897711ca30e451f8719114a139c33a8bb903da51623e3c7c711762d6c5a18b2916e22e9c5e093db01a2180416a8d6121391f1e56a8a9316222d845e38b4916ee2fac5d6864305aa0d6c616897319a628bc4cc888d0d9a0fb48628b2e81371ea43d885dd013633349c0409ba2e2107c78e85dd0066425c3da8ec10f661ec43d487c72422064c930849d10c6026c14d8089088249da3e3c41f2ab21f1c0c9926106ae39945f28e17178d399673293c88f8f55bc0a89173093e218c3e386bd0afe1ada8b9c09b0112021416886bd0d72182c34e51719e3a3b043d987a91ffb19a430681931ff93c763d885dd1e393a067408be4a29f2e442d08b8ca1bf0944157401f90922b3ca29801ea18f21248a790c721da1a6c00f50c79092453c45788b30ff6114c00f4aef81ea2c3a2eec8492286177418bd15308c20c5a2eec033142e21243d887a9206e182c9d740338f621ea42ee8033142e2bbc9d750658cd24362380cad7163a2cdc1b38b648067177401983459092450c22e845b062d00ce2ee8ec10f661ea40198701068a218c9cb8ee302a2053c1934e7d83b606e2019ce7d071e431c36985dd1092211c83290970f6a3b043d987b10f521e0c92b8d2313aa18341688e252256450c8da90df0f0218fc3fe88ad0d72063c01951439092305c45887fd2429437e1c78357171e2ee455e8b7d07b2223451988e5281939f673e85dc95872b0c72f807ea18f0e141a291369e3b1ea48e045dd8f621ea48e087b324860e3c2ee87b51d821ea464e874b0e0249b419445dd907e3b043d987b10f52437c863883f0bba4b248e0924309423c7424d50df8f621ea41c791c0957f214c55f911700fd425e3d881ad0f52038c96b4125824a01fa06bd0cb01ae0c8a735d5211cd62e222ddc1d527e9038e3da936701c600642dd90d904b1038e76080e304b20374a6f40e381c616b412c40e384b2537c760814f0f6a4d9c96d87b30f52038c306927685ef313c7b98c6685eb0bd417b45eda12e17b45ad509785ae0b545c28b71198f110c1fc8bf502a6224a2f6c5ed198e2dc416990c10812425a663c2d305ba0b545c28b5b07f2331c84bc9491126496419045ed97b60b4c96b81ad212e437c5b882dd05aa54445ad8bfb07e6126c1e481910bda47e405893d2a1bf4b5c84b82d310a20d3445882ab28550a76428834d053a50aa84bc44f08922dc416e8b8482a7158c24d849902a609fc036502d8e76463a7b0c9490ac6224a78ec29f249d3c0e16a94cc9dc71adc35e868b05a1270e7e88aad13861de2766c2d50d820d6c3928f1c813b07d41ad87250139304e08b8c129cdf306c2008a811a42224260dc8950ce2306a724c2d5038e3d82720c44909351f263a882591bce1f240d691c10c1a3a6c1c980bd10d909c61388b1916960dbc5b24de79bce0962709cbd916c22f7c5e887371691379e32e8c6e9a4f0554140831f082504de09b81ad257e4cac32ec65d04b222549068e491dc504de09b84039d7a39045eb4137987e283c20185e71092003c61f8d270d9e386409b845d08b6065400a927d249a182c5d948319092016a201cc3f0bce) (q (ReplayFast.packedGroup 6 0x1aa49ac41af8baa538c8cf837926b646b476c85d5233e538c1b988d106fe32dc1ab92e10f0606bc8d791a891a355945ab41af8896113400a8023109a0b9c0d745d5a35a3b641ab92e10f062d1c596837306f20dfc5af8b9b196e0b9c4268d1b1d86499c22681afa35e06bc46890c325f2449c24285970baa175c9808564835f213417381e71b1e06bc64480f90bd2211a8d7c84d05ce01ac97c81d7005a40e4a6b4ec3965a2d1c1bc8b9b25c20dcc5af83571d8646b476c8b47165a0dfc65b837316be0de45cd8357235146b68d68b4706ce2cb28d6d4e306ce467a8d4c84d2072383c6c79126a33f2c9c3c68b24a32b490c24d84990326463e165806ca30f485445a515fa2be05e400c515fa84605e400d4cbb907a32ea8a4c191230d43d62af84dea15f1fac65c509f918e2de26bdc5a11af540fe383908d03c6076c832503782fe03e2521cea300fd11fe3068c550b5642cc819905f05a3156416841e5835207921b0c5cb227e042a1a0cc2d106a15ca04dc47f01362de41b0918f1716431c1a090af0e8e467a1b0cb6301362de423f8b1b008e0d8c5be884b0c16421c5c2872906c253c459a804503ea290c6ee4361a06e11fa04dc47f01362e143a38ccd16f9026e5be872906c22dec12c8b7f0b4211fc42581511d76182c48a8b4d03da008c59a8b1b06e603445b19169008a18040fa88ff21ae42a40dd80e717064b9c2fb85f5013640fc385436186c240e423f8361109a1834843909f171620c485750c7909a0c5c8a1509f88fe0d84426860d210e2e144618b78a10f1d1c4324d1f81e641021b0d09f170a421c59a8d1f16f22d8c1b0872b03ea11fc58d80451bba2df4521c94518fa4a7c5c18a43215d347e68f909f170a431c5c588c316f218345be927f1f8e410471f8feb2a6d431e23f8849210e2cd45b18b4d06b6427c5c281f516fa182493f90372082431c0738b83232a444284fc47f0e8e3c7c5be5087a10e0e4c23f874b2351421e23f874b134f1834436469b8daa01fa23fc47f134e1a6c3a6919e8d37421c5bc847f0d362df4a1b909ea10f11fc4d3869b0726450262ec8490d0e250c8a4923a9837306c91791ae88ff1a6c30689a708fe2d8c0118c5d215e1edc2094c5d9a361a6c4d3802316fa16ac343927f19f234bc61bc59919492806262927e88ff269c42488650ea2269c34d8b3503ea0cac424886906ae2e043928b1b008a11fc62a916925e22df4571910688ff01140fa832b16f22df42d58687128634bca4a80e709ce32948ef85e1128a2464061821908fe041a4d3cb7d1402003c5c5869b0c12269c61b4a9983762a624d3c023134d30de34d860910962e04500800f17161b045b189a71cb23154548927f166a2c6c5a692f1098a07d407f86ee94032e2c61b8b890d36280402d89578cce183441e94e68e3f31541c792288d371c7c5b1884d0d360e246888b7c8d371a6c4ab471f84b21a6c5c58eeb16fe0cac58d8b8b16f62e048c78b7918ba2e1461b871f1712261c5c187850c02421c8b4805ca10f2e045c2871f16f61684360838f1ffb102488d4c5d865616845c086c1001e2e243218d1f169a45a462e89090bfa259452792f1160d347e75d8b7c98bb2d348b480d11212296e4db85c88d3709645bf8b7b17021a6c5c28a5b18ba2e2458d8d1f0c7e224420987b7210e20045a64d1f96f613442d081b50b8e1e0c3c289c111262e0c4b783d3109246b48e7933098bb2dec2d08b8122be190c87a469b96f62e0434d8a5b8c022c6a34dc25916fe2dec0078b890c86481c26888490b4206d42e387830f1a26dc5c1899513a61fc433a88b10c3e2df42888a5b0d35255e5008b8a915307048da90568827472c1a08c1d1ffa2e14a1592150826347c5c38b7d1a4a377c5c0871f010e2e0c62e88a916fa2d8c8ea85fd0c0e2c6c5bd89571b2547562f891d50be5347e4248d5f16fa182c68f935e9ffb003c8f58b86882748540098c17116a2e1c8f5880286830d045c38b7908263ff21a0c34123f2300a1a0d20916c60d045be5209801e212419589d51006472e1f38b7c82a3481c0a88c3fa39630fa903cb891cd606b455e415182a2481c5c587b723662d349048b87112219ac333925b16f62e044008b1aa413481c5c58987240a3ff2903c9871403463c5bc4151930e2de40a887b7231e2e2a3dbc851235905465bc87b919ea1eac5c287b7150a230c4658b8b170e21248a185c114022754456815126e128060d68abd171248145c291b3169a2de450087b11702481c8d688cb170e2c6c02d880116f5481e5c28b791092232c5c34a018b8206b444883f10cda09dc50091d1107649f2902c1ad0f561fc468c866d19ea19aca0885c0a3730554542469b8d321a6c8dc51fd889e0e1c24c51fb9132226c0ef8cf49883310475545d18ba2076c09951eb963606b45bf8c1f16f6168460e8b81059e2d8c0808b4d06be45a430180d1130e3c1461f86e6882711bca9791eb16f63be4aca841302aa3fac5be51eb88de54bc1679169169a2c6c1be91eb109e2df28f5cb1b01a2180c8f591f98d0e2df28f5c1ad16fe168445787f1187e2e0c36486e7126a2e0467487bb0b9218fc44842cf90a20b3a3cdc79b07ca07248308c04a39706b499551b5905e20cc41b8f32a35b0c5c8a99372a3532de48c78b8b233f495c5be518f88de269c8d688c3001e) (ReplayFast.packedGroup 6 0x1727c4ca0708ba116c00a8849242a22bc3fb860b176a182c503844926453dee177958b23c53b869ed8b1706ce2d2a76cc64321893ade296888c8f1b13443c6929919b63aaa544cb2301a22e82503d143026e2274305860d299217f442481ad175e2e7c5908bb30d92281c32183e915122ed43a3886706ae300404d86f516a63724892913716762e3c5b48e0f83ea0392600d16f18012a2644e860b0c1a53248a18b9f140e06b45d7864307d22ecc59085fd10921f5c3948e0f16a62a249b94e0f97661e1c3eb8809035a2ebc32186c9026e2124068909d136e26ec63e8c5f14663b8444688c9046a0f4c1ef8b8f16fa245482e945a940f450c3058bb30d922c843068b9f035a2ebc55d8a7715ea04dc44e94c90bfa21245dc800f182e2ed490192150d3e1ca41448a89112a22445a983d30f0603449048b69016e52ac7798d57183a32148ce8b8f140e04e459d8d81008a25ac4b6830713ea35344bd8eb5021e070c0c480a89803485460b4a89a286182c5d9860d173e06b45d78137113a53245448bb5001e45bcaa18bb91676190c364873107d21d1c89b8d3b1ef6516a1f4c5fd07d2452a544d1430c162ecc3068b9f026e2274a6486c915122ee434b936d1802355c1558d931c1e275c69d89089513182c54492ed26452a2630588490c1a2e7c44e94c922862ecc3c385fd035a2ebc32181b51aae372459d8137010a02244648b8f15a6383c54482ab11692b4e69d90a916d121c609b84e516da2dbc56988711db22dda438c60d149e2ccc91588711d6e450276ccb190c1a293c59980450e4a11bc40487e116d2212c5008869169649fc1ab81c7265e13144eb89e108e2317c46a896f03e609a410d8aa504be41a415d8ec392a6257275bc09b22d22d2c1ab9220993f356c9974ad396ca22f45bb8b6908cb1834691801f12861a1ca4a923b09e245d4232817315f6205435d48d1835e231c9ad462590a61a248a244e5835e4d6c44183e9118e32da1f5c55f21f10a6638b82990e250fa60d78ad31106409c42590bf297a13941f583e90b4218921f4c8831db223440d7935b07d2467c42581371e0a2b4c90486259d86182452a43eba04e182c44184e51db206bc9ad90bf297a409c425813715a63344a718625106e406c1f592291d6e007c04d8c4d084204547c44625a04e13943128c9f0b5618fc03c90b328ea4104a319458a03718948cf94e3008a2a4444184e51db206bc9ad8363217e52f4813884b1e0a2b4c41b85a70b52406c75b801f0136531c27391aea037220c76c94e303ea06bc9ad91eb25de0ed43c68977158a2c041839019827e085a64fc88309ca3b64a7181f5035e4d6c8cf8363204e3c145698c9f2032007c8da5019826e026c80d8f6e993f1894a71888309ca3b6485f94bd204e212c0d7935b1e0a327c569878d15822bf49778eb7003e026c7f78c4d07b20b74a6388e522b635da00fd16f1ca2007a312d19f29c6011444184e51db206bc9ad8363217e52f409b8f05193e47ac76185a10c8618040c5923517922b0457e87951e22367482784c70c4a40644f24625910642fca5e8ec30c86139476c8137193e16848cf91eb29c601140d7935b06c618040c5923515fa3c145608bc90f2a472c4e38a91234615cc95584eb0eb2430c30f81690c49413e300904f202148d6300878d0f421344a668ac516023674827c5c705be0b844de8c0f133e1f3a272c1af26b648d4813904f15a6220c92784e5247a1a1c8da524f80d2166c2af905ea47b48ec2588dd2a46b182c813504f9a36234444190bf297a409c0d7935b233e49fc1b78ec301a21804827809b117a3adc3439442a45f18241c2927ea17f06bc9ad8883217d48a60d788bd26b548968b7920da42a510a85fc1ad23692806425860918a921c6424916f242a423a0d7d19f110621c465b88b91d6e2b4c50082b1217e42ac0d794e30c0a011442d8a23060e08640fa951d1db128064418871196e1e0c56988b91d6e42fc50087f90ea6209285fc88310e232dc45c8eb715a642fca658687204d42fe3c18ad3110621c465b88b91d6e0b34500cd29002a114c50046a787021a9a500cd25204d21c64438f0515a6220c90690390c1a21c476c8a4f29c606bc5008eb7217e484e39282d5038e0c244b589651872301c2b988a118592806569860d149e538c44190391db221c40fa81af233e48ac4688045038e409c5008470a41b467c90690bfa17e2342906c8711d86220c12c94bd0b422b4c17d8f650022538a904c2d50206448a903ce53242a22ba8fcc1911032166c73651eb8f3e1e4c5e44fa9904a3a7c4034ef19e0a24b2438cbc910e2220c782919f1de23b0c12c94bd2afa42fc46880d11f52277448489b721e642727d4cfa91de33bc485fcebb204d3bc64418ef11d6e2b4c3068a4f29c606bc81c8ed91792277481381f50c1a3c7c93f871d208225e407390be9de32b4c306903924562ec43438ef124fe51d480291df8cca01e27d4cec311060964a5e86432afa467c5698389109a43cc5d88d571d76293c46881af29c6034437a80450b92026c4e0832d12463ea28eac0452169472e4dd892d05be43128dac8bd1d6d46be343873ea35b0b2c8e251ab858a20928d4c2df2785430e8618bc90f4255b2861c7950f1a55aa813d02717653b0e5d2878d1745363e225844d0029322617391aa8bab))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xfa443481ad101a119490a841708b63fb415381af032612441e48c6b079906be1a28465242a105c7f682a10faa116c1f481af00461a1c42490871a461d2c5da8c1d142e2ee4345880d026e1c7424e83d32a060e541f4834508ca485420b8fed054252c4953845b093a0fdc1fa81af183a1a1c5dc81ad0c7e12b45cf85598c862eba256c3e910920d1462a81af20fe44a42f24465942e21241f481af10d2421c4578c17229a122c926441787d206bc1a28023109231544068a17183a21a4691874b0e3a421c34392150d162ee45da845111621f5404d813706ae21240d6950316a60f7c1ca8baf15ea29dc55d8b3b28b619243238ad313ca169c2d48f82872b1e1c4468a3313ce516a1a2c1af07d221248438395068a450c86380330da64d54985921518490e560d783e91092421c1ca8687082e119450392951889119634381af07d221244349087070a156c31294591f5a15f4a96441787d211948ec4395971e06bc1f48d230e962cec0d783e91092421c5da88c9164206bc1f48849210e12b45dc8a0f26da20c404d94ab16a62e7c1ea8fc501a218044b68ce91a9a1724695863f030e494477141b980da471435985590bb506be0dc884907d221a41c883571a461c7468d8c550c3206bc20b81ad0ea2003c3fc87f70fe2205490a8015026e3c1435986bb0c7e05d4600809b177213943fe839510e11ff65c783d9111a28cc4ed86eb09a22e7a113c3df1bd106e60d783e91a4606e460b82ad044e1fdc40a8f9d0029089e42483e910d2348c0d78751072630940438ae6837321241f488691a4618640d7868d242a1ff43fc82ab054e1d441c988ad18922d4c42483e910d2348c3a8838b1e0a04dc38e8619082e06e45cf8c5d0136134447b8ca8837321241f488691a461d44113838b1e0a04dc38e8619082e20c49708ca9098a176c4208845037132a66549058989306b42cf8f630bbe176c8cd92a71dc522b60d792150ff21864346884907d221a4691875107160e4c4568c49275d32a616a8b68989306bc3fe8137054e1fe430c8417035a220c418866d19ea12b462e809b080231241e48c6b80360bd262ecb9f1e0a0e7c8b48bb5120a30bc6c98bb291ef1e0c36792e091171e0c47b47cd855a4eca30cc3e9035e495c2c1884910d21a1c3a8839103da34c22c1c6870ff21fdc40a80150d7605d469241af9092222c1f481af1a362da40d7884907d221a41c883571a4631544018417035a0e52256c1ad18ba3d8a1cac09b0e3a1d445c7800f17722cec1ec8abd08421b0416e81f5185a383c4b989771ab625f41838baf15ea2aec5908dbf075e169c2d48045022a40620dcc1b9026506be42483e910d2348c3e688030136105c1ca83930ea2003c2c1914315f62d4c5b48b3b177206bc87b4395882e1b0442483e910d20d5c69187cd1006026c0d6839516aa2d2c5a78619095a1d3459894c71c1e139c2cf936116a512b63e6884910060fa4503868716a50e5620b884907d2348c3e68803035a0e543a68a070d0e12b47b18831275d12b604d8bb516d22e3c1ea86c1095a2c8490488c9173e31764188bb8940f22d49aa8c24872b21241f488690f9a0e52401c8b118d622ba3e6c8490b3b49f48fb91670029105e20b859c8f73064400a4417882e160c1f488491a4621a41c987508b0711442298015242a0fa42cc938f2349105e20b859d08be485460184170b3a117c2308015242a0fa4573446590921164a2188b11a4a1a3490a868b054e3dea20bc41708ca0fa44248a5488cb0fa423291d9176111960d68bbd0c32160c9f78bcf08ca105c4ee8b9316ae29fc5608afd1092026c7f789d507aa1ee45e4900b0c7e35dc33a943b11651ee68a1884913aa0fa461286871761186609b8881068a05422c1c465082e27742c183451de1160e4b493ef179e105c5ab8b9301360f5420b8831195111960d6957d18ba2ec220bc3e9109231545c98417179e18643dc841f082e2f3c42483e910d20e4459f83571a362db462a81ad03ea2ec400f84650d0e026cabe89d305ba160c5e447b9909222cc1f49215082e2f3c4248c5517264a0c30cc8c9179516766928bb0882f105c1f38bb0882f1a5c1f4884918aa346c4ea91cf001e485445787cd0f72200a1f4cf890136281c20f889d0c161834a6485fd035a2ebc5cf8b21095a0fa45b4859d16a60d7437a80d1177233ac6ab8417183a1a7c5c788910c3239945d94ceb8d8213441d4cceb075116763058f8907d234ec04d84ad164218345cf81ad175e281c20f889d299221242ce8bb9001e4db48e78bb51aae352c3c18f588b3b34ec5b4809b095a2aec53b8af50bfa190ca668d571b922cec022873106ce07d46bf8f6f12e625dc3668cd3060e3b6410b826704310fa63058b210c1a2e7c0d68baf1f12026c503841f113a53242fe844f218e2e3c5d98619226e3b245dc864307d21d1c2ce4ec98bfa182c306889d2992281c20f8f89013606b45d78b9f1642113c5c790c71766186489b800f26da3b2230cc4ad157629dc57a8b53295603441ea8d8112ca25b4650899519d24dd41d685c90b96184c30c823704763f8220bcf89140e1834424800f115e30744ea914d082e00327c4ca070c16212422d845d242a005445787f7176a0d147c48a0708b206b4305860d175e2e7c5d98b6917721ca434b86cf141e2d4c3c18d5705aa) (ReplayFast.packedGroup 6 0x67e3708af1066628bc43a83df05ae067c446863f10b20c2c06189fb9fd22bd20cfc87505ae266436f8a97009a294c025897d06660f7c46288591902067c78a86290f4627e44a88a19181d21661bb8ad88dc328bc43a83df05ae383c4468e13161222e446294eb0b42266437085a113322a5c0268a530096334c2ff8f150c521b347be87a311ae27ea370c3330dc221647fa4e2b8c5255b2709cce115f2168443a82d7035e2c4445d8b0513321b0457e8747199a2bd2707c5bd0c862be470782591611383e3218de9917253aa371c6e3202d152e2a6854b111935ce0228f3b0ad215242a3888c91f708ec47d4d3185ce43aa691d0550bc1347e72f807e98bb130c0604a4b863a2d241ba8be294270b9c97b46c78d8e129e17189088237238447a892b11ae129c08d4a018ca604b43418d72931b007436d84be92f72d1c5ee8b5f17ae4b945ba494b977e190c5d247418e820224536480b931a36d23e3cee70efd1ed606c85de8e870bd442344558b56212c22a909b09ad11ee26c87b488b71824500927e86973b344f2431d96920d2c5ef800f17ca1d0c30687310f8e346c5bb81f5165e01145dd8367109628042d58395210e21a45ce903317a21b04405846509ce12b422d8dbd298e0c7431f89e513da026c22a8a2f11aa139410c847b1119202e2cd8c5c8f8f2eec5a48b6106962f7c3a192910e8e2f440e3800f17ca183442585ab10d20d5c597927f008a13142388f8f03ea27845bb896f20722a94927809b21f2354a3a1cbbb0e8609645f5834b17be35fc425908712951d0e5d6834b17be003c5f28259178e190c5f591bd1afe2d245888a9315aa346c5bb8bbb10963aec8438a4b165e2e745e88255008a180436081b50316413c3cf8fc086972eec4bd8bd10f8e1834404831914262f945a48743109616ac1ca8869165e0d5c0228d1f16ee0d2c0fa8ebb1f8e2d8493f82d509b241043da80e71c7e026c19d8fe907be25cc4bb863f145e0c1c40582189a3f183442588690b5648bc26c8fb31a3d1f1e404831912f62f445098bbb0c164d0c4bd8bd11776182c12c8bc7109621a41ab880906321f1c5d68b2f0c022d240228a1317ca1b4c3a18b7703ea0d2c75d8b6103da0b5406886f511fe435c04d81bb01ce1ed4772870a92f7202418c8b491a462f9428f89872366026c5ce8b61038e2a6c4b5830712f62cba691c6df16921d0c404879711ee2eec75d846d16922d840e386df175a39346678f529a0f11b45dd4ca9832239b262ec66520bd23260bd80188e3f0ba45618253151a092225fc77b0efe161c29a447784b246f21a4c4bf17750c6683683190e3e2f941a48bad0c1a317218cc4770e3e2f945ec8bd117be0d245d6860d16c223245ce903916ee2cbc1ae906d10d20e4c5a4922d06311c7e23b8349175a1c7c02d8a118cce255c65d8ed120151c7e1a48bad0e3e27263338cbb1df2473c2b08eca8e3f0d245d6860d1a3611dc38f869717be21a41c88e9088ef28449b68349175a284423b884d00b511de1a48bad0c1a2844a99874b1692283c5ec8bdf08ee2722508c349175a18345ec8bdf17ca28445b088c9173a40e45bb953305aa1d2c5a4929f03ea0d6c5dd89ed24fe239c73c904094230d245d6860d17ca284462ecc55142d28461a48bad1422183441e883f212a470420281e3267d11de5978b6106e62eb45dd8d0700462ddc94f89ed11ce4ff450380e720810d262de8bdf195231745f28bc717d634c469184770e3a2f645ef8c0117a21e14361834916c22cbc622c60118890d265ec81370d2e026c36185bd16222a4c56a8d9309a246844eb89df18be33a463290e10b8e08dc11d85410a3619141a44477973a04dc507874b01363a4423b8d1b1aff182c5dd447796922cbc02283790c022c445498ad516c2343c1ea80d1274e25ac4b2896d060e32846748d4d12f617242e5810f037a070c32084c708ee4a12698cc1d177604dc425860b1d7642644348b6116ee0e4c16a8e12995316f447b825917d632a4691874b177604dc75d90992625348e6668bba995316f412c8beb19522f7c5ec8bd10f0e44040da4ca98b7a190ca104c5d835a379c5f24c4980fe0c8a1f5c5ab0c1201e41f585e0988b03447794c3382220302612c6c91c1d308e3068c54982f1bdc2f04c01a78a30040d78bde98034f143eb81af17b12c2e5ee87d717ad2b6e9208bde811b21341778b0b0b5a21346a98fb3011a04bc2d8863b15b600547e78e2a8b6b182c2da884b28b217dc344917495cf0f7c8914ad395a6237c31b863b0b0a0052569c12d18651f6643b87d921c1269639786291349285e47b936a940f182493f48ad86fe18140228c8a864b0c94456832891ef220c1f448ad908653d417648319a42103c418469b8dae1a6a418c6711a4232140f18831064e210c176887189b21c2a418cd2103c619c464285d90e164aa434d47fda42a514c00a4619987630b2236c5ab0c16212c23694590bee1a2430c84651c7e477a30cc84b0c164d2478f455ba0aa44a4611446d9096182c4348f1f095a4d2c23644ad8b56182c804446da8ea182c93f860b10963c7c99b886888cb16ac305884b28b217dc3448e3f22ea137c2f0445ba16651d47f443958c16212c0d791bd0cfa0e5220bc15507990fa60d791c0872b552c1a2c65304b10a863438d2f08da47720d7c3451092)) (q (ReplayFast.packedGroup 6 0x54a21afc29105ae21ac73c835f176e3cc40d68bc30fee16845d489430f9a34921afce790fee1fe400a886b035a0b5c463835f0f9a114c7708943171d0d7e7078d2506bd383e707886a8ba71fe490a8df30fee005438385d30e150d7e4638e7910d62e3c3fb87f9002a05740cf833307be0b5ca8e8b690faa0d7c18580a7157629dc4198b210e5a4abc5118c390e261f746a793de9dc3453c7984bf7959a2a2c5fb4ed19786231c5c84ecd918e2aca764c9f112fa21d45668a8b17862dcc78b811702323bec8b987931efd3a46148833317862cf4a4e8bbc9cf321ac44e829106660f7c16b82fb1372167454b8de9107a2edc9688f31061653240618e4d242a4d6435086a50bbd393645a80131a521664165848d238a1ae2707c2d71e6137a645888af08a2485254bd219176d21ae148886b15061fc44dc8a97176d1676428859c952f1fc44dc9218950742dc5ea486b835a0a440cf897d066628bc43a83df05ae0e7c4358a9709ca2efc5628a831792383c4468c810c8e19240e488f5182e54a254bc1ad113a265c4be833310ea0f7c16b87f1152e144472688b11a4a504c8c38de9107a19d4345935906ae29b435086a50616176ca648a891332187c36086431745393620f84512516485411a90bd115d37a63f89413230e4604982486b85220ccc1ef82fb10d606ec7188de91c1d384e36987f10ef5383e5ea8a0d86ee2c9a435c86b08a6114400a92151a5216643fb82cb091a1ae435d91c5141a52843854a0da7564df4258858e90d7220c43594cb282622d43fb8a0d1c1e174c6f987068ba70644ab481ad102e20548a486b90d76174cab74e0f8e1637ce41d88b290d72274199887507be0b5c343868b242a1fe49ac82c50d421a94354849f06ae0c2c0618df30e16179435f886a9be706b44be887507be0b5c5368a97176537a636987f10ef629346bfc74921d1304e1488a8b159a067c4be928b044608e408a8c1299331614536870a8dc725f478b875f0dc5305e30b8f2503364dfa54bc77d0ef208d441d8df307591b8e77d83b0852306bc148434584de497c3714291868a170c148860d063a54cc3a68d06868b0d142e18291145e21d41ef8a97035e2f4418e8bc7175a190c446879717be278e3a69532868b170c14881ad17a20d146ad82590d8216b430685db13c654ca565c60d04b1170e2e18a97852206bc6bf486ba99226622e1c2912a66170c3a388f68b87170c148861d035e0c723e3c841182d18761c9886a8b870a44424831d0e9654ca148c89d0522170c42593848b87170c30e90390c1a1f1c19983df05ae2a5c18580c32006320464c8291113a067c4be8a2f10ea220c43289150e3a37a445d8d61038606f45948ac916e23c548248e1d086a07d40228efb11ae4a2c616864712aa25dc44683070f260864145901c8f8f2a5c30e85c30522183419987c710d20e4c45d934f17951f1e2e1860d06660f7c16b8a970616030c801861d20720a4444e897d145e21d4441883b107a177c2f093e30c7e10d4446928b0f06139411a87c6952f18742e190390522227444193e306ba55da30ec8f70523170c30688bd06660f7c16b82910c3a2e4c3a3886d06ae320418581bb018612b230ec5c3117a0a4430683330c3a2cdc552837306b63bf45b2461d8e9a3c7c5c742918b8618340cf897d066621d41ef82d705f640e45278a9719020c2c0dd80c3200637a455284ad177a3c545608acb1c3a10d4148928a895b18343a39087107620f47ef8a9485230ccc81c860d149e2a5c18580a3027a06f406181bb193228bc55888d70a76191c4aa888d0f061e4c80e8291052a0cdc4728a3f114a18744cc86bf1e1a40e45d884ad08c937a619983df05ae2a5c1858c811932067c4be8a2f10ea2ccc58a8aa3167a387421a80c51e2a4a2c130819b1df6303c3238939111a1e7c0e64a9785f63b84599835d1629170e12c85c294a72c7c52983731671294e1ef82d70616320417d8aa51e5630aa2e1c33307be0b5c2e18a5317422ef45918ae71f8a2dac8ce8b3c94a7170c45e833305ae294c5c68ba3279e1d1c7c38b67199a2c7c7b1835d0c5232045d281bb2569294e45e889d0666168445d8ef50d7e294c47b8b2915ce2dc484c938494a70f7c2d0864305ae294c5c9833305f63d9459f8fc51649294e51783df10ea22343c1833319a61d1c3828707098a06ec2e38e310bfa0d5c43645c3917a21d41ef82d711761b044cc8f63229e294c5d08bc10b8655d43058a4e8b870ccc6ad81c70e4a170c1874a539ec60ccc1ef82fb0b422e9c3058a4f18562ce47188373163d1b865d38d811651067e0cf8b090dc22bb442cc8bd11a11b863708af1033e2c241998a5310b232040dd8a9715ba071c57e87471e3e2bd254bc74d072652ca529c19f1612286658289fb917623460d78b1090b340e4572835d15b1067e19983df05ae067c06188590615067e3708af1145e21d41ef819f0f06223431f89fa833f0f7c517804d009201c4039804b00de067cab586e115e221d416b86c11332167c57a86071fd2178431f855f111a231446888b9160a2c44a0d84de833f37a40cf88c51609067e0cf88c715d9067e0cf8af50dc22bc4303859f06660f7c50c8a5301863fa42f091c5059622e45888687109e34a4652873e94a754ec56c4a198c0e1efc3e591c5032622e435b86871621) (ReplayFast.packedGroup 6 0x4124742823f068a223431f8c1689471ea425b43458f061e4c1a2423f97522b340138ab11e2a2f0c83a8bb680eb0a4445c8b2b03861bc45a2823f16e60d7403a423f870e3b8a03ac8b905222cac19983df05ae0c2c06890491d0a2b340e186f10cf6009c0cf897d145e21d45b98e1d086a4a2c0cd8261047e223403a88f50c9e24f446b8617039a1b144cc4075945e0f7c43a82d7033e0a4433d86f1038622e41998b2b1d0a412418580d1175225f45b98e1d086a4a2c0cd8261047e223431f80c305f60e7c29d86471786128c4948955023a01d40b790cf203a239451f8a02894716b45668027127a235c0e684a30dbe471a11fcb45059a2b340dd878321d2011c116914702ba08fc3cf8793179a0d167b48bd4847f009c47088f5068a24ac46b89990b4e04720e1c8b90e3a1bc433d80270522067c4be8a2f1ab621d41ef82d7159a2cac06f8bc303862d143a48bcd0392070478a86c1133236fc7928efb12aa23d411f86491b61070e148867b01be2f0c38e819f066628bc43a83df05ae0dcc74290491826152c3238045111a15242a181c309d619dc3f58579133614220e1c2910cf6037c19982d707be071c5e68a2f10ea2f0c0cf83731d0a41246098647111a1e0c0dd879317aa1b4c3858a6d0386009c56681bd1e2a235c4aa897d047e045c60789b111a601142a5871d0dc63e547898bf725160a2414587ed046a005410c877d032225144a68815198a0eac4528d730cea17f435d46f1852228bc43a83df0ace1bc445c8a97111a273c06f8bc2939f0a44566867b004e067c4be887507be0b5c3248647139e0ebc9bf82611e01273e323864905222b3433d819f10ea0b5c30b811918262d143a48bcd0392273a609cacd004e3c545584a978b321bc445c829116562b342b3808706660f7c16b8783110a037c5e18c13022a2a5c3c9879f17aa2f34604874920422d141b98fc506162ea406191c5182f3fa45db4c138cf6009c0cf899712fa21d41ef82d7075e4dfc4518439086e066c9de8620952f19ec137878305222b3401386e3033e3c046098bd5201e30240e38827059a2d12378c8b90cf606ec148833307be0b5c59586f1175203447e2830b168a0d5ca5946f185222cac2cc867b0376067c4be8333145e21d41ef82d7152e2dcc70e843506ba0444945819b04c2305c3788bcd154a2d141668ccb105620a43c187f3111a2f5431f86391d912a5e0dd8a97168a071c5e686f1182f1a145db46f18b321bc474f870d0596136c8e2946100d92a5e1668387295919ee0c7829106660f7c16b8e31061e0d5c60b90451c1e19ec595835d01a20dcc5b98ba9168a0b343a48ee31d3e3a842cc86f18f7e1f2c8e294608cf7063c14883df066638c47078a970522063c1ef83331c62383c5e686f10cf62d12378c18f05220b5c43a83df066638c418780c3182e383c4419045004a0d5c0cf897d145e356c17d839f059a2cac06880cd17523b3477185991d3e20a43c18edb0fe61b0444686f1083e2f544cc854b2516088c11b86170c9d3b8e1668d8f093e064400a8ee1808e0b0a766cd5b0e3a1b044cc86ef0b3e13145db86070bc1383e1bb88b9165d38362cc8e9f10523a847064c17831e0a4493846e3831e0a44441880925ad12de369953c831f0a44441818f26d60a440c784b7145e21d41ef86e3176d2a5e5b9835d16551b8e5ed81ad0d0e1a545ea8787111a18fc6fa86070b5634bca3c85db0afa403234ac6870d2a1b8a25bc18f152e12dc9c586e3909e43b44068014896f063c37184b6952f0f9c0c7938a8dc7063c46286e312970ddc59446e3835a063c1ef8a2f118a2f04543819f12fa0ccc43a82d719020c2c371888d0c8e19244a588f504c20ec430b8f309297063c0d68bc1150e2b2416b8f1712fa21d460b89990da2235c0628b288dc7063c1ef88c5150e2b240d68bc105ae067c43a879306be26642cf85a1176a2e9c343884f0c0e357c697435f90ea1b443ca86e2831f0a44517887507be0d7c3c1888d0c7e252c0c7886b152d1bfe7668acc831f252c0c78a2f07be21d41af8783111a18fc44182d705f60e7c7078687242a1fe422882c51dc220a476d83570dfd3b6e24c92bb22f91bfe38e88330b3e1e0c1998d5b0616030c2f184c50dfe3b6a707c94b031e167c51783df10ea0d7c3c1888d0c7e06b4148897d06660b5c1cf94cb186e22d420f8453089e088c30b8e0f178530dea658c369297063c51783df10ea0d7c3c1888d0c7e06b444e8291110653246fa8687118e1064a65894b186f1fdc3dc8f96929722740c789b92991063e51783df10ea0d7c3c1888d0c7e06b416b8999031e21ac4a5418f90ea0b5c1af8999145e0f7c3c1888d035a063c4a5c6c90d82252c3d48ba30c862ef20c7c87505ae0d7c61b8999118e0e7c1488a2f07be1e0c446818f0c7e0ccc7718e791dca532c45a8453089e383a772ce7911060bec90a84511dc20b144148ee5093a298495d806d14e2178c37f8ee78d822ec2772d18103261f2c7824ee1a42a11442ae881f0d4a1aa47704ee38d921b0454187a917253b86530806d14e2177c73cd21f0265383e00a859908c64fdca30830b0f96030c2f18fd10ac240c261bc291145e0f7c43a8783111a18fc0d68df5176e21ae34386070b5651e46978c370bb5063e31f81ad0fe21fdc3fc8811242a005435c818f0f96))) (q (q (ReplayFast.packedGroup 6 0x2b8225bc2e708124bda049c093144a35340068b09096e2bd456c86f1018603447f58af0896f003425b43698c0a2b62049c00d16120bec029806f00e2012c0398049009a1cbc106885b118217f45768c15130e428457c956d15d20b5c4868ae5012630747b8409380a60034584872f011e02444a38945129a18a463e8d4d0b3e16846c68af515e2139c4298feb0bee030c56c80e7020d014e0068b090b8a2b841b48aed1622014c5828093161a1cbc16790a115ca2ba45258d51189917160068b0906d214de3628aec86d3024c5868053160a2c4460f8af100de01c40258073009201340068b090e5e08340478101059e30745708ae51dda55ac7b881f505aa071c4a38c8b08e20ccc2e24093801a2c24397809315c20dd429b809315c2003458488c715da014c5828b110e5e288c1838a4b2a3a2b92049c00d1612231c5768053160a2c44397820d0126023c3538ae506d207d410c8307144614de42d84b795b21814584421190a20b9c89d4053801a2c2425b800d1612014c4658aec80a7012c026806f00e201cc0248b1100a606b4a7589490812261c67a866b0cce224cab6828304f24be4578887d0a6e2b942d0937715d1014e588800d16121cbc570837511962384576805316021a5457a400d84222c340078b0513c606bc588800d0e57182c57a400d84222c34007820d00462b940068ae118aa0e3c204883f10da507c3a8400d93fa096457c887900de01c402580730092013457885a104222c340078b050e56083416a8a4b2152251c5808999001a1b04ab549fd80de01c40258073009201341088b0d001e2c1439581af0c1a2c443ed89fd0046261c4ab8c2315ca55b457081f51496314c97e49fd84222c340078b0513c7233c5764211842228624d1c0d10c0234aa108c85915da02444f18ae113fa1cc4108902f15ea131422d8ad915e209640688af91a5644fc84e421180de01c402580730092013442c8aed13c62b84398899d1346001446a8ae914962b941c48f8708865374ab581ef0421292e049808f06b64c524fec06f00e2012c0398049009a17f40118ae503ea2b8416a835b0126023c3988219128a31f4603833b01ce2bd442581ed0bee21942738747084655aa4f1c85915da3aec57a49cf91c22c1446088b915da2c34495c6670f7649ca470c8c5119623464688b0c80a701cc038806f009a0124025956b1eba014c80048d1983a2bb2467c8c311a121d6204933e8de3023c048837f021d1b8e39d885a8d8b231c58688cb02022c1233dce9722bd08460e38093011e08441b98ad88c9f09dc67a46478126024421084808c2f2c442bcc8b91619152e4658aed0a13102425bc8c51619128e04780950a1a32cc42d435f97ca4d347934349a7d61a0c31b434585da020a18ec1910d5e555218cc24b079d0b1e1c68cec831f0b1c03640a381460d2418e40a3a0da2f440c782590e461b045f58bbb0c16028c5ef831910d2063c5d6831d07220e2c5b08b2f188a20043cb8be484c31c1438384db03aa077c832806c831f063c306831d20da21943a58d06831f1834051c9e3063901d67378c6e800b0ccc0c780750146292c1a2833307be0b5c0c780750146292c18580c305222f8c5a4949d0cf606f479a86e315aa009c0cf8a2f10ea001413088f51e4a26641af888d0c7e190c5d68fe917750d7e1af900e84c3152c323888d0a922d243978b2f047f1814a138dd8800b0ccc1ef82d7031e01d40518a4b0616030c1488be3169252745e886e317be19ec0dd8a2f10ea2f1c002854b047e22343258547175a400c2fe8745232e216a11fc79309462f62002c18f00ea0ccc1488be301462d243718bc707be0b5c525830b018619ec79a8ad5033e28bc43a823f111a00145d68c272005001601388f913fa36740de8f2d019626640028ab0847f19ec0138333031e0a4403a8be301462d2479a819f1b3a0f7c16b8a4b061606f456a88750c9e3cb406589990d962ac2051c18f052241140c7807505222f8c6c2818f0dc601d45ef82cd05222f8c33d81bb06660f7c16b830b0186028c5e88749165e011c068822d175a08fca868749059a471433487bf152a43a488a8e9f207508fe0c7807506660f7c16b830b165e03446138bac8147063c03a8b2f05ae21d40cf8291031e19ec03a86e317be08fc0e0833307be0c2c13080a3039214240dd8be30e720b340138605008e216c119822d14360e1c0f78c0716ee444419b80eb086215e2130c33307be0b5c185823f031e1b8c03a8bdf05222f8c33d819f12fa21d41d7937f083e08d40cd829304c22cbc82480d1175a12dc2848193165e0b3401381bb008e1814119822d070e12445bb84331776328c303857917a242543e582868af307bc56a873910b6288c61c93df084514261068ad5004e356c38e80df0e9215e45e344b786660c2c59780d1175a412406182cd041a2b540138d5b093a12dc5e385090e3a1d242bccbd1119e3c546df8c0a8a1306ec5dd82cd1c1a2cbc5f180470c0a08b47f4866900be43a43ea91470a122f4454a86d309e514266608be2896f194c5dd867d0c0e1ada11fc18f00ea0ccc11f83459b5a2cba11fc18f00ea0a446c28be280eb063c14880752089070e344801480eb063c148888325ae19ec148819f10ea0f7c16b81c3117201d45958a2f0376071c5e683331f8a2ea41b9830b0186) (ReplayFast.packedGroup 6 0x282c0484497806e00e445c911115a20404553409395762a7c0498aa306fe125c55381b70c062adc45f88b911822b245688ab30cce552498141b78e5e00e401a803b10b6288c183899f187208640db8d4108461c641588ac9158a128c5604497953e0dfc3978039006a00ec24b885b1916288c0e38307133e30e45608219036e350438c82b115922b14251c7d50f52209c2c8850c892f181454f4093953e024c5538039007622e44608ad115661cb49578a23187235042118ac51fc62b02049c8bf117223045648ad101262aca1b4c38d0e920784a59422b8daa389a0dbc03900761c9ca1740df8e462b0204ac6d300665314411859914da1de2048c8b915a1023e45f8ac880e72a8c7f98373153d01c616f954080df054455e888117890136129824b0252047c294806c8097012c3d58c87001e2f3444883a5141611d43a4849680971eac449800f1ac62ea426886c10f56321c5ae880907f22e1c60a82d700921684440804d00960b344848b4513ae27a2026c59b08e9012e006800f07f22e1c4048475182a01244408d63175216843d58c8716ba0b5c29d83d30e461344360875715162b34025882717c61f5477a8909107227944eb8983215e1c4c38a86ef09d206640e48efb14423e541d7404b881611d41fc87ab0fe24d6462581b680932f040078bc2801b0124584800d15ba012c586800f160a233c57683931a262bd2025c0491612003456e885915da27ec582872b149d0126039807100de0134024804b01be55ac390808f160a232c57688c5161a22fc588804b009a01bc03880730092037cab5809515e23be433384751122157457a860728f1023e025804d00de01c4039804901be55ac04881ef011e2b94284822b15da231c586809515e23be485083d315d2202c323422b86d22c44115809109460aa42299215002a1fdc2a588ae89470da43a78b1086d308ac574809103de023c57285092272239c513836910b508ae025804d00de01c4039804901be55ac1158b1111722c3460f809515e108ae30b90a10b89037e06f88e11609037e06f822b15e2003456e87490122023c1668d391256128c58885371a5243a488a914708a6082c0d485d28a6f128c588822b15e21efc8e2886b15e9128e1158af1001a2b743a482cd1a72273a115c00d15ba1d242de80df059a34e411588b9161a1eec23a91fa8457003456e80df162217fc60e8b0d29d616843a482cd1a72023c284807300e201bc026804900961cb442d8a1d19a6427457a80c3109e1a549c9861729a655b206fc00d15ba1d24048808f15da231c58687bb222a0fc40ec820a8123037c57884a329d61684588809515fa238458285ff012214dc0478ae50a1201cc038806f009a0124025861715d20b741158aed0d8a231c5708b0d07aa191c9028e2b131d08ae0068add059a30741158b0d15c21bd456c44a381be2bc404a8afd118222e446840df8122003456e80df11c22c142518b111182273c57682cd1a71128e39680df11c22c140478af51946181c25185830cce2c3206fc53701be2c1445f88c511962c445868aed1df2199c6f4889108ea157490b874f9a4a2bd206fc04b009a01bc0388073009255ac39c80df161a2bd430384a38a6e22e458888c715da39e428486870be2139c1b484a28b0733bc2ef40df811e199c57a8feb19de037a048c04b009a01bc03880730092003456e874f0e9255ac04a8af101222c3446388b915da2c441668af50d0e1a5430385831c9a2bec83d886b103631d49c792808123012c026806f00e201cc024800d15ba1d3c3a4956b012a2bc404880df9622230460f8aec812b17fc04a409180de01c40258073009201340068add0e9e1d24ab586c110ae037c57c871d0a6e023c572850928da040485d861700262b84574916915da22041ea908b15ea191c5788ca30c0e02423a7c857160a23843a749918b3200523fec6652055185e9038e530fee1ff22bcc69b0bc514de29b854b80de01c4025807300920134574808f15ca152c5768af5109e2c4443d88b9117e2c345828987183a305460f81012ad63c1457c8af127aa2b822a5c8c10af114de30b853715da11242a58b10914f229c87d8c368c2f14dc576819f0b8b2c3445c85799622213c57a4537918e232c29b454b917222fc29bcb0d21422c121c1c12300d9067e41f83f90d9e43ec44a408f811e2bb446088cb16220b3c582409185ae26444c78969033e0c2c58680c32b25023e57a808f161a0ad44f1408f983a1424039807100de0134024804b2ad60da4390885b15ea0ad45888a251a9a15e41c18ae10a121714047809115b2043c0688c1f15e10e0e039807100de0134024804b0a6e0e0cab540958a12023c04a84d10e7240a442d453795b20da40068add0a12023c0489395018634b21c1cad906d20b9c0068add0706142404780911b2e28946a6810f01860c8c2a58b050c2e14da50cc1e1096d27f62048cbf19f914262848ae506d62b624f1c8b9162114261ab8ad906ee0df45708aed0c2e14224a6c7c52605142658282e7001a2b742e28b11089e142414e91fc8c2f003456e951d0126185a353c7491a71024e16684b7081207746cd8cf5032630849814053889e51cc8c3400d801a2c24029837f15b1014e029800d16121a9c04985788de30bbc90046a780a6003458485c5917e2c12049c0930202)) (q (ReplayFast.packedGroup 6 0x170c61c809b012a12b213dc84b1092028c2c880fb0c1a293c21a809b012a09ec4f684ad9676559c5d9427b91aa183407d8a4f0b22107c3408747134e0d5c425883b16422cec02281f50e62085c10c81bb056212b45388a94812b1a7407d86810e8e01d404a85dd256a293413d469d8d0203ec306883d107640cc323468181f61a04508883f13920e3c34e8321223e06ec2c88ab703ea1834ac3871d107a40cc007884b10762ec45dc8b210d8201141b3821708e2251c4a284c51ab631f465d90ff0e2a31d47108bb28d3b183441e903301f601d4424884b248610143fe81b912ae064424994510d392ade07d86811422212c59d4a118e9a0e444d349c981f6003c42480a31096396a340c0fb0c1a003c42480a310962ec45a98b211cb616441ae86c11096003c5dc88490146293c59d81f5038e1c9407f9213110e262207dc84901f61a048e04957907a47144d7806c8d031a04306883d2b2627243338891112a46e450846818c1a20f44ab86812b25255e07d90a48a9737c470f40fb92ae038e4249388817b2d0c45d8b4680eb02f4071884b01f601d44249379014502f6425854b1bce212c42480a3017a396a038d34d117a4d4a01ac03500e100360068bf695670034807411b806a003408d4ab1806a413a557c035001a45ca054c00d006a02a221fc035001a10fa4acc035001a25623ccc00d0f31001e00680069557003401a8ab0954f00d400693de84cb00d40068264954700d40068ed8953f00d40069096952f00d40069088807b003401e4031806a003401843db801a00d41ed4a65801a5012525c00d1e2128860068f20858300d4160412b801a00d40954651801a19424fdc00d006a4c324adc03512b5241e0068035120d15ae00680350ad527a6006931693c7003401a92b093a300d40068efa939f00d40068f368227003401a8112931f00348fa4901806a3c9209fc035001a04fa44bc035001a225a47ec00d006a418a47cc0351ed523d601a8f2c91e700347df48e3801a00d479148e1806a00347ca48d7801a00d4780400b806a002a469c03511a5234600680351aed233e01a800d1e1d216601a88d6903700d4607480b806a00345f947db806a0034480474f801a00d447e472b806a00344714077806a003403b46ff801a23e202cc00d00b11b1600688f48d3300344794583801a36721a4c00d1e2509860068bf8817b212c07d883d04c2176c2ef92a1069202f4ac44349909603ec41e82610bb6177c9e392a10fde0a0c71d8fa484c3212c30680fa81c7212c07d860d1d36152c41d858301c6142c17984db256a098481f8a4d0691160e42580fb1d36152c41e860d10762a747e8903327a2302469e427b90761c1426d84d906921c1c3068849109620fc41e84f304f6471484a85df20a2053c2c1427b9092213441f828104f64f741e484451f510d26425883d107612fc3bd854b18120d240ec8e7c8c8f1d1c3e5908c8b8b22ec0514591909a212c5b44583a49a1a7435b454b8ca603ea239d0ff179e2eac239948f0ddd14ee86a8555131914de3fc8afa86f727441bf837b163914261a890370699125e24b85da862f21443f89153062e461a26fc6010369128e8e28fe8892f493c26f442da8062e1a14dcb93166e548c5ca42738f0216142ab403b9ca200ea0e1d15f0bed024620492610122014206fc29b04e5035e1f98e408127215c42d8e4b16861b8c5e54091894209fc930408f8d0a070a039ce3f01720c9a01dd4cb002900e617680d6806f18040688a68806b00ec06f8abb011e00ec38e8f1f156e212c01c8035006e219c43283570bfa1cc454f8aa3233a37245558aa705aa553a01dcabb011e212c01c803b00e61afc36486c1158a2b046a480910e321f540498ad50fb62b7c56440939162377c9858ace80e751c44f688d50122024c039809328e2024456089ed11ce27ac1d5808f085a0d5c1c58a64885b2aec047884b006a00ec2164093a8e2024456089eb07562aec047884b006a00ec5538093072210b668e8869156e17f47b64093811e2a9ca388091158227946ad89ed15762a8c0498aab070a125c68e81bb18f22ada049cabb011e2a7c47388d5007200d401b836706760cf410b82dd037610b2048c9ed11ce235455d808f109600e401a803701222a9c6e48aa30126085c0dd849715560cec19e82dd085b026c71d8ab31bba10b4564801f15a9125e42583851a3a449a049cabb011e2a7c4258dc915460de475d8ab2812327b447389eb1a9a2aec047884b01222adc0498aab14ca0d5c1ad8e571545024e0478035006e467454f8aa301a21804a35409191ce23540478abb007200d478f8d1d0e8e1d2c1ab8ac9154629946ee83891565023e54f8acd01222aec0478ad5109e125c559861709462abc55584210125128e566808f15aa0b3c0484093806e2b340478ad50122024c01c833d12ee30e424b8abb109e00ec34386ff15a222bc90287d5158a1b2438d4497811e2b540488abb092e394400944979576213ca3641b78d32501a049c36b06fa2aaca8e8ab28123023c56a8abb15922a7c4658ab31a4a1c9c55d80370076107c227801308922aac8768aaf06d62b1416e91da811f023c0498aab153e0dac0488aa30c0a06da048c36b09462b043a484a3158200e401d84970121128e01c803b0e42108c24bc9ed11ce125a048cd41158a) (ReplayFast.packedGroup 6 0xd6459e8afd177a2d5474882d712e62fac4b58c2f16460dcc5f9803717412fce431809b01460d6459e90391f412fae5828bc510c6026c1ac8b3d15fa2ef40e389a719012c1634083d310c6026c1ac8b3d15fa2ef442b80490812261c5aa8bbf038e40044f0896f1c62269e1b98b228d031a044d380a2911f0e1403a9561224d218e051888f178a25c44478d61160a0fdc90883d317e62d545f580a306b22cf457e8bbd00ea2fdc431848f181e359c60a82c5040a1bc45b54c158d82304e1ad9212981f0d6459e8afd177a01d440b8caf10da2c8c5d0860b252e0042431c7ad0b362c441ac8b3d15fa2ef45aa81c7104e20ac60481911bfe127c43187fd1ae92fde90887ad088e11142428c0918152c165f98b5506b22cf457e8bbd17ee2dac6098783160a107c3b54b058146223c5e28971160a2fac6098c8d03261ebc6074c138146223c5e28bf312e22c145f5835915fa2fe460a8c13088a09444754c158146223c5e28971160a2fac60484470322303e607849c98272bf41ac8beb17e62c14051888f178a25c45fc8c0b181f0ac45f98b5506b22cf45fb8b6b06b60b545888afd177a071c58686c103ea084c4a38d5b1e6626647c78ba10b3e1314306918c9817209c2cc859b195200525fcc06b0596092c4c6934497ef223c5e280a312e219ee03a8389065a110c33d8ce6960b223c5824bf395fa223c5e280a306b225c418ac2e900ea0e3c1f98e3b18460c525f5c88f06b22bf403a94bd17d62d541748bf317220e3c1f98c231d7631541918f630bfa030c6c84bf3911e255c5e24beb911e2efc5e280a312e22bf45de888f178a0d6459e8b11265e275c63e80a300ea25e46e08b6b03de0e243784b1186b22cf457e87251779223e0518359167a2bf45de807510ae012434b805b0a3e2d545d08bbf038e40044f0896f11862e44447844316d62c1c5914b0d814604dc8de851f1dd52c165e2939b01450d661ac8b91160a215c0248b09835e230c051435980ea0e4c1ac4b05835e028c5e288bb17822ebc3058a4f12e101e603c90b286b30d6443446818d02028a57cc4b915f1269e5c88857134d2bf60d780a315fa2e4442b8b05134e2f12582c1af014625c457ec1af10ae2f0c57e8b019d762eba57ecbaf16aa2f0c03a8915167a2c8c1b98afd16aa026c16b80a3167a42646668b6b0e8e10d45e086191fe2358257ecbc3141e33343a38d6095f313bca1e4af5910646f455e8873089201d47684af1a7520bd2576c2e91eed2ba64c388930f062ba4224844f085a2f5436481ad178621f460e8ef9179a2f9c82d8ba895d334945db4ae5835a038c9d083c917fa31aa208c15708220c8a570c36718592b7611c8237015101e603c943520812b662c48e768a13021c04284f1003a082a178c2f10a112b5606d80f300592b462af900508c92b3603a86d300661de4423943d1d5202e42c585f6959301d4174825321b12b1603a805a8c33186494f4ac180ea199c3068caf266648c44484abb80fe177a55bc23b13a12a6639a8b288ab3136c2ac4a6580ea18348434a4d80ea2192508d3e925f1197e273873e88bf117c32f49c98c0e33e247fc7550e19228e0f7821090eb037434d94f700d9217642091ff0265213665287049097349c38548499122224c33784748b231b6c3bf456f8ade3ad2040cc01010115663de870c895b074c1634469a19a237a040c08117a9102e7a6812f0c7509ee22788b4846710b448441fd8f2a1e4c2c1419f9dda2d14a838b7281c711240cf409590b21f6a03ac27b01c630744c38f05026e003c4258075012a3d8c2c8883f03fa18fc67a840b11261e0c1418bb510ea2d4c16a893519d22e7c5d8823309a203442e642339a963a920fec27b01c630744c38f05026e212c03a80951ec61644426889511222fd44a483d30f0645a441c896f173e2ec45a9872322463a92071c84b00ea164407181fd13922ee45a982d50e621564425884903fa02544e49381164216440fa820d109601d47b18849014603446ea860111fe17240dd89b7256a31f425641fd909602545cf884b00ea2ebc071884b16a6038c13d80950b222124425884d17722cec1c9823303fa1d2c43685fd008e2c84a3380d10376427466c8b0684673d949c040e39146038c42480950466272403a91bd10963d8c2c88a77175e2c845dc8b3b0c8618041b380450e6207d423494bf142206ec10b89471ab6334c2e38f5b098a2172234c7310c8609ec4258075012a3d8c2c88849014611a44e38a3f0c422294088841f086a2fec04d48a3846627244258bb916422cec300873110962124051807504f60e3c2c8883f175e2c8459d8367008a07d4451889f068226dc4a2909d1532085a1a0cc7d180e0d02508c27b109601d404a8f63109a4ad471d8bb11a7653324f3c2170432099c4ad485da98a2ec2234c1f5008a0d9c4dd892713ce085c10c87dd04ce2a8a119c84904f6212c1198a4f270108ce424827b1096213442e804727020e3c1668469046606a489a820b294a0aac73f49c9812a3a724d3c8c300911a063408b9092af22f4051469d9036160a340c8bd178917765e5800f179d170e2688c790dd609bc532427b909621240519535001e396a07dc74f0b0502564e4869d10962d4c42588490b221a0407d860d149e003c5dc827b16761d1c4d3835701460b54616897312ee)))) (q (q (q (ReplayFast.packedGroup 6 0x131c2668675114a28fc09e896915562c1a240c3391b16042a1dac60b035e028c03a94590bee19d4073897511490e5609f822f00ca30745d842b99d762ec41c7807518aa003c48a80910d5a064c642930280cb379c4c3807500ca308c62a8c9d1d760e3c2048f630e3a17f436f81af0146026c43d8f5122362e7a032c07500b61b7c0d78de70092003c4c38c010146026c43d8075072a2e9c5a88ba500ca1cd416b86c307523d8c305909910d224bc1c98c2b0dda275c66282b911490ea64c38ba5001e2e9c03a873716720e4ca958868872b06bc6f38049130e028c43d800f0b420e5458b8b271652513454c82d725790e560d78de70092168436f800f130e3004051887b00ea134430083b50726219c782871d072a03441d443b5835e379c02486df001e261c60080a300ea0ed4238c75119c50ed636f8d050b4221ec5da839505ae00445a0878500b90e5630085a10dbe298c5ac8f752aa626ac02e8ef313ae0b94067842e845f379c04d81af001e01d41ca91b3076a2e4c6e484710e023ae41174471a3ce346a1d3c87b0ec61d9428c851b0a2a08e411d8237074e24244db84710d321914aa2447190f62384405867922f10e9e43d82e5074e234c4528679101510be62f89090ec61d94171851b0a2a10ba1dad1b3172a003c60081af00922c745378b97014621ec36f87350f0a1b0c1da914f171a48fc3008ef313ae031c0678c5f0fb2319428d8515047610be11b869c876b1b7c007846d171d0e560d78049163a003c5cb8075169e0e545ca842f08e21cd43c286c308aa0ed2238d333172510be58e83d3085e2e4c2388ac1171911c65c9809b169e0b5c2d0847112ca1b248b0447190be3f148ce8b36885f2d3c58e800f172e1cd43c286c3085e11562d08c44885f01d41dac05b17190e565a78b1d035e028c04d887b0b8235f4562925b229e2e345c980d10c0233aa1b1c85912a90ae662f89090c361f62117cb95172e2d9459b82dd0c31062609483ca827b28f44cb8a3f137619142e4813d0c4104fe1ca8bab035e0d8c02485a1027e1874a478477179e2f945478b2d008e18041da8b5f1f92004406885cb136e26f44e08c7d185e23b45268ebf0d821c8c67582d905b606ec0e4830105fa2e2411781ef0746108c38a8bdd09d21fb47b288d3154e2e6c4ae8189085e0ae4240422f871601d411786f10e9a0fa21dac13f2b022ee21b1c39504b104fe09f860b177104fe5ba861d072a2eaca478bcf035e2cb4300845517363a041b182590d821c8c02485a1076a0b842a5804503ea11c44cd818b027e19042e381b5137a15249a3499b8f9e13a44cd8c7d2345152e30e83951756523c5ba8b2d0c02152c5af845500ea2d1c66883e8876b18741ca8bab291e18042a581af04b201242d08bcf0e461b041b18be508ee2a3c5268999299a242406789730c82275c1da8ae103ee170a2a5c39515362eaa22ac54b08a92a6e06882d5149b06bc1ca8477175618745e782590d8201244bdc5a12025152e1c9807510d1115630e8bcf072a2eac03a8c55168e38045af439588aa0e545dc4455959a2ee43048a4d0e9a18745dc8609035e2a6c03c845b0cca1194273807510d23a045e7872316ea1b045968be5168e0d9c0fa8c3712f60b745c4845523464d344f6854b11ce19d4794833c88b72b4422d4c3795362dd40fa8b2d06ce2ee403c861d179e1b040d78be517360ed4332897708ca30e427391a295bf1d343068a4c95372ee456690e7168e18745e790391736558488e8b5f0c1a16ac93f84c5249e3e3c87c89e112de2a6c6a98b88959b2ee40d791c100ea18344348393168e32bc38e8c2316be40e45ba861d179e16ac882834a940f01644da434b8d820d2c2b9497b97362d1c5ba81f5035e2f9430e8bcf16be421489049198e8e4e0230ec61d1771142e03a850b195d187603a8adf0c1606bc03a89190c3a470248cc60b00ea246462a83e892332cb45a38045035e281c5d586010c162d7c1b980d112f6039c0858919180e470401193fb16e925ee03a8a071756182c0d78259009216840f684770bee3e6c8e08023159a25ea4ecc60113b2172a503c0750c120fa475d8caf2072281c7e386f7208202e407b90d8984f19e44524c1798722bda0d4c1a904092bde27388d885d70bac57b47bd8f7a4bca4a9c9531015303e0a5915e97ef206c49c4bf38196034c34e4beb8e9e07f2588cb9706ca2dc2586c4ef1c9d05de3338155050a01b4928855d0d6605dc2b085db026649744a49128960b21042ef4b018266177a57ac20b24661fd43bd49a797862e4446082cf178d200e8de840310062bd44b8d2b7230d218e0d780488d032a94667932e86b30acc07d40499622028c42b8b0100922f144b88b010d022c3457e8bbd00ea2c145d0835916aa3aec62a838f1ec617f4360911a86b3218c04d8857160201245e283df05ae0d6459e8afd177a2c145d089a71ef12c1642b8049178a218c04d80a306b22cf457e8bbd00ea308c81c8b5516d60f7c60a4b018d022c340518afd177a01d440488c31ac22e442e08bbf0d862c0475d8c5518460e3c2fe8ba11ec6446a580c6810b822efc431809b161a0d6459e8afd177a2d5416b90010e6e27842cf896f160218343058f6296030d6459e8afd177a071c03a886906ae0c34061959315111a063408b01160a2f1434088630136) (ReplayFast.packedGroup 6 0x3924450859f069508be011860d035e028c08190a6834b16a4130408d80ea0bbc72f808d0c1a354c24b86650cd2471487c8c8d049617847d283d1079e115c13e8c09098102363298e9b29be16b40469440820701d43a68864809306bc4ab4023835e028ca728011835e028c45e802302062e4c00884e5110616f412c914f08320cfc0da4023820606bc05188bb0092008c1b68f651769008e11780230bfa0124008810319c2218c3218389020606921c4cb5716b22cc439e878c845f16f4024810305f618c42de8e0280470124008810309ca06bc44185bd08ee01d462a8ce110c63c145488b53004608ba024c5bd04b23aec008810309ca218c2d0864300922d5c26f8b168093004408184e5035e028c45d8883009108be2d085bd045e43cc59289dd01a224244db94b6845f16842de8e3505aa416a024c8631d76182c782804907263d944368b2917961c7422a40499e0a218c2d08ebb0b7a06bc23b8a9100920b5484c8e3513b901262d085bd0092242406889d7136e52dc87989891885040e00881af014622ec2de80751106040c305908710d2219485393c517a60e241c783930e3a09643648b7116b602f4431857305aa168431489e4820706bc05188831cb600440d788830b7a11dc03a891504b24a5c08191251f0e2d4c59d8bb316d252fc36487311a1907b65ac80d1164d040e0d79384802306bc03a8011020607b4117912527090e2e42c89a8845f07b40d79321014507b60818011035e028c03a860b1d76421c85341038b7a004412c81af014622ec1c587470e96429c5948103270a07b484c822e8717004401985bd0da606bc05188bd00ea219438287070c164df47db8075122a2e3a008c38b002206960d2807518aa355c0d285bd04b2218c3218ebb252e01d462a85fd09a24a644de8c2f1676134403a8c9d0e3a31542fe8ebb071e220c2de81af08ee1b04a668f8f223606ec1f9888f1a7506960d780a3117a22ec44185bd08ee29bc5c98b37163a0cfc268873d008a09648a784190d8238bc0da901122da06ec3cf899d111e15a43e78b65006a26ca008c5bd110606bc05188bb0716096443186430b422a4445e84770022298c5a78b5729d22c5c59884d10c02011431881b522da42643cf899d1c6a15a455889b0802306bc051838b110622ec1c885bd04b2218c2d08643117a11dc03a801121e62c9459f80d1008a0dcca5b86f51382026c491810b0c62355c07381ed255a17dc2fa948b1f361a146048f810029004636085bd04b2218c2d084d100222c7458a81c71f1e275c48482d305ae0b540d2809a8023134436085bd04b2218c2d080d1002218046758b372022026c16982d5034b069471a439196b62ca45e580bd1b3e034430081c706e620dc7978a6887170db40d780a3117a220c2de847704b2218c2d0864307220e2c1c98b65169e2e4c19f8f0287230db40d780a311060e447b2874d10da182c72d4391835e01d4688938486db06bc051807511060e4467f88690c164de219fc60116390cb60ab86bc8573134439e8eaa852b01d452a422f80ea182c84381af0da600cc3a18af90b6908260d79182840f081c104836d055635720d2c0750712110c33d834f069a0fdc8af8c4f0b62081209ec1af0b8904d64418a1682072d6c7148373168501967f680750712510c378832d0b1a4552024cb1f164a1b04752403780ca2c2401b81af0146019409a809b10f604fc007807516b646cc6f38bd30092040c5d385a1027a182c4348d1b06ae0e445b88c25168504f60078bb48207003c03a866708fe2ed201bc1350136019409f81af0146003c01b8de715fa2c245608b2906de2a1c1ea82d7084e21ec5d386e102061684068860112ca25b48268cc5194233a49ba83ad0b96045c08c8613034a131c45288d3052a1fac405403780ca06bc05188c300ca04d404d83d505ae06bc051887b027e003c03a8bcb16520dbc09e8ac5174e1b84400896b185e2ed401b860b26ba2d0a09ec1af001e2f2c6f38bd300921b0c081846d1769040e5d386e10b42040a09ac065027e06bc051800f00ea1a5c28f86cf0cba283c02d81370f06012409a82b92a260b544618bcb17a62ca45d384d10d860344300897a826b06bc09f869700ca11bc051800f045e04f409a422f835e003c03a805b299e028a09ec1af027e283c09e8065014608bc46185dc845f06bc32e80490b421b3c3c1851f141e028c007833f1e0a311209ec00f00ea1c748728d0480cb04fc0d7800f00ea019434b851f0d9e1974507805b0f06012409e8395172e2c745a78b9517261cd41178b8c872b19741fc867a827b06bc32e80490d9e1e0c28f8a0f00ea016c34b800f057204f441b82d513ba2d3c58b8b5916a226ac2688bf50c02277c31f8dec85732dc45b78b4b16da2c645b38735045f1b0c22a413d835e1974024807500b608bc2d0914f1ec6287c09e422f8d2e283c03a805b0a3e04dc11781af0cba01243678783072a003c03a82b90e3a341439a886707262e5a1caca0f00ea2e4c5d88d57234e04f215cc1371e0a416a117cba3171a0ea45a8413d801e283c03a847080cb04fc0d780a3001e01d404d887b045e261c6f38c010092019415c839519c6182c84c81ed0e3a21a48b48357072630745ab8b2514fe2db42368b3f086a2e8c879957d008a0ed4068848109ce039c07489d90bea)) (q (ReplayFast.packedGroup 6 0x1a9e1898b5510c62f0c31f866717422c8c2688a6a8cbb0c4c320461d9d2a49ca2e2c32b0b89179e16686a687073c2486780e904c10cae1898b5510c62f0c19592af16450cae4318bc306262d5450e800516fe2ebc45c861c80f70cac5e2807b10c620045e1432b865630745de432b80f60cac5e0838f0bce19741c186a9103e127232ec5e706562f0403d886317860c4c5aa810711361e0c3d58c21177e064c361849b093a1af41ab82cd0bfa2cf4318c6e30e76071c6e345e786562f044318bc306262d541e983f908ea2dfc335859b0f82208c413871d059a124c59e86bd06ea071c2fe8c92871f0e3c23a866b0b361f0435c8493104d0e3e19f83831842207c73a43838b364624939882127590cfe083889b28c23082195c07b10c62f0c45f882d178d0136128824b009a00542928dcb0705063e23a8de30932064c0c7429f917e2f1a03dc86317860c4c5aa863110c62f0c14f8bc7071e0a7c5e3807b083e218c5e1832b067e2f044138829020e1eac610871d177e179c0c994610d7a19d42fe885b14ce286a19fc29f0e7a2f1a195c29f178e107c32e8d8f16d61cf45e08c1f17420c4c5aa82d510c62f0c19585ff23121c7442d8a1b180e30b419f8b3c8dc311147ab465d90c62f0c2cc86e0853f26e45d7407b90c62f0c14f848500f61c0422980150b321972380cbc700f6218c5e186011042207c8c4838e80f712144318bc300f619765e0865d118a2f1232ec8952a2a224a300c73d178101ee2468485053e218c5e182cd167a01ec90a8bc70c022ef41c781070f76226a300c86317860c4c5aa81c70e7622e45e2810711361af43c187ab0bfa2efc37186c31b8d0e3e45c8bc480f70b3459e848d0912218c5e1831316aa1aec35c8a15178a01ec45c8bc680f7107c13d844916d62dfc03d800512e630b2189c7351782218c5e1870111722f1ca8e8b6b0cba0c4c3ea87f90fe21fdc90a8bbf00260054364819119062cf439785731872288c42d85fd0d76166c40c924322910c4e39a8bc110c62f0c38088b9178e54745b5865d1006114c228878d242a0e3c3f588e7144e1804166848d167a1aec39783128c03218c5e1870111722f1c22892150e6a2f04229878d05221974441874d104e216c2fe86010d664e3c5d0866900be31d4190438f8e6a2f044318bc30e0222e45e3880308a61e34a8e8b6b0cba07d459e82cd0e9a209c3c1838f11ce289c42d860516450e3e39a8bc110c62f0c38088b9178e54745b581f5167a0da45de86c108922dfc16e80130ace107c1c7865d14f60ce40738baf12862c8c5d080eb09a2263c82c480390c62f0c380880191722f1c57d8bae8fd7107c2248ee916fd1e362cc859b002a490ca658451058a50923b5c2cd071a12623a8c79f0d311d3638e87351782218c5e188290e8a011c1b68b3c8e970384673473590c62f0c4628701978a261c2048bbf183a2ef438084b70e6a20244a48ef9190e462c67a8ba10c02218c5e1873316d62c8c059836b071a216c59e8a2318724a7a39ec863117e2f0a39acbc502022f02380c70117890a0e4c38c8712920a0c62b47019292321c1418cf48dc322fc5e0467b80da33d44a6465f8266345c26f431f83a60c7c580465d90c62f0c46288b91da22f045e3951d16d60dac591464196aa218c5e1863186ee2c8a30ec419178d10ae215880a8c3321443db80b68c272144459949708bd0e3e1c78abc8c03218c5e185dd8c062c8a2e2cc1d178916c6225849c8a9701a43038d4289bf04cc55d44c190fa2664172842e89030bb456144778c0e2da2238c477090211c45b4845b88b601e2240c49716ea11c42408a6516e1125e4418036890322ec0d78b7688ff1324375447796ca00dc0d793b688e32d9c22ac011006d10fe43e892d11a110664278e511ca600545679452876b2ea42d086288753223482281ad1be90e566478900872307e42148336871f220c8de8ebd0fe2200a1c4d0930d890db62cc859b294a490c67e8175032611e499a433f859a2c8c1bb8a89174216642cd8475065649cc31f86af093a363c5b592af05aa28745d08cd306663d3c4748bbd03761d2444c432b8bfe1e0c3d587bb177e2ef439c86c321e2216a14dc37f1e7d0a5e5b98b2b170e2ea45e18b5d06ba1bd2024c049006d0a4641f8de884bf0b5414b422f92de32020b5c5150c82187a0b1c3810b3616646c79194820f4f8467a40c58e920b3447890e8811b06bc05190a7045e06bc051804914de008c306886f00ea29948738b931dfa2cdc54881c7008a0314083808d172a0a6c3f089d7198a31f44528d8d0cea197c5c7408d8c1a01d44348357038e1b0453281af014621bc17d8a9d011a218c04d829105ae2a944a389e512ca085c857945f194224240f888cf0445031606281078b562e3a062c1af0146041c45080c4820f439c59b860d1dfa011403a886906ae29945c981c70d8220240d780a305f613943d0808d01360a4421b8439128e279410d90af12b503168738b370c1a3bf4022807510d20d5c5328b93038e1b0419581af014629bc43782fb1312275c4ef89e118fa317c6a688d512de42bc7e9871328be086c5528c3d171e139c274843f01364cec0b58163011a218c0838b95018a3184134881b0a2a097c2c1422f835e028c02480230c1a21bc5b2822f166e23dc5328b9315221b0460a88870ed6) (ReplayFast.packedGroup 6 0x2d4019876d22a20f341398c8d1d8211b2139c06708821fba05ac03300ea357409980b504960944139884305ea0a5430482a506a601b456384b1011e17c21a9c563135d0a963bc8bed0a522b1c0364295816a09cc17a8843006635741258133052a1de45f6852900da18345634295852a13d41a982a504e60bd417480b5049600cc6ae813300ea0a5425885890bc622dc69080a3090604fa14ac0b50ee20a9413982f505d2210c0328f07275200dc441829513850d4e73780b50ee20a9413982f505d201941f488431a7a055c0a7835300ea4ea42eb8a5486a716242be881e854b02d413982f505d200cc6ae824b0266358c03a860d238a32bc2ed85df20aa2ab45f6881d14e109ce03a80331aba04cc72f90d91b6e09cc1e583530c1a137c2ed90f9158a2bcc15292a686a702d412591c4854b01d4248886884e702d412591c500ea00cc6ae90d91cbe02c40bdc60d160902d60198d5d00ea02d40bd8e5f01620f420bdc0b500660ba417a90551f4a105a05ac17b016a158c2aa877c816b00cc0bd84411aba04cc05a8d6324220f24475860d05ea323455685e082f700cc6ae813300ea178c23d86fa816b00cc6ae813300ea01b405a874323a22ffc556814d8c1a178205ac03300da28a40328843247206bc1e040339cde053403280b5078a01d41e18e5f006604cc09780b1024605ec40883e9191a1df4139853514da15542f1427393161614601414d80ea02d41e1803321b2397c09781331b6e048ca1180b1078a0ee46b186e108924f040a683eb2702396464686fb17f21df44c985e2829b358c32e87f31a8e4e02019c075016a0f0c72f83c51f621b6c2d688c900d212fc1528d63029a0d4c019414d80ea3ec415285ad016a23241e186e1029a1ecc36d8e5f078a319c139857b103d0a9605a83c500ea3ec42d683c31cbe1b6c4648069097e05ec03288110aae09cc4c589d31cde00ca05ac075054a02d41db8fb10db6094c124857f131a19c49858cad0dc24c44579800f100915fe15283b7049214ec12986db0afe0fdc9088487151a15747b986b8806700ccab9457f876e0a9412986db003a01940d7898b0aae20441a98ea88a77094c02f853a890722f440c43b79cde06bc1db8065016a0f0639e813e852b183414a43b780ea0f041db848318a10f0637080751cbe1b6429783c10f0219742c0860d15690ede03284491ac6111c370813300ea0bd43a183cf04961dbc3bb8773076e030425180fc8aa31824abf43b781b2500403683b70afe471403a85650bae4c7a1dbcd472702165c96540b580ea0ba472f83b707e64f0412480b514850ede152869700ea01941db884102662b2412490cd07fa1c7c7b9881102ea196c29d90d50aa2207e30686b48cb732341f443b780ea0ba472f80651f62135c1898a43018205fc32d8811103e092c1db8a56903f2c0c3be91e1219920466f78f428cb71ddc58190cd0aaa154c2f142a580ca01d40d685ad14023ec432d846b10220a9458190cd0a5646fa32dc5ad0dc2551c298865b23de18f4908824b0cba0f3c4218a50902339bc09f81ad00ca1cf6306808d052a460a032c73d103e489403283e88e7b207c4088e6f0e79207e01b80a3117a204481c860d1a3620660468b4e902306bc24b813f1022028c00888bd21322e32408c497027e200e0088b9e90033a3403647eb892e04fc0088a1f00922e323a6c2d7022e24b4a7e473d801e01d405b473581362e1a380c0a317c51a7628d85150d390d461648286805b0b9c1a89113005919c636d91188cdf1a6c37e944e8c83210441884db0af1180636a887087170e2c28e45dd85b621622e2ca1b180e287416a8e931332039c4444331983e0fe46b1844917ea224c690866f0ce209e4572431385d236da0f3c3f305d20c9c191838d03cd00ee427803b29f22b3a01dc84f066200ea15bc17109390a7e1c082e7069905f68d88253195904767318c4f02fa038e0a5801880f7218c5e1807b1722232c431807b1782038c4d38b6a81c72f040718b5500f62e444318bc3118e0c4a071c863178601ec5c883651782038c53d88c711822f145e390a116fe48145df8c3f0d9204742ee8863178601ec5c8836519f5047621083d505aa287450d833312fa301c27b8da31b6a0c2c0d183af0196059c08e89991252168c42c40e380f6218c15b807b1722218c5e1829f1742038c5e3866710d62eba2dfc93b039915be3028d0889f3156c7f4432b981e0f42189c10117890ade7688bc4853f232c5e040e380f62e4443188c1178501ee4318bc306562f0414f807b0d0e2eba03dc3130c8217145e3832b178201ec4318bc3118a2f143008def01c601ec2e28bc70656218c5e18bc1118a2f143008def177e30745de86c106262d546648b6b05aa1c9c3ea846f056e279461c8d5b1332288c6d9859f10b616fc2fe8ba11aca56540dc42b78f0a0b544318bc30e4e1f7c46c857309f227d42b782b689f3139c4318bc31446241442d859f0bfa34bc5d742b78f0a1c9c6178a0913ea3b3c6d98eb51b4e26b44b182b709f1038e61f80e3211d18064c392948b8b1804195c07b0b8a1a9c1958bc48d4f204440987c1184211d43368193093a1ae432ec2ad0307060c2c680148b8b17141958bc50cba2ef44318bc306262d54353889b07a60fe45bf82d716464abc50e83330616030c5448feb175d))) (q (q (ReplayFast.packedGroup 6 0x3fe00781ad1cd603fc00b4103835a39ac00b812d0206003c36c81ad25ae55e408ecc0917fd040e00781ad1cd6005c093862b05f2323496b4017835a39ac081811d19ee14cc00b411d820616e429993670c75040e0d68e6b05ea040c1e7824904963d349b38ad28207003c0d68e6b020641cc908852b18ce19542054103801e06b473582f5020614c43ba83d10dc241ca081c1ad1cd6040c31e86391e9a094c2c8805f0491040e0d68e6b05ea040c17b93670815040e125906b079e0ab4142877f1082060c31e4017a922163436c824b27720a141e690b9055a005a07fc12d18124b5a046cb75011a1184692408d96ea02f422f87f7011902f657d81b701471fe400a409b8d0e0e1c166844f1b06532c0db87b8811b16745ba40758c06171c2e480cf152d00de0078a8b170e2f5408c81150d39004616e907717e1003e03a8011001e308c01b40799062225201bc011001e00dc75d880280672d6c3408bd2801f00cc12c807914ca00cc12c808d0ca6003a046cacb0065003e01982590b5a003c2ef94410bb501e603c803304b2142c97540798066096403a850b0f9232ba019c0bd0c16004422a807500f202345d39087149e2a44019408d827a00da019c455163e003c04d803716a200144a383df05ae06bc051801100f611bc0468075174e421c5278e7317462ce45298c2b008a0dcc60a8965042e28c4238890903e21e741ca803280f300dc0d780a30c160044007809b1a3a3c7c81c807906ae49fc23891690cca2b4426c9041086a4e8c0738339117625cc0028b5a817b2d4c22a800f013600dc0028973035e028c0088075173e40e43068b2108e221a421a835d243902d62198260811b003c04d8857110221ec03d81ad0e0101c60d6807a80cb0c6c68f40498eca2b743b14011801e026c03a81af006e220c008804907d22e345328adf0c1a02345c98b3710d22d3c3608357070a11c475c82dd185a2e3c4bb8079187219948d184e708c9008e101808e801f01c403a8037011a00440078a1f07263142007c075006e01c405a8caf0e3a18340d7800f0046019423880bd0b3e2ceca5f834b17621d1c9c240bd80ea01c405a8caf0e3a06bc051806508e20b540078023026e02f4782890518722ecc4bc8b3a817b01d401b80b5195e220c0d7800f123102d601b8011001e2e7a038c00f00e22d4c01b8011001e01d46118b9e80e301240078b8e80b706ac13a401f92a608f2007c0bd001e04fc00880b500b601c400f8b3917461c94081401f80e202f4007813f003e028c45e805b1e3e03fc38e8103172501c605e800f027e004400f80a3004601c407f9464820702f4007813f003e028c45e8011016a008c032847102062e9459c8b8d12f23aec4f28c9f16a1040e05e800f027e007c05188bd0046016c2728809016a3c1409b806508e20e7c68e835701fe2e5459b897903ea27944f68b1d1ab627c446a80450dda28ec3b28219037e0a2c15d8ec318d903fe02d806508b502f605e81af261200da05ec60b092e04fc00880bd035e07a205ec05b004604fc60080b500ca11c403a85ab035e32bc61180a304121c7405e88bb06962f2a05ac05b0fd61824081846c80b7016c03a81af006e182c0518011210e4f3a02dc60900b616ac26c85e1158e1b5403a90550d2e191c61183e880b716ac03a912f0b56016ca0086090bc20bd403a92c71e3d016e30485ab00ea50a2019c95f1fc9008e01980370022008c0d780a3279e00dc00880750e8e338c5cf4023806e0044019805b143e008a04ec6e11fb5016e01b8011006606bc05194e5006e00440d780a300662e8c59c872500ca51545398471062a2d4461582d506b6305458f83ef07da011407f809d220e25140758c7d11c6387a019c03300b604cc62785ad1cc6052c00c81710a7604749c3405b816a00cc03280751f62048c0a482f50e8602c409487731bde0f240a6805b238a0fd451483c0829b01d47d88149024602c40bd87428293048c01980751cbe1b641e381490efe12cc0a684411f45053609180751cbe0f1c36c81490efe12cc174860d1a45052609180751cbe0ef41e38033029211042b18a85191a01b413f814d07d2537c15b801a829b00cc09180751cbe0f1c0a48441029d052603a8e5f05d2048c0a685e3029241520a6c4d509b2053430685df00ea070a0a6c0b50246019c08f8c091cde1f4a091c0751f6202d401980650786397c17481230eda0f34142805f1502053426a84d927421f4c0f587f51026203c105916510cd05362f1815520a9048e03a8033016a0f0c72f812304e6053426a829500d909ce03a8033016a0f0c09181c39cbe053e1749054824701d401980b507861b640e1815502ae053c1e682510eea048c2eb81af04e60054a1e80751c2a32ba139c58d0b021ad2091c075006602d41e18e5f02462bc42c584f4838718347ef4123816a00cc03280750b563ec40e1827302460f0a139c5ab0c122b1c03484d9096211920e1c27300ea16ac7d880b50066070c0368551076e0ee41e1c2f51b121d0a1dcc1c300da13548e290b2876f02c472f86d90a52434214ac84305ea12cc9dc41c3806609cc03281c320d6210c17a93b9097216d20e1c075006616ac304827303860fd420083fb1f6202d403283bd1cbe04a46f783c08387092c1e483cd10860bd49dc8c0d0972070a139c5ab0c12) (ReplayFast.packedGroup 6 0x70c31cc8cb16b5130650e84c11435115631c81c319e61cb431e8b5b038611543028b1688ab070c42d8455118a2d7a31ec03b16a518ee0fa95012721115622a8639889e18e222aca23187228744f88d5b10122d2c53180710c723074224845529d22d5c4c38b4d187e45a45ac91d31e963c5c4cc8765182231dc3ee85a9046e2fdc8c946399a4a2d4a31bcacf01ea03cc69784ef002918ce16b94928c5b2d3c1bb8b1c84cb20d413242a58db20a9214ec7570539001e1c0800680070b64001417782ee271205bc851016d18ae2d094b68167019c05941378ce204da0b5c87d02d51866033957a8c23184433940198c22006200dc611003514d630885348a73184429c407b8c7601ea309c63300f5183e31b807a825f04bc03d4125824a01ea306c66300f5182e316807a8243048403d4127824e01ea096c12d00f5149e293807a8c13198403d45ed8d2601ea2ebc68300f5174e33f807a8b7719f403d45b98cb201ea2dac65700f516ce32a807a8b5f194c03d45318a6201ea2d6c68f00f5148e291807a8a6714cc03d452b8a5601ea2cbcf4d00f516462d9807a8b1316b403d411b804a046a1edc2d707b511ce43f8aae809321f402442a58b5e0a9214ec6df08e5001e173829c8007000c003417782ee3be22bfcc1d0ba5062e2d0818a8afb4fcc101457b86e21e6a059c285016515be97f81f08ac752ec0a4440b881636f22abc74923c905ae2d0816a85371d1414d455586fe15ba2a8c85315a914ee0128bf2847f1d1411f45298e8a22b2285c029152d1386047910e897f112c8bf44b3a142186224bc6d91619120e3028dd888f70e04644415388123d8202fc05f02a511c636b85ba88db21f47bf446b871a4a1a1f4ccc907d1119e588820288cb1b5c4df439d873a0c5a22dcfb904051166ab881c288ab119c0e14441a51a1cd2216d5110e691076a87823c882f505c380440b9da61c020bac1752161100ea6a8258880318e403d43eb8c7a01ea1f4d4430c250f3e2fd857d09e10f1e36a86d701e50ea606d80f306a9003e00783a8878b003c65343b5801e0ed20cfc00f033d0f0e0078ae88783003c47f4233801e08ca1dfc00f08590036007800c877b003c54143b9801e498a1dbc00f1f6905be007816e873b003c70b439b801e17b21ccc00f1b850e56007903c8727003c7c64221801e08821c2c00f196d0d6e00794a88697003ca7d432b801e138218dc00f14e90c5e007936a862b003c64d42f9801e37aa17bc00f25ad0ade00790fc8547003c9b74297801e4ca214ac00f27b10a46007839a8517003c8394275801e3bfa139c00f073909660078b44849f003c5454245801e2e6211ec00f17a9082e00783988413003c5b94203801e2f6a0f8c00f17c107a60078ba88387003c5ae41af801e2caa0d6c00f10a906ae00787548313003c5e64183801e1d4a0bdc00f17cd0556099807f09be43d42f0414d801e1fc44dc814d176d053e4638b92829b1fc402692051372486a0a5c00f246e2dcc4e58b9882071aec07fc00f0c1d03f65c08b2516da2cfc16e8ae0809b003c08180fd002616643f88de91156013441d89b90ea6208c4148ab9191a123407f4103801e03f400985990fe237a445589b9059a34a464687af032603fea3086bb238a183a07ec00f009a261c3f88de9107a20ec14889b9062e504c07f918723021a2c34682c5260a12741ab8103288a1e043bc8d3d1ece093c3c1840714e2052c0f580fd098a0e6481e8047045a1c740a4885b143a356c8f88bcf170200145ab4149801e2eda07ec0fd09ea3172081c00f0fe2461ca099181260a0d5c162849d0d1603fc0268987002e37a441e89b9062e06b444e8a6d029a323402f840714e245a42f194c9207a040c3968148829b003c1ab82c50d1a005c0d6889d26b220949a8878d0d421c748b485db299240f4081814990b604fe50e8ee71331040e007829717c101363f881ad0da61ea40818779027e35fc0269413230e1614346935914da1e34554404d8fe204fc6f4804d0da61ea43bc94b5115639349be413f8da61fc43d48779020606b494d859914da04fca70801508ba52d209fc7f10f52040c94d85990da61de40d6859b225614d44dc8317116203fc45a91870d4a091409f82a50e3a1d24722938d083a216c50d8c072819013608187f10f5219c43698779009a06b42248d7f19ca504c9cf8c98827f1ea436987070e823eea081c7a91c25038e4288617001e038c82e82ef08b2214408183551cd20a8c12b805b1d1205245f440e385de1164428810306aa038c0d882a3077e3972071c00f027e214408180e3029344249b540e3827e0bbc22c83d110a2040c1aa81ad029a038ca188148829b21445fe414985de11648f1413f90a2185a081c45905de06b4081832b0791040e09f845905de06b40a482a70205052672e825700ce457a09fc45905de06b409f824d241904fe96080e38792038c1e8413d85b61a7200bc017080606b495f412380422cb2037c2f50311005e00b91bd024601bc6f7845d1a4a005c03d8873177104de3bd804d0ef1048e00b8123237a04dc8c38017024604dc03791bd256e22c209bc00f002e01bc9df91bc8247005c03d887300de46f420c8bb8820721446fd40ff92e2185a00bc1ad1cd6005c096810305ea04bc12986db01fe1e044a78671183214c4370945d08d5)) (q (ReplayFast.packedGroup 6 0x44ca060c78301820a4e2da88908523070c18589651942052415185bb0635030639a8245020a070c1ea8271041210841df8c3f007207a411e824f0f06168414886c9076a08cc3a68633125a00447b789e512ca030c069897f01ce07e40fb8df905460eb40dd826f02221d6c060878f0dca14ec2c1871309da1d3a060c1890e920a4c383884110861b5406042c984de280c08986770f1e1d3caab4291807207a42d08735048a082461f823d04b2087e3649524820b04141c2810108a9044e1d783ad022e04543ad82390b06229433b874e820b082439a824508420efc61f803903d208f4127878305220b2408986c904b21d240828101043e0a4c386884110861b540f884c507b20a2c03889d50c86168421f8233125a19d44db897f1be622bc2e683af0f9a196218dc1110c1d0b261a8936d03e10a463c181e305220d441f881f08523078412c8735187e00e40f4823d0227082412286c92a4a16840388101051500e618d834b00721a5c3c1811305a60efc14881e303b647140a4860705e6137a148c559052243341fd83fd0cca136c6b8885d0af1044e11e831b0f06082434b8039069627140f887930f2a005c122824f0afe1cd41ec85d50e9204140f0867d05261a6c023814b082a027c08981ef045a0b242518148822710843648db512e625dc4be8c39075e0eb43ad82390e3613ac27481128bab0824210825915ae0d6c39881f512e631c44be92c28aff0914104855904b22b5c39881f50a72082411e870106560f1463845598e92183220ac421032e07dc11d807f075a0c944bf835711ca36d218dc23d0f06082434b8039069627140f887930f2a005c12286df049e070c18d827105aa22f438080710a721cd420a8421000a25cc2bf913303760d6c6da825903ee1d240ec81cd0ab201b449f81390dfd15fe39a824f12ca32841d783ad022a1d7c11d8a4b120208ca29cc41902910ec60e6893d14950d2e3c1869280731a5c01c82f986a230740f840398d2e1e0c01c819f05f201a4035859b0cca4254359856505e616242c2853885f3067c3c18697007208240d7823d029216ac2f08ac7018621d481181c312864b9c16a835d0e021c2c382855703761c7412c830d18fe25e201cc039033f181c0a440398d2e136c3c183b100721c0417c8d292292067c00a87030ff2209217cc2cb058a4714036921503261ada0cfcd2922920d2c00a857f093a175445a403989b624ac00b84d9041208f444e83c50072084c12c873103ea25e44f68c3911ce29042ef86f70d6a1cf403682870e3e176417c81c3033e0b546168741883e082c24c471f8e3e06440d7836722721cd41218c0b002a2054a2886b28e7b064c334871f893a1adc20f8d988d6b0b2c41091c51ae2064c35e45df89b6136438388410dae177c16591c50f6a01b22efc8251f520ab4153849d050e4c62109c749059a35fc0238fa9055608b201cc89d09b61c0c37e8039059a35fc2ab8fa9055a39d201cc6fd0e0606ec44e84db09b2082411e82590e6207d44bc89ed11aa00e44128fa9055a127424c8193211a082a01cc2b10596084c03683570072067a1d8c23d0d2e08242ef86c90761177e26d892b03e2490c0e192110e6a001451e823d00e216242d787010bbe280c33a86b30b323e9471b840087631e0c1d887010d6a1bee34381488d6b39e435a8d2f02911ad665287f71c990ec626d892b03e2490c0e192110e6a00144f28973077e0f4c104824f0f060ec433a81490d6a039c2f984e7194a468c2c58d7f04b11ad60e182091e121a961ae81ae876310d43c987950cae22141d846978f0627141c2469386a227140f8468f822a045c5f546838e9220ac7d48825055a0a9c1e683c9024e210c6b78556866b1cac00689ad06691a061b381ae8cff10d466a42938dae311a00fc293003d19f636a84d90e0919be31f85c68c1b0784082866f0e19182630686088ce70b5439a80e30411198e02c89ff0f4d198638e89788457214c11585508cbb110c1e486f125aa12647348eb28c131824036465b847208ec0064659818630ca2f6c5ed0b5a0052311c8931122182423a411390b2044a1d8c8770fce1d6c311898107620eb408a88d68caf21dc4529179147a169c4be83af156e0eb232ac3bf22f5194e30993cd00f5191e48086c48c4721dc3f387e90eb2188c08b811501f518f643e89970c7a146c30f463d932e266481282e313a118e60d286390f06473a31cc653073a4b82231c45f1a49115611e82030f0a06221a8c23d0f0e080a0d2c455169e070c0d2814d0c71069622a8b4f0386069461c8a2306a209c4167863886a3070c1a88b5708aa2d3c6cb88cb118e17f42ff8b5b0cb22d7a0d2c455169e070c323845506a22d5c32b865508c6070c5ac872104b62d3c31e81a51b2e17f42ff865996a2328c09841a5969a01c443e8455169e298c50e8a1b180e2d4c3298b4b22d236d43148f150349194e1f48e33159d191e1be8b1688c711540ae81c3169e232c5ad82cf16a634941f3846286a311545a781c30c8e195c32c865284b71b243f18cb883b31d2416481d9104a096c0ef835084b70a9c12d4659969a05345ac86c900e221f422a8b4f059e1eec69a808b07e22d2c4e28d7d0cda0a045a885a12a4a2cc43a485570e1a1b5426e46578c8e428422a8655969e070c329c8c716bd191e22a8b4f0c7b) (q (ReplayFast.packedGroup 6 0xbbc908859b02d202fc1e8812d01823fec2dd85910302184c0d88523002903062cd834f06aa123c24881b101f21ae2031c783287e00e41c2806302d250fc07182ef01821d2416684bf1f510306908859b287e03040e181f1035e09641b98149030206c404786b90d66061c2fe860703d2011406885a10c8642d20d8c2c50556209a0c0d2110b36110c17786f106aa124481585eb0d7103e62cd882728a2201a05fd2110b360fd422182ef02f2095c05f81b105e20d5424880f903021ae20bcc2c5054e209a05fc3f504ae023c0d886b909221bc2031c0390f0650fc1c280c108860bbc0d78ce70792018c16582c504ae39a40b4865d06aa12540bc8ffb002a023c65840638386110c24e81930322006400d80bf00c605a6429814880c7110c24c838706ae12740c88193030e018c0b488270b3601b412183cd055e006c1a186a9079e05220b4c08905de451c1538355079a006ca11406384b250fc0f8844305de302c00a85810b1a081435983550bfa039c0228149021a181c48d81e919a6018a060c44307020fcc676849903c6076c162825715d902c600d80b080731e0c1048039018205a4038870106b60e2460e81f106a20f141d783f307620be41d9c5b30b72463c1d942f9835e0ec40388d5904b207d411e873125fa27ac4f68d4d11aa10541588d3905f10ec66ac825907e60ba40388701047a1c741ae89ed03ea23541d8806900d606bc0228367042e06ec19380e1295e434a20ac04506ce08621d8c3b1047a01c4380835d13d6353417c82cb058a01b421f81930876005217ccd5904b20ba417c81af0726061c0c9804506ce01b408781e325e90ec617480710b6616e403682cb03c64dec27180e121b652bc60594f30b2e201ca2883ea875f0d6c0608169071230740f8835100e21c041e28209047a1e0c0e182d507620ebc2d985b9242201b416583b30e3a1d2412c81f50e8231c21d9ce9f10561b849d643af8412070c0b480710e020d6c0608389183a07c41e2823d0f2a0d4443b839f007207a41278783075e107c20a81af224625ac61c89f50766064c1ae86c92412167c0a485bb0c1e184c1b1904b1a82139c2fd883b26fa1c221aec74906b90ece21f843b0766005490882c51a72127c3a4820a887f04b42eb81910c1e16441cc443b8b32174c35c441582d201c43808209075e10f421d841f03860d6c0608389183a07c41a8823d049e1e0c1e983ef03fa1d3c2b383b287fb04b42eb83cb108a183a1d9c3b3002a09c40c8820b09350ece03882c509321a0c10543af81820d6c1c48169183a07c41d88209038601c438083c5047a00e40f48887075d0ec60e186a504110ebe16a8c1d03e21e541d79123035d0ebe038870110ee0e7c127896b12ca27d46628c07114a0cdc33a896706c7167c41985a50b46184c288876920d206841b1438986b605a40608783070a16d4a1f435b81820d6c1c290a108a90d6e0b480710e0203041ad8a0f03e10d6e45e824482d303040b481f106b6283c22a435b818205a485081f0869731a400a422388761d3a0b4c1690e020f14111803903d208f43ca8209047a1b2412c87010b4221f41278731147225e416f89e519a62a8c0d7431b835e07a41c991d485f352c47368fa91816005440a94510d7109c63a482cd032234e4736422386a213943a4816901821e0c11182cd1a723ea49088c690426064c8e6422391060a2a0b4c3510a72030601c81e9041208f41278c3f0e6a0efc060827105f20e140f8816900e216843648909126a259449b822306960da418d81c2869707a403885a120e20962111c7e30fca1d64347924482d308f417c81f10f261e541df8735187e00e40f48209049e1c0421a81690c86044c443810482d3088c39a82090e0210d411e82f903e21e4c3ca838504e203041df8c3f007207a41e286c91e6245e448489051072221c44289e5136e260c70e83ad02d21d8411d8239120e15d438d8d8d03ea09641b481c30696131c27f853b0b910d2e2e684af0a75088e01c81e9029216ec419859f0e6a0824380843505f207c41c2827101820efc61f823d049e1e0c1ad822310760f141c486130c1e144408883af069604e40fe88f504760ecc4fb876886970d2c39a43af8aa61c140d7871d0e9209641b3867e869710d41a5823c871310d42d985b9069701b42ab825906962b840d7434b92e625dc0028c3903861984a9f4223829216ec2cf822307d6183c2d985b900da0d2c16585fb0be233c4355917529e64082111c3bf04121cd421a823d0446070c1b483c504b206bc1b387310cfd0d6e0f481490b3e1cd421a81f1187e0f4c1ad8111075e25fc472822303860da40d78ae104b10d6e2dd8735086a07c411e83eb0c1e16cc0ac92430696106c0e18281000a25cc4f2835b1076155c54a835d8cc209621adc5fb01ce06bc1ae8338869712e47de42238e6a0444111897f12d20c6e57381ae85f3222c060427181820be422a41138b423d2449686d10ebe1d744e89438820b25fc51f8112818330fc01c823d048a041413880c108aa080c3c5878907721b7c39a81c307aa082421081e9049e01c42d086c92a4a15143198f6f12ca034c0fb83891bf10306082827103861cd4122803903d208f4060838503e20a2c03885a1000a25cc3ca86df07aa0824210824f1fba0d6c36481f70a8a18cc4b280d30762) (ReplayFast.packedGroup 6 0x93c1c982f9114a19dc33c872b13fe1e9c2a1854d2022171c17282e3137a2a9c257800c85f307a451f8a3d137624b477a85c905a6070c06182af9d96511a123c46508e209ca115c03900c6214c145845f1165079601c87830cce19a433291c5070a05246b68607035203362788ca50c0217840f19054817f117c29b4063807202fc03181e9019a199c1c281e5029219a43328a110cce214c6b686070bea06a48118fc283cb018c0f480cd238a00e405f87830b3240842c5814903531994334866710a635b473d40cd80c607a43c189c500c607a405f80cd033e1aca066c385019a018c0f480bf00721664358814905e6214c278873e819b018c0f480bf033e1ada031c0bf00721e0c2de80cd03ca226c0f881a90d721adc0b1859b0b3217f40e18d8f093a126c16582c506ae01b400a81af00c60e6439a80f50dea04840c241a9819a1e0c0f2889b070a16f405f8039032606bc03187350456113c2258d8f091a122c7d48599104e1c743a486b30b0e0e4c07f81a903860b9c1909047142108ae2de822b0386058c3b58247062908ae0d78193030e226c0f8800512360bc44d1825883cb03340f28cbf03ca33d416585b50b4200e431f80cd017e08f424e8d9b0886363c0e187350b3206bc35d80d10bfa1b242a28a5a83cb0e1406680bf00721e0c0a4951d055e07944158fa90d5e16c20f2c2af0e0218fc2de82b1059a0b2c12c80f90e6206bc1c981e503860e04712822a855f1c0431f85bd0e3a1d240d78393055e0ac416580f903ca070c1c082e70642076c115d1b1045507962d08259008a08f436481f1002e03441b981a90e6a110c84e90b5136e26f40c38909060e126c10d830103c90abe3a48259035e01142de83930e3a214c31f823d02d203441b981a90e6a110c24e81870d5a0c6c087859f26ae247a0d4c25906e6034402281f1002e00141ef891b055d05a642981c307020b9c6cd832103b634c435680ae81f316cc2dc806c819b02fc01c878302920334387838502b20bc412c951d0e020f14387801703e20f4c2de8731035e0e4c022816907ea101439a81c3000a03e41b9891b147a10e468188a482d316f40b4815905e20e4c0d782590e62547438083c50e1e07c431f885307a608f403685b30352079489381c308360344378909d03de26dc63e92fc83cb16840228731049e0d5c1c081c301a2427482690b5136e270416d82d918fa248c9558d8d0216058455341a98b7a0bc41c981af03e2214c1e981bb0df206a40f283570702070c06889a1213907962d0806d0b360bc442985bd03ca110c243841b0d7600b42f48e2683cb09640d780450b7a0e4c123849f01a20dcc0c390b483530b14247848503520a7c378841a82d30564178951d0e1e214c0b4824705f60be4036841b0abe526c177870d091e07941a642f98e1e056403582cb050235b44158e9f0e1a1aac94742f1870e1d242f380471d3201b2066c2f100721e0ca8e8169019a0e1c166804705863ea20b4c44b090a3ea2066c2f1007205244298783019a208c4128599058a123c5778014819b1e0c01c85bd0292033412382fb04b2547438083c5047a21dc178885307a613cc0b482c5055634e40c081af24e61cd4068837303e20b5c1858731000a259407c8a3d194205bc6dd4169819a052405f80390f060054031816885e303340a483d30b7a02fc01c87830e3a1d2412c81af00c60e4c0228c3f0e6a05a46c7824705ae03441b98fc512da3534157c9a30216058407cc25905ae3f144b589f5187208f436480f90b4216942d1803b04b64aac38083c50669091e42981c30702058ca19829f036206a20b4c735035e08f4364825910a60f4c044859928c21ae435981750922124c587882722ba0f1c2f485870802168407c8e27038503e606883730c65033601c814910a602fc3c1838503120fe420484750c3a30fc39a81c30b3606440ba849109261acc0d7838f105617f40688183008e445c67591ed2362168411480f9228d03063a48258817f00e43c180bf070a218444d8cf50d461a8408382cb0b1a363c24e40bf983a00e4a8e8039017e03043c1814910a603342fe83930b56091c35081b102d1091e01c82f30bb6036c96340cd83e202fc38e874904b203040a485bb0e0200e40d786750f06091c0d881630d42070c1b980cc848f00e40f880bf0e3a1d2412c80c10292214c2dd870108960b140d780450cea1e0c14f81c306e6033431f86a3093a05640b481e90c2203442d085c925762704177927482d31a8c429844b0b564714a608601139a0ea2066c1c30072214c1e281af047a1b243c98795049e018c39a83df000a0b5c37a89e50cae07a46c6825b0c0e16ac27388d71fd217dc09c90228183023c0a440bf807208f43c180c11b1e02fc3ea87e1104a1c041629186817f00e43c180c11b1e08f40f886c90f261e5400b8675049e02fc00a82c5105620940d781630d421aa43fc81c300c64a94951849d0e021cd412c835707a6001439889e5147a4bf46c6825b114a0524274843911ae16ec1a480cd0b5218ca060c5990b1a208a05fc6890291018e01c878305de110c03180bf07fa339c1e48127018201b41658243048e302c00a85970b1a03e62c386128183110c17780bf0792339c1fe806b0b3605e412b801502d239a42e9852306aa1acc30985e91ff502fea1f80e30886)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x181c06185db06161314934896a86eb07447f58b8e80ef1f6c03b8a0506e912d616c85dc895f093c01c823d0fae0122212c881022e1092253c88112fa27c478a899908da16a446789e8892b2e1483e8bd2891f1f7c61d839088ff1cb423f412f825e04b460441d18cce07421b8c3710c5912162d5884f0c0e1a1c214442b91020542098c5ab0c0e04c203cc0790cce306c91191cf2906462c2ae905f0c0e10ac238cb8f11962ed203cc66708e201e223ed20b17bd11c676583ff0ba21f1426d86411096178a232c65f00d910ae0cf905e8853547c702442782020ee2206c52700fd0e9e45c885b16be0c6e1bb8b2c8623328c38042f9859e2f620f6c429085500ae59381ed06ee00aa0f2c08715b1003600687311fa505ae10486550e690146232803782d209143f086c90b6a199c0f485a119ea097431f88770eae00e41278051125a25fc4f9876304d2146c8508735084e05ac11d8679006d0176391805c80a333d43e186cf19ea1cd416b8051038505a643b87e10eae00e4364824f035e079431f85b50cce19ac67a870f03d20e4c16585a1036a0624850873505f20e9c4f98149125a0efc16b816883cb0c4418d82d308e230843e0840d032607940e18bf5077e366c0b18381058a518476f808f01fd079616b81e488e34c0ca1f81c305ae1cd218dcc1d03121c8c43b87e10eae00e43648465183e07a4110905b1d5605244eb85bb18be3bdc18d446583121c8c43b875700721b2482c8149098a08842d5926a88ab224444a82850c26183c62594ee865b166400e82f51ace319c12987b307ee161483786b8806f1cd411e80390eca08e43b1824f0092146401b83d71faa003207fc06d064603fc196441b8b6603e492182cb0f5e0c74250440f85da489c03f43fd90861b6c36c8c4887a314ac3bf43c1826e2fea097c127075e359c09743b18b52046464a43af8a661b643bc43a98f42072437643898ae208e4483424b84964ee4370860b27410e162248d2502910dd63ee83610d9621621b0c7dd0e2a1c4c0fc8aa686b71f745538718869f14c430c90d5055d0d363bc8bff0a5601b21a3d3b116c10afe15f8cf30d4a070a15fccf30411028e16690e91d3e028a157c0f90b2e0a9e29885d30c250a461fa83f7212909ce295861283b30bec1ba840283ab2dd40718b88815f1b841e540398f0602bc1a881f1007227140f4410580fe40cc2328241212900e601c8148812321644d940398b7a02bc22a835103e200e411e878310a60764342809123d209cc0d78291186217c42fd82a70ffe04149be870b03aa077c0798cf50a4249cc1dc42a790a60d1c6924105847a02bc10187890f160d440f887830e021ffc2c785950d56226c93983d31d9604141224291a36200740ea93f10e1509ce12c823d007202bc22a835103e2076404886850b7a1e0c1488d25054e0abc262937d06360afc0e1827301ce06bc022834d01a20e4c1b042738d0a47a442985fb096a09ca1a6c37906e6091498181c28637167c2d08612857f349498183b8855f47a43c181ab0e090a9e12c868523d2214c2de8cf5054e0f0495481bb03c646c40e18c310bf606bc1c9873501ce01141b980d105ae3e12153c66b0d0a214c2de937d226217c435592e2852302bc22a81d90d0a00e411e835103e202448f48853052200748d883470bf50a46057845503b21a1401c823d06a207c404891e90b7a1e0c139427d8c7e42b42da427383564fc4382409184061e0c273858b0b3a1ca41dc8a0f0c461cd42d0847d03860e0425b8a19012229e40f1867a848f12f4426402390a617dc1aa85f3004646c20ecc0af00720d440f8846308aa30741dc40af8f06018c057889106360a2a089c36f035d04160e1873505ae109c0f48877049e3604068836f12d2041414840af822616d433381e90b4233d411e831b0e0221dc05785990ace18fc03182450f060f1436482470cf2428439a842703b20f4c207827d038620ac16b8ef50e3a24b44f2897f0e264dd41d684e90232196a0ecc783007202bc089823d0d920c6c38085b500c6091431f8cf50cce07a41e2824721421cd433c85a104ba220c43b8809049e09cc0c481d904b21cc40d7839306f201140c586630a921534704850e84e707a42b3824f09a21c8c1c98d450b8e40440dd89b705ae0b9463e81c30e261c54a0584e906920962123c6c904ba093c0b581e5a1421cd20b5c5a110ee109c4528a3d132e05ac31e411386360d6a057c0630f06044c35080af0cce47141459191242902be08986a10d3e19d431f8063048a00e411e824f0f0607a40a485bb0d0e214c047887d0b421c04937835b19ea19ac12e82bf104e20ac3ea82a705561b240f282d3069a02bc0c4878f069d02be3a4824704e602bc157435b80c60a2a1a7d0a10e6a109c31e917686370b3c01c4315894e0b02115c06b00ce1842089c1130291079643e892d138e188430f81110eb245e420f84270e6a0bbc835411383ca07a431f8063048a00e411e824f0f0608ac1c28189059e16d43c787910e0221f4850810111261cd40e183d3084e0b5c08981048457079401c878304560c5400a80f519ea0b3c403831b104e1aac31283438be612ec278431b84fa4cca18ac039059e1c0403185b5047a21f41e286c9059e0a24380866b19ea16d431f8245141e1cd4213825d03d2168444186df1012) (ReplayFast.packedGroup 6 0x45a461f899909710a4e782837102f6216c50e8a1b1ab6334c7c5832b032a242443e8bd311962e520cac17b13ba0b5416d955113f501561be805481f704048c580fa80ab4db402a8189074a0044038807903d2168408091cf0d0e34944dc91b323161e0c149846308c216040ca86b90c7e06d2149d1b305260e921dcc8510d16485422f9158874b052402ac05506fb01e41c942938022213c0808d251372462c07d89d5229901569b6801100e201e408091cf0f0646cc8c580fb187e104c7c58365052616743ea8055119629bc20b8b9482b316846ad8cd313e2266428c87630eca0b9417181bb046e1a740ac933c80ab004408091b306ca0a4c0bd8f050b3a1f5403c8f8b231603ec2098c3f239e1e0c0388b9717a6015442d837d1651015654385a1143a286c2608cd313321b1c02a864505ca01d459443659726232c5e54293802201c403c810123663e2c2d0918b01f6104c61f829311961ccc5ca8b650d860b744cc8a1d0296216a149c01100e201e408091b31f1616848c580fb082630fc2338151143a05ec42d41598c8a30d20a8cbd316e21b0ca5340fba39e01c41ff82e9112a33d413c8f3d21c62c0c22e80e5803202c201bc6c30f22071437640299b720d92013c7b111220e940ac86d30ef61de413b8c4b00d900960148025004e43bc531401180f20ee400880fb048a1c040f480370f560394080818903861b042a1873502a20b5c1ea81490526168441c896f1b0206ba149c8530b6a12ec2dd859111363e6c307932d0bf500de03c839301f61c0411e8877077200dc01c807903d2091412785430e6a0f1414984170116062220bc5a10d921c8c02e84d1036a1bac1728645085e275a149c23d0d920f1443b80390202070c16b83d5029212ec2888763035e45c44f940fb80f20a4c5d692b301f60a4c1dc80e517a21c8c0808b61082e01e45d68b9d10b6287419985431716343c1ea953085270a4c213860311822c72213c3b901f60a4c0728101214205444608a6f17262de45a7862d0e421b046cb82d7143a3ccc6ad8cd3066622a477a81c91e8a23d42c1947b2abd0a4e03c88c1171903963d580e481f701e407d8bad077215743dd82930b4242845c58c3f17b22e742138d0f16c20f54364890912ca54c20c5c5a1008a062c2b8823f0b8e1f3c2a3855e8ae31334263855f862a160a2aec0fb00f22eb4959807901f62eb41dc8bd917a2150c61f810117161c843618a93082e343c5b08d97143a356c1998999115236e47088f4511ea160a2acc1c710fa1684361885b205a287416c82db1ab6334c70886ef0656142a07dc07911822e342ac88c1077203ec85087bb052601e45c685a1172a1b240809161143618b467d40fb877201e478280fb0a8623045c68b951726168439081010c5a458450d885b0ab3180c58e45538fc21c842d0887910b628745118d5b19a627c44cc88a918723844195855305b6370434e895120d231622a9c32b09e60d96708858286571684322940e82731e0c61086ed0dd604e444b40fb8b6a15c479c40a18ba6201a028c0cf140d00461dc80a10e020cac02887ab0022039644880fb0b690046104810103860b5415f875700f207a412281890d82428439a815107aa15742d0892d1072039400892090e9a25fc4b781f905460eb47188119122d01460508701077208f401b808b014208f403c81e90e020ee42a183bf029215d42d0805081430ee403c85530142040415f857501f60d945d68b7716c22f442d082d50d8242845c58881133228742ac40fb82021eac85086d3074a224407d8d7d0abe33d2212c77f0a6a0a04a8243658772154c2ba8879020201e44608b8d17262d945a786c127a903ee68c864f0b8102862a983b900f2150c75c8c3f0aea03ec5ce8bad16ee2f645c583650b420b7410f86c90c52242441c8f6f002228744b2898303ee156436f810116c20f546d084251b0218cc1d680a1046e16fc488455980f22eb45e882c9a566365a07dc579077203ec2ac85530aea150c61f8eb900f223045378b8d172a2de42d0810126660b7448687e10d9218a48b08b4f07a620e44968f6f147a25947a2874d0612068c4c189f303f20b2402440fb81f615e64608b6481f73c142a985750a8630fc75c8079084e0afc8b488c114de2e345ca8b9316f22d3c2d085450fc21c847b789d712ca45e47088db903f23d1433b867901f515d62da85718b2216ec22a455f850217e43bf95050a6915762da8d188ab3040415f45539e722eea2a1d0a1077114e609685d70c1d14de2c885bb0be11486405874f0d321e642698de48a331b0c602413187fe0ba467a81311e790c0e6ad8cd313320c0c63c450f8b42008227fc5d70029054643d815089e716842698fd889db27c41da84e39d6a12f628884bb8b7616d41bac5910c2504c6a5780e120cd01e603c8131029a12141ba413180f237141dc407980f204c4333848501160dd6238814880f304c403c81d1890a052203cc079026206941b884851e0a0dd416790a122d230fc1ca84b91332167c0e844b9943a365c5d841d1826212141ba81d1072a01e433388910f0606941b885e3098a1cb442d8bb118822eca1bac131090a11c2098c3b90cce022c1dc8375026205221bac4b906ea0ee225cc72d00f20ee485088c116c2105c5ec8b8b1a1e0c441ea89c517a2199c3c18bbb1fd6)) (q (ReplayFast.packedGroup 6 0x5b450e8a23106e16842d18d5b066627c44548c390b6a16ec6dc8e1111ea11f429d80291f3e0d8a0a8c011032e430425b83810b42030c0dd839b120a24d46178ce90dda09f43c1930281ab015403c888301aa2a4c5d68bdf17a22f645bb87330f0a054415f8b611b2e0b5450e8d5b066627c414b8db90a323844095830b047e20bc2d084e2847f334c31485c90287050c328415196ee2eb40cb80a90b422e2c16e8629143a3d546cb40d5917e4f14782817b00aa01e45438ba717962dc45e9887702a20afc5ad8d9705aa28745118f3301aa356c19989f121ba22a461c81c90b42168c6dc881b08fa14ec2c185b50b760d8c1ee857c82a32dc403c8ba7032e02a42d08b8502a22874a848d9684732e945a88a1f25a5035606a8bca815300440548bf4843f36146cb420f97be004450e8a1b1ab615148008b8b16920e1c66341ed917e2ed20cbc0110b6a25220b6c011174e2d6c5e9816d0c7e03541cd838716523414631416d80221b0c06a839b05ae0e1c5c28d0501262d0c1fc8a1d038e226c6ad9476827f261c00841318f061ba46e7889a81df16845cf40d590ee1b0c0b686e6818320d416a86eb09a22d42054c66d0022261c0988d0080f301e433380551fd6214c05486070b56176c2a582d10d661a14652855a8153181c7f585ab0cce004498184b701ba0d4c6bc40798022307433380550b56181c2ed84c50022358c04582bf015205ec03c40a98022199c5fa9169057e16ac30385db098a3fac0618bcb02f6216c50e8d5b066647c42be878325b1022e3338949002101e645f8cbd052d01565da88bf1775009e008866717ea358c2c48623183a3be41428e4308ea194c743401186fa004402a81a501aa009c09f820905aa01c40a6823d10fa02a4045863f1a6a0f4c3dd807903d216841228a0f0e6a087c0608196804f03bc0134167a8fa1d92077c01100e201e406a81e90b4209140548055034a283c999859d0e6a0f4c16b81490d0e349423181af02ea16041b780d10d7218fc8264027815201540088071141e4ccc6be802701aa082412280110152283c39a842126660f4c038842b00aa069416a82bf040601e40f485a1047a1b2448286330e9a27d406984ae81ab02a40088055034a01c403c837101de053469a808b0f760f4c31f813f01aa2d945c68b9505aa168443e86c9134a404441c8b37098a25bc3a48e6081ab03bc06a813f859e004206ac0a9002203bc045863f0f7634d40a68055034a0dc403880d50b4204fc0b38b6f19ea21f436489a50502404459984c51fcd059e0088055034a0dc40b3920e832f168443e86c9202220e4262896f26821c320b3c0ef027e035400880710b4202a4045863f1a6a0f4c3dd8055034a0ccc6fc81bb141e10ac01f413f80aa42848b440d5815200440778d3501160f4c0a68055034a0dc436f8079174a4bec5b38a0f19ea104c12e93ff241e0b54038887d14e60ccc4be8f150c520c2c6fc83ad26ea16a411d8239022a274440d84a7121624e42a4854d01aa08fc0e640ed91a603b2077c055002206941b880a900e201e40778b8d172e168450793330e4e10ac5bc83d310b60b5c50e89990c52334c1999061172a06ec09f40ef8022059c02a81a506e202a40388a0f26661edc1e9841301de16844658bd30d9218cc0b6c0d11651059e02a8011034a02a40388a0f266610ac1e98d7d01de232c5b8816717a6009e3d886d3004e22441f887fb04ee10920b3c5a10d924824594413f8f62083c44884c50cdd03be03c8f8a81db244440580ef04bd02a6008813f031202a416787b702f60edc00887b7007201c403c81e90b4201540d28c45035d02a6008807100f204fc0f485a1031209141278055034a082415f82d501521d5c0a6851f040605ec39a842b091e1b04484892d08420f544eb896512fe0c2c71883ad09ee032c80e89fb12a21e62054c01100aa069409f820905aa0afc038807903d216840c48245049e00e411e83b710fa059c2fe83b5121224144b9896513ea0e4427b829306ca213c3438d25137210a420f87d5236236ac3b18197015203b434e4167802201c409f823d10fa0edc01c8055034a082416a82bf00f207a42d08189048a093c1da8909126a24144b989b712ca24dc4fa8391065613cc23682930b061a6447e874f03da059c076816d066e189c0fb869c852707241f28df8827f004402a81a506e204fc167817b05260df442d4293802201540d2813f0f6e12cc20982d71e0a0b3c61f807100f228744cc85a11f1504fe09f85fd00220a4c213884f0d0e34941f389d50852458c1a14427827e0d9603c8294852717f400890a123b211c209fc055002206941b88071113a01e4149814d02f6216c50e8a231872147c8b4842b027e213c69289b910221f541b289990b3e16847238af717450d963608364827f05ec42d94c9027d0ffe7398f4116f50a4e02a8011034a0dc403880791e0a0a4c42786871a4a26e420f87d507fe45a461f84270b42010a213cf0516ce2e8c390924b1446305c1d243ff80220a4c692841f13721a1c4278f0500aa06941b8807100f210648ab817b0ace162c42d8a1d1446286c6ad8cd3066630e46038921074a16841958195133221f45ca8bd316de2f242bd83390fbe14840758b26874b2e945b3887d0b890a4e7828055002206941b88071113a01e4a6482932142) (ReplayFast.packedGroup 6 0x40415f814917762da45a990a1009a307c16a8c3f29924e3402140ab8056012c167801f1775010e7828042809700ac85081070056040415f801f072a04fc0258c3f22d229dc5d88b6917662df47a88b53164210d439c885b143a286c1998999198a301c6d691391e12433c05581311e2e0cbc1304131815625f46ad8011183e2e7c6dc88a90b460f6a083c107009604fc015801f002202a45cf80ef271a1cb47828131187e0e1c53b8bb117662df409c8ffd16a504e62a2819719d6275c7af40a981520042098c011070e0fe42218cb4820f004460f802a809700ac008804b02a500ae0148149003f007c0498107005600443a48a0b0f76055c6bf410793fa0042060cf05049e06240e181e90442018c11e81af078a1c8c7558c4510ee03448b589d713be16942d184eb18fa317c6748dc10eca1d8c7a781a10a820e2a015c011003e307c00f801101260e4c09f802b1e0a017c5b08bd1175a0954597872d02a200841bb80d11b2e16d42d28a1d1ab60ccc09c93631135024e01d801080bf017c380402b8182063c01585b5012500ae060818f00220e1c429801f027e054c3968f05008e0e4c166802b16a2287c5d18ba504be2dec6cb82d7143a288c1ff8d5b066630e42cf8d8d1b82139c0f785f1045228540dd86ef026231da015c011059a0e1c06a81530726065416984bf005600541c78599020e0cfc0ba86b8805700441c382d302ee168443c81530e5a3c1402382cd041a1f54015816908820b5c17282e316ae298c26884170f1e1e4411c89e51ab6334c2e186450b8d08e62d08d8d1b8213a40f7881b0452160c0dd86451a8905de00883f90cb900ae2d08011070e054c3968f0510b6288c50d8c3900562f245ab8dc10a8a07bc3788b808057054c42d8a23187228746ad85a100220b340bb802a832f216c50d85a10a8a154a015c02b16b106562d088790e5a3c141c989991212279450e89d710b605a40bb8b25255e2d5a0bbcc791b8206ec0f7928082d328345ac40c1803e004409f81530e5a3c141c98575057e21e442d8a1d1436356c6698cc5180e24840bb85a102d226643c189dd018208e20bbc879057e227450f8ba52ab22d9c58f8b7b22d23c5c19b832f070505a666980110b4226644ee9169287e18fc6e8415780220b343538fa920f20ab42cd8475275a49ca0a9c01102d208f20a8cb61175a09542878b2e81f7316c00a40d58322113424f40a98c461f0c61086091a6d01ce370849c80571344015401f802201cc60e801f0052017600891b3031210241e18701032e21e4040823d007202a439a81e9049e0e4c20b401f8022307400889870052017c380823d10ee00e40c480110386080c03981e9003e0e1c663873505ae017200fc02900e607a40bd805f0e0208f443b83b7010200e40c481c30406093c15f820905aa13b44b989e50fbe0e8c3ee81af219e15d42d08167125a416490489f30996098c2368eb50706256400f91788127164422a405d9b2601744eb84bb18be536a039c60702a1017e00881c300e2307409f82b5090a062401c823d041207a416a805c80530044014889d00e202dc4a48c870c7e1e0c02f8c1d050646cc07d866719ea10ac78284b70826097403994c91a0a0a5476e8093143a356c66989990de60b7417282e316da2d9c03a8b1880e7004405b84090052321c4a48cf504fe452460e8283096e19b442786871abe2bfc03985fa81672ecc901945a80bf004405b8153190e0e34045805f016601b202fc011005202dc4a48c87071a017c2288453002a1124204939d0822055c4218fff29a238647638def115d02de0088c1d005200440d2889d02ee076406a81951e0a02dc61f82b508260b5c14994c9052a266450e8092852700a40d281950022035405b841305ae05dc15a8c3f1e0a07644248ef90cce0f4c23a8561052628741ca8092832b00440148e0701a905de008802901aa2144a1582b5101a51cc7388eac81ab00a40d28071057e03545e58b7105aa05ec360813f17a621f40bb8ba708b616845f740d5802200a40bb80d50bfa0a54692884f0d0e114c6af91d681ab00a409f8f0502f60afc00881a500e2227442d8a1d1ab6334c14b94c901aa0cac0ca899910fa2eca06acd5b01aa45a41ff4297943a04fc00881a500e234944278687083e11246af83a522d230fc6d74177857e00a400881a51092358c198817b1e0a45a461f8ef90cce0f4c23a85610526287442d85fd02ee1792149c33313320c2c2cf8fca850b436c2a8428189b2049213ec3772029092e369824b0a62186213bc0110886432212fcb1f06ee2d4211fc0c308d508e65b38b6d16962c64068904282db1644309860f1f364ed203ccf9b0c2500a60b6802900f2083e9598bac80f300a42fe8ca300f1063e4298011070e023c22584bf1d5a2afc0c78843108a17bc77741ed9bae100a0b6c02902da22fc22d416d805217f40f681518b5601e206ac239174501e633394e7002100a60088c1d005101560b088f31ff100a6008898700aa01e406a8029175a2f7c5e88bd90d862b6c0a88b611b0a365c50e820f13e220bc2d084bd21c105463c286c3175a2a4c0088409032e02a425b838110fa16845c581bb0a32275c4ef890919d20b94a8d8645085d00a601488bf179500a645f80d500aa01e45438ba717a621dc361817b278a05445ad894b1b2e))) (q (q (ReplayFast.packedGroup 6 0x40430380c113ca28f41af93831c3e139c42981ef0e7e023c15e82c503021cf427c40c18022029c5eb8b47151e42ac6ad833313121e3c01e8b2d0182049e5118482818300444c48f8f060e30e41af84a5018104060088bb8814f00445eb8be5168e2a3c0538a1d09062cb2053c2d70d82356c1998ef513123e3c51d8e31061a12a43c783dd014e1b140d3885881a7005c0088bd7143a286c4cc854505aa0752065c08f0e7d03060088a8f08de12d44af8b2d008a3b541358fe480df01bc00a40b9a8fe023a01bc193004900a61628014804f004400b8027006e07c40c481c303d2080c3cb82b702f601c436085a10c8600a415f839d025a038c11387348053005c00881f103d201c432185a10d82080c3cb81c3026a00a410482d5126a2414496905919d230bc5198d33111a04ac1ef909d085a11246928294805300440f880710c86080c3cb839d025a038c39a83df0052034c09740378022009c01b931d175500de0088027062e00440138037179e01764628bca806f004405c80710b4206940138037057e0ddc3db80e31e0a4b84060864300b90306008803701720c6c0d240378022005c01380b900e216840d280370c86231436080c116e20b544848bb5145a1a1c4278695211e4b8475b40c18022005c0d2839d01c64b8424a852d274900de00b801100e21b0401b93d516e900de00b80110d8201c42d0839d01c62e2416b8037165902e600882f7004f0e4c013409380220a2a045c3c9274220fc05c85068053005c18589131119009e008802703121b040f481c304421c8c098808b0e0200a41ab82bf0126167c2d0814910a606bc1b9836f04b2091406082cd01aa3ecc60480cb0f5e1eb41578d8f22f9032e42985bb104e0ebc07983ce8127005c182408b802207c4038814d0b42190c01c81b48053004439186c103e2093c4048701005216942d181270116070442c80930392040432586c481270fbc3268cd681173cbc63c4029802e1c8c360808b299a024c4849059005226744f2864b13ae1e8406590af18f2070402c41318e461b040f4813902621c040a6812c827320dc17e82ff19bd04c600887230d8207a441b82d5041207c40988cdd1de6337c12c8783007206ec45e805f048904c609381e8825f005c03885a10d82032c7fb89fa825b004416b8672824f03440d7411382260912091c01711b904062d288f50a16160c2e78cdb28dd024e1f7864d01a64132013c09316a22e8c739872101f62eb40a6825f072600445d584e51746216c3188a1d118e2ce4002802680b301642c189b51036164c26484e90a0903ee00888b91755024e04981a500e21684396814d0202190c63184e51e0a03ec03881a50202190c2d0872d18c62c82080c01100e21684a47812281f7106402ec017164e017458d40938022024c05bcbcf015722e45e840a9824e3234097409381021cb404986c1117209542ff80a9143a087a054c5ff1ab6334c045946f1b2a31e42d187a1110a070429d85ce812700443968be5291e17fc1d380110d8217fc50e8d5b0666022c75f8d9503922cb400885a1151e0344535953b0a9e050a045c01706050206008834680e722e45b0405f859a0e1c06a92811812080407d405d87be15149d24029802e404a013cb7b143e2e32012c3f700e5007e096843f20d603e200bc0170023004460e801f01160094013805d003d009e080801e804b007c0808028803f004400f80250cce358c5fa8c3f015209640e1818904ea1cd40e382d70126080c01390010e6e275c4f08cc518be25bc0a4805f1fd202043ec80c318ca186c18783a1114902a60128011183e02da049cc1f002100960088987004a00a40c481e90386007c68283b70126017c0a440938052080c00f8259047a40044eb8c5f007221dc04087d918ca144411a80930b4212ec0a44093803e096480089d70e6e39242a282d3041209dc39a40258022261c01240518b32363a025c31d093900960128189076e012c0388050809708f401c81e90386168443e804b00a3054c380404b803e096416780ab04110096054801f004a01440258b4901262cea028c02517a2024c5d8404b804a0144098804b17b2024c5d9404b85aa007c0ec887d00962eb40498b9e8263007c02881d9027204c417c8b6e827300445d6951d16cd04c639d80510ab2180c58c82cf165d01460d28b60806f180c06886e680571b8400a81910935009643c801f03da009459f8b4114be2cc459c8b150d86168430180d10dce0b5c2a94025803e07b4850802517922e945ac8b83164e1cec30181c705ae216c64888e8804b428400f81ed10f2009458f8b17164a2c6c16b804a804b428400f81ed10f200945ab8ba31702168430182d700990096404873b003e07b41c986e3143a288c6ad8cd30666267c01b802500562d442d08db909a201142b480510b9500ae39d86e3143a356c01b8a23060e0ccc361801108de071c09886ef1b5a133c01541318e761b8c50e8d5b006e288c18383330d8600442378883038e1bbc37685291daa133c264828d057600f425a895e820f10cc21889e312b6520446940ab8e4a3922026d0ab1e0a2fba025c5a1038e1cec3618da90ab1010e364872f134a216c2d485a71446286c61c8cc51fa61c4c955825b11a62a9c4708c2680571bfc02289611fc9007e0088c1d0056007c008804b0156) (ReplayFast.packedGroup 6 0x59e00b8166807f005c01f4159802e0562184c017082d062e00b818a860b005c2b84303802e0c520b5c01702d508ae00b83b0802300441154301802e0cd217fc0110c21038e00880e2811b0044046400f802e003a17ec01723510be600b8a388467005c11942f780223d1a16dc0170d8d0b4e008835e853b004414e42d180222c2a0b7c01702dd0b3e008839c8583005c78a42bb802e3dba15bc01108b10ad6008948c855f004431542a3802e533214bc011291d0a4e0088dfc851b00442b74269802e09a2145c0111d7d0a2600883ba8507005c160427f802210b213dc011083909de008831684eb00449a6426b80220bda12fc017054508e60089382844f0044970421f802e273a106c0110b6d080600b908a83f7005c86e41f1802e40920f6c01720b1076600b892c83ab005c48441c9802e26620d3c011151d068e00b8620832f005c3b3419580222f5a0c7c017114905de0088b7482eb00440f8416d80222e6a0b4c01116bd055e0088b2c82a700445d5412f80222f72095c01117c9046600b8c64819300443e840b780222f3a05ac0170ec902b600b87628137005c446407980222d1a030c011171101763d08750800700440018bcf00ba00440018bcf029e000c5d8803b0022000c05b403d8b5e181c06085bb0d6e1acc0c98599194a13c482a85e4806702a41e588df0dc217b429883ea801317b41f540038022000c18b8003004e00240d28721007a00cc030884f0d0e16ac303894320a634bc84780e709ce01e44b989e5084623640f787d5118a442c45a8b71083e3a4a03cc005118a2e12019c011007a0024001872100c2213c3438695211e10b446280331685018601e8003271500f600880090006009c3908101109e1a1c2d586950c0e250c39f92e11616139c71c84c50bc22b1c8114003804e0024001803d090a486202fc45f0b32272201ec0110006002401381a51736040442786870c0e250c20c873f01ce2e2416b83d5007a25cc5f8808c807b181c2d583330616030c8038fe8800700240d28003007600f450e83951b2d00f60a684e510121b0439080711ab624845d9812f1641000e0088009004e06943608721000604ac008814d17ae2a3c0388a231436034c61c8c07106e16a42d3825b1772250c20c809b01ce2e245ba8e93016a0cea001c011001205345eb8027034a1c845a3911d0006279450e8d970bfa2ee442786871286106439f80e71712139c31d8f2716ea1f5413d400380222d1c0a68bd7151e11bc40486c10e4201c444e85bd1ab60ccc4c48e110f1e296401e92af119a000c5dc8a45148e29244a1841910361a6425a890101ce2e2408c80c9015900f60088bd7151e01c450d80d3106e0c2401e83dd11f6191a004c01105ee0044145802702a60024027c0a7177500260a98b61009e0184004802702722a4c36087211ab60ccc0028b8b165e2eec6518607027e4abc6df86051446286c4cf805f075201e202fcb2f1d0a30f416a81bb00be2dda03cc0170d822024362807920ae266416d84b500b213242748517120501e641b807882a722e40044151870e363c8db84988287209c605859b04a24844475413f8c0e3234334819307ee02e435b4079920207046ed404f8012009c45c8311009e01e400488b917b22d842728f0502722a4c4048b2f025f005c3908d5b18ee07044f8846d1c2228bc6df8605255e04bc51182db0602267c02c8649111904be1998f311d0a191a065c60710a60bbc25f80ca809f4b7c004c01100c22d7c5f282f70516013c7458011004e040405386c10e4200243f682991c3e139c0fc814116e9029e2d580798b5e16ec03c80c0801300445af812f027e004408087210d8242bc3ab88bf16be00240a188e7144e04aa004c721041a387c0f780a70011050e0088d5b004e040439086c1215e1d5c45f8b5f041a1f544508143084607bc004811b16ea0b548678b2c8237009c166838702824a047cd81bb145629f463b4009802e1f6c08d894100123c5416a81fa82870044273871102824b3c5ba41418c0e214c39f808f23024a9208dc011002e0ccc6ad86c10e422a3c39587db13fe12d44cc91f3120207043d28c76809f00445af804f1872288c096404f80222f5c5f2934d05161c845af8061004e0d7c27381010182046c027813f947e34fc095411b8022181c1448d4f011e3c645ba404f8e42013c09740c18c0e16bc2dd853710a605b2027ce1f03de029c12d804e814f005c0088679114a107c21c843d17122dd417788531ad5013e00880171ab6384419986c1151e1f6c40584e9096a2664480804f221a068c3c781410d31018601380a700c2030445c811b027328749578b2e8237004400b88b91692071c14582f71ab60ccc4cb800513123e4c7c78b8b0f062214443879f02720c246f0883705b20b6c08d8c3d165d04e62c485af0a7204c60c180299812208c41285990051030603980a680c3029c03988b917b22d240308c2f1446120c59740a78022009c5af911d17ca0bdc14588c1117e029c0608101025e004430385ab17122d1c5478d5b066626247c787830a9a00f416a8b750c4a302433884e1030646aa060c0110eae2d1c060812f943a04b6008812ba55e2cb2060c011151e356c19989891f1e3cd4718854d07ba2882053c011002e2f9445f88c105160bdc88e8b5f2156009c9a680a71712)) (q (ReplayFast.packedGroup 6 0x6ec06181770c021f1c42980db108d03c68e282cb0cd21f2c025867d1056209474f8fa90d5e1a848a384f1055a011c0d4849f298208b4105407380e622e4037407d81a2055a02ac05503022eea02ac09301020154095806f9716001409c405588de002400188b9034e018416b872d00de054c2d0810f0bfe080450e8a250d92334c1998d4d032a0cac025874900f2055c0688021008a1554266805504f901be39682d7034e16ac3038fe90bb60bcc66180c309b614d400a8063058a09d40ca804702ae4abc3028a1d1446010c1998c3900f20c346e087492ab5018e00a86d30f524fe201ec8b900c100962dc83f708760d2a004c093007a002438081c301e2000c03783c5004a09640a4806f00c608f40f485bb0b220e4c0d7873101a2011403e891b13ca042c4bc8dc101ce08240f782ef0886214c1aa407d81a21b24669833313e209a405682350a22184c31f85b901f217243e58c29106e23ba004c0f1007a000c0048b61012601bc0128b490e5e01bc5ec8a9302562eb44048393165e043c0688045143a288c5128333133e30e46a68f992556096c4d1810b02c215ac40587db09d223e425a8f30801307040498009030101be36987a901520d3c370806f189e30242cb85390b66092c07c400981e200f400185bb0b2203ec0048393004a22e40ca815700f24abc022872f1446289461c8d4d0472363413e885300f900962f38749004a48442dc87cb076500262c885bb0da61ea4054800928d216cc30740f1807a03c45b08b8b175a1c040958005143a043e39685ff10b503c601e8165012603c40a441098e920b3406a804a81e305d40e18735000a28f41ef82d703d203c411e8063078a1b24084818f035e0344185896b12ca27d465080b5015a05bc1c4410982ea0f7c16b824f086e10e40d780d1061618cc4b5896512d2168c2d289f5194228cc18080b5015a026c289823b0c9a0f6a078c1e90b2216ec00181c30e6a05d400289e512360f7c16b824f0dbe20243ab86d30f520e4c0e381af01a20c2c4b2896d12d232846748a3304be4a2c08882350c1e1dec31f80f90faa41342e7809b04ba20cc2d184cd15661e8c09d89f9021e042448782830a061f7407841c78f5205d400289e507be0b5c21b88a1086a10e410480f3035e18fc2dc80d105e2413412c88330b46169439890af001905960b28181917204020b2c0930382000c0c0803d1172069c0a9806104ea0654364872d0bfe0b5c42d8a1d1446286c51283331dea30e46628d4d0b46169438a90af03de071c03c83490872055c0c781651345071e3a482cd008e055c477822c830306040e0c8b902d103ce42985910b760a9c3098f9b0a6617ec07a949901e50606001846f0b2216ec01e88b9034e054c030872d0bfe216c50e8a2314362894199899f180e35347a2818100f23cd4020817710a6055c4d1804504fa039c0b085fb031a139c4988faf099a1a620c0c7490f521b4c70d8fba807b024c01e8149007a040401e92de804b0b342f392110d061f2c0c9843b004902be21d8d8f093d012e3d4802880131644054804b07ee48441a6852b0fea0022025c591015e012c16285ec815f1644054804b049216b42f68af50dc21fd486f406f8152313c3bd8779069a0ebc128853107ee01ba025c0a907d614cc29882f5015d000e001804b03a2009a064ca2d0135012e02580030e46062202ecbff1001012e0258092809b2644575404b80061c0413581c3031205d4013804b007208f41e2804d04b2071c99789d713c231f462f896f1b8236344bc8269190207bc2738209046a1cd40a484430c0e214c39f808f057a0604076404d80060524001870100960f1411e803903121b041358315038605d4127802700ba1cd40d780cb04120b54064863f238a097402689f3146611b413480ad013614541f7858312a241a4638843d044501364b48e850099022e13c83f514c21a8c04540c9804e181c66186e1004e181c00181c30196082416a85ab059a08f40c481750382023c34482430d7a07e40c981eb045626bc064422b84f24da411583cc83d707ac01342438b363eaa0fcc6070196070404786bd02f206c40fc80ec8457006c17a41f9859a0f4c2489281037638f487f41c199861adc35981930322166c00a921100da090c04540cb8196110c0e084ef283107ae1a9921081db0f347d28fe880bb000c0ba81c3000a27946c684e71b8207bc51e897305ae0624360824f04b613a40a88209086a01743ee8a03045619e40764151804e181c1668853070e011c39f9281011e1a142258fa702a207aa025c0030e0209ac0e1802703f2052430383170e6a04fc0c1802903221a24223804b0d6d0c5e30385ab04b20624360817505ae0f7c6098a3104121e0c312813083f3000c0a4826b059a009c30381f9027e08bc3708143181247e40258396845f02243f98c0a83f3000c1358701062a070c0c48175049e1cd41178209035e01760028973227207e436089e5215e0b5c86783831016169c26481d503da2594742805c845f000c0ba81c3000a279401386070b560b340c486c102820e1c31284e718121c5c0f79281023606ec11789e0862b000c0a48311807a009a187c4431bed012e8e282cb07ea012a0e0c2ef10a6442425f9562809b276c6df86ed0dd61b140e084c9120212d40ec4017802e0132021c0170085) (ReplayFast.packedGroup 6 0x9ac008827f0097008c5da40319c0e038a013c5331e0d008e2248d24801b14e41538014800b16441394003800600140d2800d06e2044a006c0050006547415f4005804600140a440098a8a0322002c0230e02024c0e18003057e0d5c0d7837304b20b3406a80050e9204242f38009001a011c1c981e905863a64068808f002a01b4028859901f25182002c1c300060afc0d7837304b205d4013818901961104002872313ca00c411e8d8d1b82139c0f781508063000c15f8357038606bc1b98259004e062439186c102ea032c220800513ca42bc1ef82d706220b3406a824f18120504273829911b2108c45081ef0236275c65081d504be4a2c0d088ce8047020400183771b0a22e40ab400d8e923b84270400983fe3c72001c0030292002442780710006185c01183930019000e01881010062000c90c403180120694001803102da106403083d5029a065403886c90046054c2d0807d0c6500c600484190006069403880230726231c5c68b790dea2c72011c4850011000e0188149006204040188023001206940a6807100062ecc1ca872d10b628946a680011436301c5118c39143a2da45908b3b04b60b546a781f5134a2b840228f170a5216a47c881bd0129000e00180310012069402585e70e92112430b8271242220fc05188a70189012e5be80111641010e0db88b5002a1f540ae8360806300ec0044023aa3a0022010c0bd0c0e010a008c00526c900360ba8735038606bc37a81e88013024c010814900421c040e18175001a00240018809004607a432181af0726034484e89b7137a270463e8995060e267c49180510da61ea427d804b011e05740c88271088e04e435c825900221cc4022810b01ce0614088811f041a07c4922806d0cee1444ab4803121aa139c261812880a305d484e89b718be1684127823d00720f14364812303aa02b41f683ef05b204f2025c9950b42093c0ba86d30f52012c0378c090e92159c02e832d026e1de412c83f719ce144429789a30412491404f815f05aa087a011c0030012003401087010386093c0ba85ab0c0e036c1488023047a00e41e286c900aa18fc33491c501e21f2c02882cb0e3a018c351807313ca0d743898087041101ce12e86c9145e0ccc4f8809b04d202b41f782350a2a146c14386c5096a06ec3818f1b0619015630385ab0522036c66185db002a1b8426d82c5006e369407640218042024a01ec08510a603d422b8b0e8047181c2d587a91812008c33884a3212a0a9406c40238da60472010c02100462eea018c031008a07cc1478718804700845b0812b001a0024396802301b600f2011c02100060024006872d16c204ac011803d975a190c2d08c63165d008e3968b610b56181c01e802305222d2433491c500aa1f2c1658bd90d922cbc03192af0d461abc511902118721f54389857309ce06a45bb4021838200840c040518bce1f2c03681df04250086237800d0012000c36f805102ba09c406d88b902ae069c03c8153255e034439685a1143a289463180210666353432284c71f3201cc4d14139888e06442cd91f9242204dc24d94690415036e34481910c0e1ff435b91ad1cd90146237800d0012000c36f88b9034e1cb402881530b42043c2ff8a1d14462894669833318723534195804702ae034401084c701b601e44d180451f3209f40b08073831a01cc25a893281b71d24166804b032a18a46e082d503de05dc1c3823080a31cb465182f7007a0a440118051238a0654165815700c64abc3518a23187208e46c6808789ce06a2037cc09002a1b8416280370f96050a031c4a1093a110c10540239946181c1488cc305e6543400a86e105ea13c41628499006e408c011820a80a3181c36987a90172012c02a8c0909f61acc4108c0a807b328c30382910e9203c466182f32a1a1b8417a8fa507950036049803d0e6a070c0068009000605240ba800512e60b5c028868903221c0404285ab0c0e18943fe86b7041219a48e28f0b0596018c12c403d807a024a021c0870d12189407a8342807b00f4095806f16c100f60e0800d08de057400480030dbe00f416b80431172069c0a985a10e5a043c2ff8201143a1b34669832b02ae01ce0878a251a9a287419980d1004223a418584cd04da1a6437f8931127e06344d181cc8087064404288b902020bdc65186890ffa189435b81770cd24714165804300c71f2c3a485570da63ea2021c079008247240ab400d80861cd4049800903860034028c1e902ea06bc1c986f4801b05240018009038605d40028a3d13ca0f7c16b870100a218fc078871d0e92096402a823d00720f1436492ab04b636344f7809b09d2063c519843903b216a400640558cd21f2c8e286d3181240842cc93ed0029014630385ab02ea0f7c16b8fe90bb60bcc66180c309b614d4185806312d625944b4823d00720f144fa8a330d92151405686150135010e004800300aa18fc039816900c20b5c39680930202010c0a985a1021e17fc1008a1d0d961b343648cd3066606542e385c90f5230242668d7f0a763cd403c40438006002402a8073025605a404991c50cd21f2c03082d7034e03c43a4807901b60f4c0ab92af0c0a286c603804102ee014413a8043032901461658c09063a4084028849c81b71d2403c86070b56018416b812b02ae4abc50e8a1b0666301c718830b0082)))) (q (q (q (ReplayFast.packedGroup 6 0x288c50d8d5b1872301ca8e809701ea03f48f884c50026158a082c3e30135004e001951d1cf2213c343860701e634bc81985e103ca004a07ad51d1cf242ac6ad892113e205347828071083e03cc5d88b6917660e5463b82dd08da005c23f89e30b522cec0df88d281e71a1c3038afb1b9a34ba04bd51d1cf22d8c59a857303ea1f5438b84e7012e107c00994c30c0e4d7a04bcafb16f901063968011012e010442d409780060e342fe8e7920660e54023808100fa1a1c829836d27320c82020c00300225474166838d029a3c142728a1d1436356c603804101ea39e40238105238a03cc16e8ee9067207bc07392811286025c5d8410580060e3420293e527ce06cca5140f5800600440a684e51e0a010450e8d5b124227c44be8a2f2a3a01c420f876b07a6026c31f8e7900fa03cc16e843303920b042d4861517622ecc0cb8c7708da066c23940f388ee40d49dd40418006288c61c8a1d1ab60b341c68b811cf231dc02381bb045207bc38b84e716fa1a1c3038d2e802300440494027856609bc10d401184d6000c013812b00c200441b4807901e6054c0208027002203cc016810081e7009c00880e981a20402020c1770082239c513810e804f009c13540c9800634c406192b32139009e001802711722e2c008836901922eb432180e916922ddc0fa82dd175a168408785ff143a269466981c917b2171c35f87a9098a1c2c0dd8529165d03a645c80c9002200b45dd40c991720044050c0d11775009e135800311722e2c008836901422ddc0138bad169207d416e872f10122a4c237810f0bfe288c50d8307133e30e46038c2d227a10c42198b2f0a520a6c074804504ce256c1ad85770ada1432013c0d1035a009a050c8b9002203cc06c8bba804f000c2d78027020a1f2c064801d0c5e076c36b82ed09b635c4639924305960a1c12080a10b3200542eb91848143408405086b28193000c2c485af020a03d43e580c90bc61a6c08340c98006136c26c87030191041e00185af0b121c2c2f1887500fe166c2939046820b000c2d785890326101c06e815b0bc60bac14040f580061f2c846867d10861b5c34d84df0bc61bf46394027800616bc2c486d31d460a9c24084f5004d01a6001838100d2064c2dc91950876363a079c00302c60e0417385891dbe16bc3e58a1109b618bc2b2840d0bc503c600187a9248601b40f182cb1c5a50749838aff26fa1374258808f21b64dec41f8ec50bf633c4604402d80060da417388530702546401691b1078e211a076c60f0a66049206cc00306d216ec429838102c600b489395190aa2078c07c946114224574293840081a7000c00e81db05d60bb49cb80e10c1d01ae001806b0b221b4c29593f9237617b400e862f1aaa184a068c0030b56181c819909500d6284420281e30f960b2c300828705da48cc9bd810510ea023c2ec8cc30f721ada065c8db00050326176807f26f50046008810100224b7a060c85b143a13448b6409f87c2026a03bc5830c9a01d2008c011013e01dc03080b702a60304062cd970c06055a060c00902ee0b7405b86c102a604ac0d38a1d1436356c0e48c07227207dc47a893905163654137919280ef004445c8bad17a20b2400488b91716027c5bb82dd17a21c843608a9300222eb41358a1d1436356c0e48c0700ee3ba40fb88f51272365463c87a1232501de5118c39133e2f443608bad143a07ec6ad872115262024219843104aa0d84757919900ed02460df87cf0122424204fc011013e018409580b702a61c84049826b117e055c301885b143a356c060829723e103065118c39133e28746698d5b1436055c05b86c10256069c05585a109e60b6c0e482e5055e0a2c85780cf04de0162055c0090f06055c05b86c10256069c14b828b04de025413a82d3032a387c274878f03320a0c49c89b12122072a04ac0030702025204fc09301560044396826b11722eb45498b8b165e180c42d8a1d1436356c66980c916923e4c060809f0189032616680a3018b09548f840c18c061684321909d05b6031c03a40a38006058c1c080d50f065554272409f80060e043c184e5012b106c07940738606160a008c0730022018409580b700f202540bb804111ce289c6cb860502ad0256049808704d5004603990ab012609ac46388b9118a00445c58b49165e021c2418b7705ba2f443608b49152628745118a1b1ab60b040e483071872301c7c985a9081615cc6168577008a041a043c0030b56181c8198625010e363c2258685198649240dc866503ae4be2043c00302c60e0442985ab0c0e40cc14f919500d60d4c0dc81b1011d01ce00186070b5640cc0408073012609ac1c682cd00fa4ce494082a908f2023c28482248103000c0ee81d3238a119203ec003059a0e3430385ab294a1dac641859b0cca0d4c18f81911986209c8a3928080e7024c031c0030c0e16ac312885305ce12fc041808f002a19942ca86b2802316ac30385af0bb609ac6618ca50181002617d8003800609dc008806300120522037c3f51d1d002603880030022070c0ba80230d2a1cd41a8823d07be1b2424281e90b42190c0044063800609aa02ac2bd011d01460b980f6802300440808003002204bc393826b0d2a09ec3648051025a05a2028c687109e01c40b480031446034c61c85a10526054c27390828023000c15b88c51652) (ReplayFast.packedGroup 6 0x186009806116d2545c00040618076009a009c003004e00041ab82e7124a018c255800300c6009ca8e807100020d5c067829500ee069c03080b702a604bc36082cf04f6004c11382d102b2279203bc00300c6009c03880cf01de0a54173951d02f608440f79473089e09fc46282cf230e09ec5438bcb174e2ca41138f050faa4bf432189e51d06134c03b40cf8012000c01382e72a3a018c428800106ae113c88b9473124a01c431c8acf012e46c492a86370bfa033c0d38061016e054c0ca82d10611033e0048003004e0b9ca39892510a200041ab844f222e46c431b85fd012e2b3c92a86392a3a018c03880530faa09fc462827b150e2f2c1848ba680c7018c0808063004e54749c540ab96520dfc5a1408f8b56181c84a4027804e09aa03ec17706d6055a039c07906fe055a013c093000600041ab807d02ae0dfc1b5807902ee0da405b87210c0a009c0804059981254e2013c00306d204ac05f8153052e0b3406a8163016e1b04173815700c2069c4048853097e023c04b8567004e1684055819504ea0c243c8878f00b223646e084e903de4a040dd828b1a8a275c322807280b3168436089e513d6334c0e483ab055e0b9417180cf00b102ae60488270f06323492381b4804f000c1738853097e025c05f815306d202dc0ab80611012009c057809f136e26f40ca8c7d185e267c0558eaa817f021c08040bd800601a417382c5059602f407c806d0732004424980150a464c3c20040bd8ba613fa03ec07d25bd01de66989f122da072405a84cb05ca0b8c11b881b00ed01f603e8001117202ee9e58b4880fb000405d80bc803b000c16685ab0c0e40cc040807d25024ce489a8479003a06443fe8344817b22e47aa40bb80060da4166800106ae021c051872d072622e45e88bad04aa2cbc36086eb13be33a405785a10c8606d2057c00310a60b9c25f8097011e021c03480af0c7e16cc11f8f4e815f000c03482cd015e02ec291840101c2457469884871a1502ee8518002813f000c20d82a6812f000c429956308f50236324810480bf0954758404380060e34013860f0c260384090852b08d5009e001859703a631ea008c1910bae0e62000c00100220402009c0030422381c01340118002055c00980610022010c13b4051822a19141eb81448087000c097872700e21a541688195090a054c301885b011a288c16e8c3902ee228c1464001802604d4028804300260044396839310b628745128d4d000223145c28b29176a000c5d380710d2a2f4c04f8b71070202ec1084051802604d4009817b0086004402888c5002605ec021801100e22f2c5c28ba708b62dc436085a110b60b7405e4051800601c41c0844f1c0e001c113849907a623145d3845b0c86216c68a809a8087004c09a80030026004402188c50e5a2ca4302885b1446286c5128c39180e353402882e70702113c10889250f6e001c0f780e704f6360c97e81870faa043402980451685015e00186870c0e250c2a585ab20a63f1c0dc8e3f03c610141934051800601440f0838d064a03745da884f0d0e181c7e38e7680a32e145b88b4303ea44f45718bb4808700440098043118a000c6518bb50c0e250c1508fc700a245d40aa4043800605ec1c0844f042224943db8007093e07bc07382271e0a061c4628bcb1652181442d8a1d144628946ad8c391a9a47c438b84fd0219009e0f782d10519004e0088071101205340098061032a1b24021816d00be01e43978157004e025c144810112ee30e40204027808a181439786c9034e054c24185a1143a288c50d8cd313e20c1c4cf8c390316096c02b82370566009c134829b032e1c4428d850d0606470a04bc0210201017e0098043002205340ca806100e2055c02f8749009a05dc16e872d0c0a0234080884f0d0e525405f408d82a6025c42d405f82ae05b40a68195034e01c405b87210202023416e84210c0a216c50e8a23143618a478b8c39180e16a412d805e817b075450d40978b4232aa021c01300220184a8e817705ba055c0a681950d92069c038872d0c0a040442d8687143a288c50d94cb0c523c5c61c8c070b52096c021805f85ba3ba419c80eb04c1004e3968013012e4862009c003012e004c008884f0d0e017c2d586070e7e008481994950f96033484a405f8022025c0a68071213e0e4c42d8a251a9a000450e8a2f19a6286c1de88c70d922e3415a8b1d0b42172405e85c68043017c01040bf800616ac303873f20661f2c12340978e5a025a04fca2f19a6190c2d082fd15461e5404f40978006004c1b4846f00220534404951d012e0e545d9885b1446286c5be83071872301c12d8b2116d2353c2b18b3b086607d402289e68087107c02140bd898e033c181830503fa027a009c013017a1c840a740bd802205340098f05017a0534272839310b628746ad88c7172636545c640bd802602f442d88c70c0a2c7205ec011029a3c140098a231872010490c404d80060ee41f44041909e16ac343860712861cfc0798dd302fe13bc8ba80bf0099004e39680130022010442d803b05290106008814d0026547478280711436010404bc03b002101060778b7d16d20b740ea401380220104855801310b617f41ca80031cf240cca8e884f0d0e250c82981b9080a0b2c8a4878d017a39dc07b938f1541004e02090ab0022053478284e5143a)) (q (ReplayFast.packedGroup 6 0x1ca00cc01700020414039844902b200dc06f813900c601c48a4849d028e006400d813300fe044c8e28a5d00d900de00080730892056409c8063002e01dc0a6807501c2054406781131c16016c45a8089058a31a435480370f964d6203ac073029a00042248159027201c400b8075028e05c43e58019003605740bc825700fe044a03ac06300ee127463482cb1cce016c06780dd1ae101ce135809300e6055c03a81530c0601ec03e885b144630e418381770256005c0008063020a01e411c81f51cca035c14d82b1181608bc04e8c0880f701d4018809280eb024c039801701d209aa039c8b9002e00040498105017609ac050820f10b628746698bad1692018c597807700e6427406480c316ee033c0fa81bb0a5101ce45c80170002024c08280bb04d60284107885b144a353450d8c07144630e41838b49165e2a4c46388c5001a00c45ec8b770d924aac0fa857327221f8c0228529082a13a47eb826712be256c01a8f9115c101be000810500623b72032c155021e0a12027c5ab0c0e04dc04740318002018c3a58154805f035c36980cb02fa025a00bc001002e055c05b802f02a6180c0278065025e09dc018807d1b2e287405b89f1000201dc0318449079208d403787d7023101be000813901c211240318077032a398c037816280cb013c00b80550001013e0278092801b00340398064809f00bc135804f002e09ac03a8195025609d40178153016e01f40628a1d1446356c61c8e1f047207bc01382cd250206ec14e40758002005c05b86c100c604ac017815302ae069c03285a1009e05dc03e80c5143a288c50d81c903f630e460382df005601e4a2f81f50ae6108c450833d01d62a9a015c0d700c6009c015404f8002018c027844302d1019603b80a906320032017c017005e019409788cb02d90196000801700ca008c0804065805e09aa02fc07702b6020c332816e805f005c000802f0126015620c8100805f005c017803b020100be00b802f02ae04ac02a8079017e08e461c812680ab000403b80270286041c17b8080805f05340498017000200bc0428100805f0534000811501fe00bc0ad814302c606b4032401f888e007a027c00119ce0c3c07a80e1223e02aa00bc07b002e013c02f80550269017e027807b0002005c4638419171e0156000807700c604e422480e102b2447c067404f8002005c463804f04ee10645c7404f80f6005c0258f0509ca0004038807700c604e42248159223e033c06e804f01be4524072404f81ba00042248159046a04e402580e31dba01c4027885b00aa1f5445a91870d1a09340584055944630e450e89f1016a325a027c00108320e52025c8c5000205340258134802f09ac02f8055009e030403d80fb0c86168445c8b4917a22a4c59780bb17b21b8c00b94ed143a06740e28cd300ea029484e405f81ee0156049805f018201ec000807700c622e45a48bd101762f6437194ed143a288c0dd8d5b187205040678eb1081613142738bbb000216ac30380db0bb638fc02a85f280bf22e480f404f80f6030402780f711722d245e880bb00be1b8a07dc0fb175903de45c820e809f22e402740c184d64b7c04980f700f6000400988b9175a2f4459780bb0b421b0430180c081ef024c000807b11722eec042c13f01b604c203dc08501ee01ec13b808501ee01ec096c0010c2e213c90c407b800201dc03180270272038403d40f7812600040428a1f00c603dc45c826b02d22cbc22186031eaa216c02fca1d1ab6017a07bc0270002018c06b826b005703dc166802b0326323411740d7888a09440ac408582fe4864000807700c6009c0ad8143020e04b40b980d7030e01c409c844900360564042805a830f05fc96f40d7800201dc031802702b604b40b9810702fe397c01781ad00e204e400d817101ad00be00080270286018c2218ce71ff600bc10e849882ff00040c3817f083209da0bfc84f00ee44b40388063004e056c01d8107027205fc36e8bfd0035061e00080770126009c0a18107030d04b60968162830f181c04040ff8b56000408a807700c6009c0ad808302c605cc26a84970dc205a2001c0ff0005061620d800283030f04001417f87fa000a0b9c40f00050196032800282df197c00141698ed6000a0b2c36d0005058e0f3800282c30c4c001415f82c6000a0aec78d0005056e256800282b32bb400141559a62000a0a8c2eb0005053e108800281af035c001414586d2000a0a1c2c7000505065098002827b2fec001413b89ae000a09ccce5000501fe03f8002800f001c0014137a066000a041c083000504b6a4f800282534e540014125a73a000a090ce55000504769e9800282374f940014115a90a000a089ca29000504469218002821f5464001410da206000a085cd69000504268658002820f3b7c00141059ab2000a07ec925000503de67e800281eb0e0400140dd81ba000a079c2e7000503be1908002801300240e740cf864e000a055c329000501ee191800280ef0ba4001407387f6000a031c3f3000501860f08002804f0e34001400d81f2000c17480a9004e165c03d800d0a5611a2019c5bb06e9009e00180a904a6092436d90cd0f5a0f42009c0030b220fcc17480328003004c13b80270002004c0a5804d06f5004e013801300023b74039951d118a02aa009c0130002018403e88c51dad) (ReplayFast.packedGroup 5 0x3c42dc80d301da00ca002c093000a00040a4400580320004002802b03d2168432181890016007401180390019008e00080190036060c11081e90b42190c0c482590e4a1b044048029041206bc1c9800d004635147e6879f05c2009c4de402981ea042c01e8c8d005100ae0008189000a002c00e87010292000400c818904b21c9403180770d820214043860701b616ac11e8039078a082409b897913ca356c4f895231d5e02d40dd84c5046a03bc2ed91c50cca30a404586e109161664753401d803200040158039003a00de0f486430b420036000800d03d10076000819f00bd002e000801d000a002c39a80010032006c0c482590e4a07a42d086430d8220241108393035e008c6a28fcd036a0b944de879f004f267c048401d800a002c00c800103d216843218189003a0efc011c00103d20e4c151401d8032000416681e90312028c006c3930369002e0008149000206bc39a81890d821c0404386070b5608241df8137086a002c12c872503ea2b844bb8307187225e42b9823d0faa32340c1841505622092005c087004e0072002c0010032006c0c486c10e02008c0f48005001a08f401c83c50022082401b82590e4a25e44f28c391ab627c40fd8a412a463abc05680b5037e132c11a800b02b226b420f853f031d00de000800d078a00e411e8149000200640c486c10442011c3918eaf13ae31f462f8dc1015a07bc288811b004b03e40194011801a018c03b80f519ce1974070811c800b000401187010e6a00441048005004a0962018c23d078a1a046384025800206240d7822107261a42002c0010292000400c801b0e0200141e28039047a00441df8209004607a40c486c10b760884023872322d605940f68eaf09d613a42d289d718fa317c6e087dd015a07bc42c811b135203e428e94611c45001600080110046052401381850b2216ec019809f0c1e00140218533209618d4088811d21010046000873500461c044048011047a00e41e2802504b2000400c801b03121c940d781e90d8208841c9916b057213ac27489d713be31f462f83ab1fa6318479d82830a7900960008149000203d40d781e903121b0411087231b0e02ba008c0f502be01a40c28c8d012a004405e8058804700040538148803700041274019800205d200bc19300490006396803704ee006c01b812f02ae00640a98603000201cc00b806302720414037803101c201e442d817702a2288c61c929f032a1b4c0118100803300dc00c8276806f006c000805500e5006e00d827700e6006c0964023909e46c409d401b800201cc00b8105006e006403780310036008c14a885b144630e4059401b8096))) (q (q (ReplayFast.packedGroup 4 0xbe44bc82df05c227944f68cd3145e27c446a809b016a02b413185150a362a7c01a881b213a17344aa89390a0231b400482148027018c07a810b00c9000e0088063001a01dc0028013000630240c891f9130a040a001c0d70f521b4c03180770ef22ffc0c08c0b0dc2123424485990a4a000a009c0050016004400687a90da6018c0a2802f040e04848d881610172004c6048447032247e409e849d0d72047c40b87bd05fd004e06b818118161b8424684890b32017409286b88023024c00081490002006400d800b001a07a42d08735000a1c04008823d00720f14364802d077e08cc0b581d9145a19e44f9808d0091004600c8001000a051412c800b001a07a432185a10e6a1c043d48011005a08241df843503ea1cc40d78393008a0d9c570834112e6251404c803e8023000400d8019000a051412c800b001a07a432185a10e6a1c040168209077e10d40fa889f035e0d9c57082bb12e62394366826519a60f84551400d812600040a480d10009002e0008149012600040028701028a09640538731001601dc0098011047a00e41e28209035e007c364897903ea0d9c022801713ca27b43e589f111aa02d40568217046a14440dd8c290049002e0008005028a09643808731014e1cd406c8209077e07d421a80310b7616443d4806b0222) (ReplayFast.packedGroup 3 0x640018005048a053411e86c9007201c420c873507b200240f4800f0b42190c5198a35145a28dc4dd891d124e27d44ca8233009a0e4c12c81af02463f341bc80450e62014458980c7098e002c08b8d030345002e00d846d0d9201241a487e506b20862004c00900061064343884f000a16ac02786070042019c3df873f292a0332004c0190002000c0a6803900e2062401b80010006106439a8005048a053411e86c91286039c01087230412052c0208c3b17e1001600081490076000e04980010292000400d80190e02002c0018039078a08f43648005028a096400681e90c861684008839f0dbe1cc4009820903ea)) (q (ReplayFast.packedGroup 2 0x42410282ab0df622d2003c0f5089e001c06a80fd10a203cc25f805300c204a488b80150b0e0434a00858b1e0d0016000814900161214001800102f60624006823d001601c40f4822107260012006c00100161a540a4400b800609aa004c0030002080a001c00100060522002c0190c8635ec75740038002) (q (ReplayFast.packedGroup 1 0x400c801b077e1cd439482090fae1b240388057035e07a41da85a113ca07540b387dd136e08dc551400780060004002800b01ea113c0a780070356) (ReplayFast.packedGroup 0 0xc13b800300320004005800d06a208f40028007070a00040a480090006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h43 h51 h58 h59 h64 h76 h100 h112 h115 h122 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2854 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z3821,Z929,Z929⟩,Z1516,(R u36 Z2238 36)⟩,⟨⟨(R u71 Z309 71),(R u57 Z3124 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z3926,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1608,(R u112 Z2411 112)⟩,⟨⟨Z533,Z3385,Z533,Z533⟩,⟨Z1274,Z4005,Z1274,Z1274⟩,(R u36 Z1814 36),Z2580⟩,⟨⟨(R u71 Z730 71),Z3595,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4083,Z1402,Z1402⟩,(R u71 Z1994 71),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z35,Z2904,Z35,Z35⟩,⟨Z984,Z3861,Z984,Z984⟩,Z1535,Z2299⟩,⟨⟨(R u1 Z370 1),(R u64 Z3220 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1146 71),(R Z3944 u76 76),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1639 u128 128),(R u112 Z2463 112)⟩,⟨⟨Z610,Z3437,Z610,Z610⟩,⟨(R Z1317 u122 122),(R (R Z4022 u43 43) u76 76),(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1879,(R u51 Z2649 51)⟩,⟨⟨(R u1 Z804 1),Z3658,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1430,Z4114,Z1430,Z1430⟩,(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2942 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,Z3884,Z1031,Z1031⟩,Z1558,Z2334⟩,⟨⟨Z417,(R u64 Z3271 64),Z417,Z417⟩,⟨Z1194,Z3965,Z1194,Z1194⟩,(R u65 Z1685 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3501,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1354,Z4043,Z1354,Z1354⟩,(R u6 Z1914 6),Z2665⟩,⟨⟨Z854,Z3715,Z854,Z854⟩,⟨Z1465,Z4136,Z1465,Z1465⟩,Z2121,Z2793⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3088,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1063 6),Z3906,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1579,Z2363⟩,⟨⟨(R Z469 u76 76),Z3327,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1232 57),Z3983,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1743 u100 100),Z2547⟩,⟨⟨(R u7 Z691 7),Z3550,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1380,Z4062,Z1380,Z1380⟩,(R u70 Z1950 70),Z2710⟩,⟨⟨Z886,Z3783,Z886,Z886⟩,⟨Z1490,Z4165,Z1490,Z1490⟩,(R Z2167 u122 122),(R u51 Z2817 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z949 u115 115),Z3829,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1520,Z2252⟩,⟨⟨(R u71 Z313 71),(R u64 Z3174 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z3932,Z1110,Z1110⟩,Z1618,(R u112 Z2415 112)⟩,⟨⟨Z550,Z3403,Z550,Z550⟩,⟨(R Z1291 u58 58),Z4009,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u36 Z1822 36),(R Z2591 u122 122)⟩,⟨⟨Z745,Z3610,Z745,Z745⟩,⟨Z1408,Z4088,Z1408,Z1408⟩,(R u71 Z2002 71),Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2910 u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z3866,Z998,Z998⟩,Z1539,Z2304⟩,⟨⟨(R u1 Z379 1),Z3255,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1153 71),Z3948,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1649 1),(R u112 Z2470 112)⟩,⟨⟨Z618,Z3445,Z618,Z618⟩,⟨(R Z1321 u122 122),(R Z4028 u76 76),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,(R u51 (R u36 Z2653 36) 51)⟩,⟨⟨(R u65 Z821 65),Z3665,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1444,Z4120,Z1444,Z1444⟩,(R u57 Z2083 57),Z2780⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3026 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3889,Z1037,Z1037⟩,Z1564,Z2339⟩,⟨⟨Z427,(R u64 Z3279 64),Z427,Z427⟩,⟨Z1202,Z3971,Z1202,Z1202⟩,(R u36 Z1696 36),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1366,Z4047,Z1366,Z1366⟩,(R u6 Z1921 6),Z2686⟩,⟨⟨Z863,Z3739,Z863,Z863⟩,⟨(R Z1476 u125 125),Z4148,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2140 u58 58),Z2800⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3101 u122 122) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3910,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1584,(R u112 Z2368 112)⟩,⟨⟨Z477,Z3335,Z477,Z477⟩,⟨(R u121 Z1249 121),Z3987,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u51 (R u36 Z1749 36) 51),Z2560⟩,⟨⟨(R u7 Z701 7),Z3566,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,(R Z4067 u43 43),Z1384,Z1384⟩,(R u7 Z1965 7),Z2726⟩,⟨⟨Z895,Z3789,Z895,Z895⟩,Z1494,Z2200,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,Z3837,Z972,Z972⟩,Z1526,Z2276⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z3936,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1625,Z2420⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨(R Z1295 u58 58),Z4013,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1852,(R u51 Z2613 51)⟩,⟨⟨(R u112 Z775 112),Z3616,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1416,Z4093,Z1416,Z1416⟩,Z2011,Z2760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2925 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z3875,Z1002,Z1002⟩,Z1545,Z2317⟩,⟨⟨(R u65 Z399 65),(R (R Z3259 u125 125) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z3952,Z1163,Z1163⟩,(R u65 Z1670 65),(R u112 Z2479 112)⟩,⟨⟨(R Z627 u69 69),Z3470,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1334,Z4032,Z1334,Z1334⟩,Z1892,(R u51 (R u36 Z2657 36) 51)⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1453,(R Z4125 u43 43),Z1453,Z1453⟩,(R u121 Z2100 121),Z2784⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z3038 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1045,Z3898,Z1045,Z1045⟩,Z1569,(R Z2353 u48 48)⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨Z1212,Z3975,Z1212,Z1212⟩,(R u36 Z1707 36),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z673 70),Z3517,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1372,Z4052,Z1372,Z1372⟩,(R u70 Z1935 70),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨Z872,Z3756,Z872,Z872⟩,⟨(R Z1480 u125 125),Z4152,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2150,Z2804⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3110 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z3914,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1589,Z2374⟩,⟨⟨(R Z500 u43 43),Z3372,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u121 Z1257 121),Z3993,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1795 u100 100) u115 115),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3572,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1388,Z4073,Z1388,Z1388⟩,(R u7 Z1973 7),Z2736⟩,⟨⟨(R u51 Z902 51),Z3803,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1505,Z2217,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3854,Z976,Z976⟩,Z1531,Z2285⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1129 7),Z3940,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1635 u128 128),Z2425⟩,⟨⟨Z599,Z3432,Z599,Z599⟩,⟨Z1301,(R Z4017 u76 76),Z1301,Z1301⟩,Z1866,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨(R u1 Z795 1),Z3627,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1425 u76 76),Z4099,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u112 Z2045 112),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3880,Z1019,Z1019⟩,Z1550,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z408 65),(R u64 Z3265 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1186,Z3958,Z1186,Z1186⟩,(R u65 Z1679 65),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z633,Z3488,Z633,Z633⟩,⟨(R Z1345 u59 59),Z4037,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R Z1904 u69 69),(R u36 Z2661 36)⟩,⟨⟨Z840,Z3708,Z840,Z840⟩,⟨Z1457,(R Z4130 u43 43),Z1457,Z1457⟩,(R u121 Z2107 121),Z2788⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3071 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),Z3902,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1573,(R u112 Z2359 112)⟩,⟨⟨Z454,Z3322,Z454,Z454⟩,⟨(R u57 Z1225 57),(R Z3979 u76 76),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1727,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1376,Z4058,Z1376,Z1376⟩,(R u70 Z1944 70),Z2703⟩,⟨⟨Z878,Z3776,Z878,Z878⟩,⟨Z1485,Z4161,Z1485,Z1485⟩,Z2161,Z2808⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u57 Z3117 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),(R Z3920 u43 43),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1601,Z2398⟩,⟨⟨(R Z522 u76 76),Z3378,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1263,Z3997,Z1263,Z1263⟩,(R u36 Z1800 36),Z2571⟩,⟨⟨(R u71 Z723 71),Z3579,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4077,Z1392,Z1392⟩,Z1979,(R Z2747 u125 125)⟩,⟨⟨(R u51 Z916 51),Z3810,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1511,Z2221,Z2841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2855 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z3823,Z935,Z935⟩,Z1517,Z2239⟩,⟨⟨(R u71 Z310 71),Z3158,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z3929,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1614,(R u112 Z2412 112)⟩,⟨⟨Z534,Z3386,Z534,Z534⟩,⟨Z1277,Z4006,Z1277,Z1277⟩,(R u36 Z1815 36),Z2583⟩,⟨⟨(R u71 Z732 71),Z3596,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4085,Z1403,Z1403⟩,(R u71 Z1997 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2906 u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z3862,Z986,Z986⟩,Z1536,Z2300⟩,⟨⟨(R u1 Z373 1),(R u64 Z3221 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z3945,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1640,(R u112 Z2465 112)⟩,⟨⟨Z612,Z3439,Z612,Z612⟩,⟨(R Z1318 u122 122),(R Z4023 u76 76),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1880,(R u51 (R u36 Z2650 36) 51)⟩,⟨⟨(R u1 Z806 1),Z3660,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1431,Z4116,Z1431,Z1431⟩,(R u57 Z2072 57),Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3885,Z1032,Z1032⟩,Z1561,Z2335⟩,⟨⟨Z421,(R u64 Z3273 64),Z421,Z421⟩,⟨Z1196,Z3966,Z1196,Z1196⟩,Z1687,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z653 6),Z3503,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1356,Z4044,Z1356,Z1356⟩,(R u6 Z1915 6),(R u36 Z2666 36)⟩,⟨⟨Z856,Z3733,Z856,Z856⟩,⟨Z1466,Z4137,Z1466,Z1466⟩,Z2126,Z2794⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3098,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1065 6),Z3907,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1581,Z2365⟩,⟨⟨(R Z471 u76 76),Z3328,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1234 57),Z3984,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1744,Z2548⟩,⟨⟨(R u7 Z694 7),Z3551,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1381,Z4063,Z1381,Z1381⟩,(R u70 Z1951 70),Z2721⟩,⟨⟨Z889,Z3784,Z889,Z889⟩,⟨Z1491,Z4166,Z1491,Z1491⟩,(R Z2168 u122 122),(R u51 Z2818 51)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z2874 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z950 u115 115),Z3830,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1522,(R u112 Z2255 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3178,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z3933,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1619,(R u112 Z2416 112)⟩,⟨⟨Z551,Z3412,Z551,Z551⟩,⟨(R Z1292 u58 58),Z4010,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u36 Z1823 36),(R Z2592 u122 122)⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨Z1410,Z4089,Z1410,Z1410⟩,(R u71 Z2003 71),Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2911 u128 128),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z3868,Z999,Z999⟩,Z1540,Z2306⟩,⟨⟨(R u1 Z383 1),Z3256,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1155 71),Z3949,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1655 1),(R u112 Z2472 112)⟩,⟨⟨Z619,Z3446,Z619,Z619⟩,⟨Z1322,(R Z4029 u76 76),Z1322,Z1322⟩,Z1886,(R u51 Z2654 51)⟩,⟨⟨(R u65 Z824 65),Z3668,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1445,Z4121,Z1445,Z1445⟩,(R u121 Z2093 121),Z2781⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3028 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z3895,Z1039,Z1039⟩,Z1565,Z2346⟩,⟨⟨Z431,(R u64 Z3282 64),Z431,Z431⟩,⟨Z1204,Z3972,Z1204,Z1204⟩,Z1701,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,Z4048,Z1369,Z1369⟩,(R u6 Z1923 6),Z2688⟩,⟨⟨Z866,Z3746,Z866,Z866⟩,⟨(R Z1477 u125 125),Z4149,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2141 u58 58),Z2801⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3102 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3911,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1585,(R u112 Z2369 112)⟩,⟨⟨Z480,Z3337,Z480,Z480⟩,⟨(R u121 Z1251 121),Z3988,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u51 (R u36 Z1752 36) 51),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3568,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1385,Z4068,Z1385,Z1385⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨Z896,Z3791,Z896,Z896⟩,Z1497,Z2203,(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2889,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z3839,Z973,Z973⟩,Z1528,Z2280⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1124 7),Z3937,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1627,Z2421⟩,⟨⟨Z583,Z3425,Z583,Z583⟩,⟨Z1296,Z4014,Z1296,Z1296⟩,Z1855,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨(R u112 Z781 112),Z3619,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1419,Z4095,Z1419,Z1419⟩,(R Z2035 u48 48),Z2761⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨Z1003,Z3876,Z1003,Z1003⟩,Z1546,(R Z2323 u125 125)⟩,⟨⟨(R u65 Z402 65),(R (R Z3260 u125 125) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1174,Z3953,Z1174,Z1174⟩,(R u65 Z1673 65),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3471,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1336,Z4033,Z1336,Z1336⟩,Z1895,Z2658⟩,⟨⟨(R u65 Z832 65),Z3691,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1454,(R Z4127 u43 43),Z1454,Z1454⟩,(R u121 Z2102 121),Z2785⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z3041 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1048,Z3899,Z1048,Z1048⟩,Z1570,(R u112 Z2356 112)⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨Z1216,Z3976,Z1216,Z1216⟩,Z1710,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z674 70),Z3519,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1373,(R Z4053 u43 43),Z1373,Z1373⟩,(R u70 Z1938 70),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z873,Z3757,Z873,Z873⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2154,Z2805⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3111 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3917,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u64 Z1591 64),Z2380⟩,⟨⟨Z516,Z3373,Z516,Z516⟩,⟨(R u121 Z1258 121),Z3994,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1796 u100 100) u115 115),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3574,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1389,Z4074,Z1389,Z1389⟩,(R u7 Z1974 7),Z2739⟩,⟨⟨(R u51 Z905 51),Z3805,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1508,Z2218,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3858,Z977,Z977⟩,Z1532,Z2287⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z3941,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1636 u128 128),Z2427⟩,⟨⟨(R Z601 u5 5),Z3433,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1303,(R Z4018 u76 76),Z1303,Z1303⟩,Z1869,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3652,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1426 u76 76),Z4100,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u112 Z2051 112),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2936 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3881,Z1022,Z1022⟩,Z1552,(R Z2327 u125 125)⟩,⟨⟨(R u65 Z409 65),(R u64 Z3266 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1187,(R Z3959 u43 43),Z1187,Z1187⟩,(R u65 Z1681 65),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z635 6),Z3489,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1346 u59 59),(R Z4038 u43 43),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1905,Z2662⟩,⟨⟨Z845,Z3710,Z845,Z845⟩,⟨Z1459,(R Z4131 u43 43),Z1459,Z1459⟩,(R u121 Z2109 121),Z2790⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3076 u58 58) u59 59),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1056 u69 69),(R Z3903 u76 76),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1575,Z2360⟩,⟨⟨Z457,Z3323,Z457,Z457⟩,⟨(R u57 Z1226 57),(R Z3980 u76 76),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,⟨Z1377,Z4059,Z1377,Z1377⟩,(R u70 Z1946 70),Z2704⟩,⟨⟨Z880,Z3778,Z880,Z880⟩,⟨Z1486,Z4162,Z1486,Z1486⟩,(R Z2164 u122 122),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u57 Z3118 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z3921,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u64 Z1602 64),(R (R Z2404 u43 43) u48 48)⟩,⟨⟨(R Z524 u76 76),Z3380,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1269,Z3998,Z1269,Z1269⟩,(R u36 Z1801 36),Z2573⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,Z4079,Z1393,Z1393⟩,(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨Z919,Z3813,Z919,Z919⟩,Z1512,Z2222,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2857 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z947 u115 115),Z3824,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1518,(R u36 Z2243 36)⟩,⟨⟨(R u71 Z311 71),(R u64 Z3172 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z3930,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1615,(R u112 Z2413 112)⟩,⟨⟨Z537,Z3388,Z537,Z537⟩,⟨Z1283,Z4007,Z1283,Z1283⟩,(R u36 Z1820 36),(R Z2588 u122 122)⟩,⟨⟨Z735,Z3598,Z735,Z735⟩,⟨Z1405,Z4086,Z1405,Z1405⟩,(R u71 Z1999 71),Z2754⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2907 u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z988,Z3863,Z988,Z988⟩,Z1537,Z2301⟩,⟨⟨(R u1 Z376 1),(R Z3237 u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1150 71),Z3946,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1644 1),(R u112 Z2466 112)⟩,⟨⟨Z613,Z3441,Z613,Z613⟩,⟨(R Z1319 u122 122),(R Z4025 u76 76),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1881,(R u51 Z2651 51)⟩,⟨⟨(R u1 Z811 1),Z3661,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1436,Z4118,Z1436,Z1436⟩,(R u57 Z2074 57),Z2777⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u121 Z2944 121),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1034,Z3887,Z1034,Z1034⟩,Z1562,Z2336⟩,⟨⟨Z424,(R u64 Z3275 64),Z424,Z424⟩,⟨Z1198,Z3969,Z1198,Z1198⟩,Z1693,(R u57 Z2496 57)⟩,⟨⟨Z656,Z3508,Z656,Z656⟩,⟨Z1358,Z4045,Z1358,Z1358⟩,(R u6 Z1918 6),(R u36 Z2667 36)⟩,⟨⟨Z858,Z3735,Z858,Z858⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,Z2132,Z2796⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3099 u122 122) u128 128),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1067 6),Z3908,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1582,(R u112 Z2366 112)⟩,⟨⟨(R Z473 u76 76),Z3331,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1235 57),Z3985,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1745 u100 100),Z2554⟩,⟨⟨(R u7 Z695 7),Z3563,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1382,Z4064,Z1382,Z1382⟩,Z1952,Z2722⟩,⟨⟨Z892,Z3786,Z892,Z892⟩,⟨Z1492,Z4167,Z1492,Z1492⟩,(R Z2169 u122 122),(R u51 Z2819 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,Z3833,Z951,Z951⟩,Z1523,(R u112 Z2261 112)⟩,⟨⟨Z315,(R Z3183 u58 58),Z315,Z315⟩,⟨(R u7 Z1116 7),Z3934,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1621,(R u112 Z2418 112)⟩,⟨⟨Z552,Z3415,Z552,Z552⟩,⟨(R Z1293 u58 58),Z4011,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u36 Z1824 36),(R Z2593 u122 122)⟩,⟨⟨(R Z763 u48 48),Z3614,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1412,Z4091,Z1412,Z1412⟩,(R u71 Z2004 71),Z2758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2923 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z3873,Z1000,Z1000⟩,Z1541,Z2311⟩,⟨⟨Z391,Z3257,Z391,Z391⟩,⟨(R u71 Z1156 71),Z3950,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1659 1),(R u112 Z2474 112)⟩,⟨⟨Z622,Z3458,Z622,Z622⟩,⟨Z1328,(R Z4030 u76 76),Z1328,Z1328⟩,Z1889,(R u51 (R u36 Z2655 36) 51)⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1450,Z4122,Z1450,Z1450⟩,(R u121 Z2096 121),Z2782⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3029 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3896,Z1041,Z1041⟩,Z1566,Z2348⟩,⟨⟨Z433,(R u64 (R Z3288 u48 48) 64),Z433,Z433⟩,⟨Z1207,Z3973,Z1207,Z1207⟩,(R u36 Z1704 36),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u70 Z668 70),Z3514,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1370,Z4049,Z1370,Z1370⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨Z868,Z3749,Z868,Z868⟩,⟨(R Z1478 u125 125),Z4150,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2142 u58 58),Z2802⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3104 u122 122) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z3912,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1586,(R u112 Z2371 112)⟩,⟨⟨Z486,Z3339,Z486,Z486⟩,⟨(R u121 Z1252 121),Z3989,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u51 Z1758 51),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z704 7),Z3569,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1386,Z4070,Z1386,Z1386⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨Z897,Z3792,Z897,Z897⟩,Z1499,Z2209,(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2891,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z3840,Z974,Z974⟩,Z1529,Z2281⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1126 7),Z3938,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1630,Z2422⟩,⟨⟨Z590,Z3427,Z590,Z590⟩,⟨Z1297,(R Z4015 u76 76),Z1297,Z1297⟩,Z1860,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨(R Z786 u76 76),Z3620,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨(R Z1422 u76 76),Z4097,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u112 Z2039 112),Z2762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z3877,Z1004,Z1004⟩,Z1547,Z2324⟩,⟨⟨(R u65 Z403 65),(R (R Z3261 u125 125) u128 128),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1181,Z3954,Z1181,Z1181⟩,(R u65 Z1675 65),(R u112 Z2483 112)⟩,⟨⟨(R Z631 u69 69),Z3477,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1339,Z4034,Z1339,Z1339⟩,(R Z1900 u69 69),(R u36 Z2659 36)⟩,⟨⟨(R u65 Z834 65),Z3696,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1455,(R Z4128 u43 43),Z1455,Z1455⟩,(R u121 Z2104 121),Z2786⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3050 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1051 u69 69),Z3900,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1571,(R u112 Z2357 112)⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨(R u57 Z1220 57),Z3977,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z676 70),Z3521,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1374,Z4054,Z1374,Z1374⟩,(R u70 Z1940 70),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨Z875,Z3763,Z875,Z875⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2156,Z2806⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3112 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z3918,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1595,Z2382⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,⟨(R u121 Z1260 121),(R Z3995 u43 43),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1797 u100 100) u115 115),Z2568⟩,⟨⟨(R u71 Z720 71),Z3575,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1390,Z4075,Z1390,Z1390⟩,(R u7 Z1976 7),Z2742⟩,⟨⟨(R u51 Z907 51),Z3806,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1509,Z2219,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z3859,Z978,Z978⟩,Z1533,Z2289⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3211,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z3942,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1637 u128 128),Z2434⟩,⟨⟨(R Z602 u5 5),Z3434,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,(R Z4019 u76 76),Z1307,Z1307⟩,(R Z1874 u5 5),Z2647⟩,⟨⟨(R u1 Z800 1),Z3653,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1427 u76 76),Z4101,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R Z2060 u100 100),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2937 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3882,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1553,(R Z2328 u125 125)⟩,⟨⟨(R u65 Z411 65),(R u64 Z3268 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1191,(R Z3960 u43 43),Z1191,Z1191⟩,(R u65 Z1682 65),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u6 Z638 6),Z3491,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1347 u59 59),Z4039,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1909 6),(R u36 Z2663 36)⟩,⟨⟨Z847,Z3712,Z847,Z847⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,Z2117,Z2791⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3086,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1057,(R Z3904 u76 76),Z1057,Z1057⟩,Z1576,Z2361⟩,⟨⟨Z466,Z3324,Z466,Z466⟩,⟨(R u57 Z1229 57),Z3981,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1741 u100 100),(R Z2537 u115 115)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨Z1378,Z4060,Z1378,Z1378⟩,(R u70 Z1947 70),Z2706⟩,⟨⟨Z882,Z3780,Z882,Z882⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,Z2165,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z3122 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z3922,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u64 Z1603 64),(R u112 Z2409 112)⟩,⟨⟨(R Z525 u76 76),Z3382,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1271,Z4001,Z1271,Z1271⟩,(R u36 Z1803 36),Z2577⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,(R Z4080 u43 43),Z1394,Z1394⟩,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨Z925,Z3816,Z925,Z925⟩,Z1513,Z2223,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2858 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z948 u115 115),Z3828,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1519,(R u112 Z2250 112)⟩,⟨⟨(R u71 Z312 71),(R u64 Z3173 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z3931,Z1105,Z1105⟩,Z1616,(R u112 Z2414 112)⟩,⟨⟨Z548,Z3390,Z548,Z548⟩,⟨Z1290,Z4008,Z1290,Z1290⟩,(R u36 Z1821 36),(R Z2589 u122 122)⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨Z1406,Z4087,Z1406,Z1406⟩,(R u71 Z2000 71),Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2909 u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z992,Z3864,Z992,Z992⟩,Z1538,Z2302⟩,⟨⟨(R u1 Z377 1),Z3254,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1152 71),Z3947,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1647 1),(R u112 Z2468 112)⟩,⟨⟨Z616,Z3443,Z616,Z616⟩,⟨(R Z1320 u122 122),(R Z4027 u76 76),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1883,(R u51 Z2652 51)⟩,⟨⟨Z814,Z3663,Z814,Z814⟩,⟨Z1439,Z4119,Z1439,Z1439⟩,(R u57 Z2081 57),Z2779⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1035,Z3888,Z1035,Z1035⟩,Z1563,Z2337⟩,⟨⟨Z425,(R u64 Z3277 64),Z425,Z425⟩,⟨Z1200,Z3970,Z1200,Z1200⟩,(R u36 Z1695 36),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,Z4046,Z1360,Z1360⟩,(R u6 Z1920 6),Z2684⟩,⟨⟨Z860,Z3737,Z860,Z860⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,(R Z2138 u58 58),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3100 u122 122) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z3909,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1583,(R u112 Z2367 112)⟩,⟨⟨Z474,Z3333,Z474,Z474⟩,⟨(R u121 Z1246 121),Z3986,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1746,Z2557⟩,⟨⟨(R u7 Z697 7),Z3564,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,Z4066,Z1383,Z1383⟩,Z1958,Z2725⟩,⟨⟨Z894,Z3787,Z894,Z894⟩,Z1493,Z2197,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z955,Z3835,Z955,Z955⟩,Z1525,(R (R Z2273 u76 76) u100 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3204,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z3935,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1624,Z2419⟩,⟨⟨Z553,Z3422,Z553,Z553⟩,⟨(R Z1294 u58 58),Z4012,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u36 Z1825 36),(R u51 Z2601 51)⟩,⟨⟨(R u112 Z769 112),Z3615,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1414,(R Z4092 u43 43),Z1414,Z1414⟩,Z2005,Z2759⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2924 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z3874,Z1001,Z1001⟩,Z1544,Z2313⟩,⟨⟨(R u65 Z396 65),(R (R Z3258 u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z3951,Z1158,Z1158⟩,Z1661,(R u112 Z2476 112)⟩,⟨⟨Z625,Z3469,Z625,Z625⟩,⟨Z1330,(R Z4031 u76 76),Z1330,Z1330⟩,Z1890,(R u51 Z2656 51)⟩,⟨⟨(R u65 Z828 65),Z3680,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1451,(R Z4123 u43 43),Z1451,Z1451⟩,(R u121 Z2098 121),Z2783⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z3037 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1043,Z3897,Z1043,Z1043⟩,Z1567,(R Z2351 u48 48)⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨Z1210,Z3974,Z1210,Z1210⟩,(R u36 Z1705 36),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1371,Z4050,Z1371,Z1371⟩,(R u6 Z1925 6),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨Z870,Z3754,Z870,Z870⟩,⟨(R Z1479 u125 125),Z4151,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2143 u58 58),Z2803⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3106 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z3913,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1587,Z2372⟩,⟨⟨(R Z496 u43 43),Z3341,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u121 Z1255 121),Z3990,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1783,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z706 7),Z3570,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1387,Z4072,Z1387,Z1387⟩,(R u7 Z1971 7),Z2733⟩,⟨⟨Z898,Z3801,Z898,Z898⟩,Z1500,Z2214,Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2892,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z3841,Z975,Z975⟩,Z1530,Z2283⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3208 u125 125) u128 128),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1127 7),Z3939,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,Z2424⟩,⟨⟨Z596,Z3428,Z596,Z596⟩,⟨Z1300,(R Z4016 u76 76),Z1300,Z1300⟩,Z1863,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z792,Z3621,Z792,Z792⟩,⟨(R Z1424 u76 76),Z4098,(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2040,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3879,Z1013,Z1013⟩,Z1549,(R Z2325 u125 125)⟩,⟨⟨(R u65 Z405 65),(R Z3263 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1184,Z3957,Z1184,Z1184⟩,(R u65 Z1676 65),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z632 u69 69),Z3479,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1344 u59 59),Z4035,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1901 u69 69),Z2660⟩,⟨⟨(R u65 Z837 65),Z3707,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1456,(R Z4129 u43 43),Z1456,Z1456⟩,(R u121 Z2106 121),Z2787⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3052,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z3901,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1572,(R u112 Z2358 112)⟩,⟨⟨Z453,Z3321,Z453,Z453⟩,⟨(R u57 Z1223 57),Z3978,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z677 70),Z3522,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4056,Z1375,Z1375⟩,(R u70 Z1941 70),Z2700⟩,⟨⟨Z876,Z3775,Z876,Z876⟩,⟨Z1484,Z4160,Z1484,Z1484⟩,Z2158,(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3116 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),(R Z3919 u43 43),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u64 Z1597 64),Z2396⟩,⟨⟨(R Z521 u76 76),Z3376,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u121 Z1261 121),(R Z3996 u43 43),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1798 u115 115),Z2570⟩,⟨⟨(R u71 Z721 71),Z3577,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1391,Z4076,Z1391,Z1391⟩,(R u7 Z1977 7),Z2745⟩,⟨⟨(R u51 Z913 51),Z3809,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1510,Z2220,Z2840⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2901,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z981,Z3860,Z981,Z981⟩,Z1534,Z2297⟩,⟨⟨Z368,(R u64 Z3219 64),Z368,Z368⟩,⟨(R u71 Z1144 71),(R Z3943 u76 76),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1638 u128 128),(R u112 Z2462 112)⟩,⟨⟨Z609,Z3436,Z609,Z609⟩,⟨Z1312,(R Z4021 u76 76),Z1312,Z1312⟩,(R Z1875 u5 5),(R u51 Z2648 51)⟩,⟨⟨(R u1 Z802 1),Z3656,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1428,(R Z4113 u43 43),Z1428,Z1428⟩,Z2064,Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2938 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3883,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1555,Z2329⟩,⟨⟨(R u65 Z412 65),(R u64 Z3269 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1193,Z3962,Z1193,Z1193⟩,(R u65 Z1684 65),Z2488⟩,⟨⟨(R u6 Z647 6),Z3495,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1351,Z4041,Z1351,Z1351⟩,(R u6 Z1912 6),(R u36 Z2664 36)⟩,⟨⟨Z849,Z3713,Z849,Z849⟩,⟨Z1462,Z4135,Z1462,Z1462⟩,Z2119,Z2792⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3087,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1060 6),Z3905,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1578,Z2362⟩,⟨⟨(R Z468 u76 76),Z3325,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1231 57),Z3982,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1742 u100 100),Z2541⟩,⟨⟨(R u7 Z688 7),Z3547,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1379,Z4061,Z1379,Z1379⟩,(R u70 Z1949 70),Z2707⟩,⟨⟨Z884,Z3782,Z884,Z884⟩,⟨Z1488,Z4164,Z1488,Z1488⟩,(R Z2166 u122 122),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u57 Z3123 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z3925,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u64 Z1607 64),(R u112 Z2410 112)⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,⟨Z1272,Z4002,Z1272,Z1272⟩,(R u36 Z1813 36),Z2579⟩,⟨⟨(R u71 Z729 71),Z3593,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4081,Z1395,Z1395⟩,(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨Z926,Z3817,Z926,Z926⟩,Z1514,(R u36 Z2237 36),(R Z2853 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
