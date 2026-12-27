import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s2453479 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309875) (lf 286725) (lf 286725)) (lf 56628540153895) (lf 4094042145) (lf 130307497681093)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 50033081278531) (lf 16040681643)) (node (node (lf 10330320810210796666888) (lf 12080701492) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136125476) (lf 14966907031) (lf 1153052362330144944)) (node (node (lf 14966595743) (lf 123156577386536) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 69825364451407) (lf 17249050849))) (node (node (node (lf 303109) (lf 3375425) (lf 303109) (lf 303109)) (lf 8486322021408760414342) (lf 15235375299) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 7315628109) (lf 16980484325)) (node (node (lf 10404368998033204142098) (lf 16644104312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973036711974) (lf 104576584825608357357961290) (lf 17181909224)) (node (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 8389107757) (lf 140202699612319) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3178845) (lf 40134926082057) (lf 40134926082057)) (lf 128104447402121) (lf 56629748359235) (lf 57731273269289)) (node (node (lf 29139004497941) (lf 11274616837) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 7449731147) (lf 1648386740299874350)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 101717107974313) (lf 53332555817037) (lf 141304224653533)) (node (node (lf 15235113123) (lf 139650460008506) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 1013431976714698912) (lf 3293461))) (node (node (node (lf 1679505) (lf 3424615) (lf 1679505) (lf 1679505)) (lf 102816082649251) (lf 114912455614661) (lf 15638241481)) (node (node (lf 10256524826167014998022) (lf 15435874309) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3691405331) (lf 14027448521) (lf 140203773452463)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 94902964506261946789871642) (lf 139103053766861) (lf 141304358887615)) (node (node (lf 125905692565667) (lf 136354475212896) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 1892579) (lf 3375401)))) (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (lf 88859811084653856798556166) (lf 175926021586976) (lf 1062977070778040516)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 14698520779) (lf 130857723052202)) (node (node (lf 88520954912905) (lf 12483354682) (lf 88520954912905) (lf 88520954912905)) (lf 101716973740197) (lf 14899789974) (lf 1153051262549885104)) (node (node (lf 12819095703) (lf 138549740404776) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 123710025195727) (lf 3187075))) (node (node (node (lf 1351813) (lf 3522881) (lf 1351813) (lf 1351813)) (lf 26940786663461) (lf 55530505150531) (lf 1071984270166999238)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 15906480331) (lf 16980484269)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 104576584825607806998102042) (lf 8523849851)) (node (node (lf 2617548835) (lf 125356540198966) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 1843297) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3342687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 127007083520195) (lf 66527500509225)) (node (node (lf 10268876947) (lf 12214255621) (lf 10268876947) (lf 10268876947)) (lf 11215841098488869093392) (lf 14027448523) (lf 1958063)) (node (node (lf 4093911069) (lf 15033573472) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 68725718605853) (lf 140754468831420)) (node (node (lf 55528088969251) (lf 126457259802696) (lf 55528088969251) (lf 55528088969251)) (lf 8523341883) (lf 1153045214430625952) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3195245) (lf 918828892453732484) (lf 918828892453732484)) (lf 837765199746654370) (lf 114912455614601) (lf 128108474212521)) (node (node (lf 10671562903) (lf 16912449541) (lf 10671562903) (lf 10671562903)) (lf 12282405043) (lf 15101206729) (lf 16040927441)) (node (node (lf 1302559) (lf 119856968712216) (lf 1302559) (lf 1302559)) (lf 94905178115550791936065562) (lf 15101304989) (lf 140754603065534)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866543) (lf 1859747) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 5570601027) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (lf 15906218149) (lf 14698504387) (lf 68726792429645)) (node (node (lf 828746454143238280) (lf 14630838362) (lf 828746454143238280) (lf 828746454143238280)) (lf 103915996881045) (lf 8120967193) (lf 811059)) (node (node (lf 2214846489) (lf 109963242962996) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 17114603743) (lf 3260675))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (lf 10920688686960707141640) (lf 125907571876035) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 14832738501) (lf 16980484301)) (node (node (lf 120407194820755) (lf 11275477032) (lf 120407194820755) (lf 120407194820755)) (lf 101717107859607) (lf 122610245001371) (lf 8523833403)) (node (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 139100906021021) (lf 6510321697) (lf 3244303))) (node (node (node (lf 368645) (lf 3260771) (lf 368645) (lf 368645)) (lf 8560118009301034123400) (lf 13893165251) (lf 128108608659625)) (node (node (lf 99516339658901) (lf 13422362629) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 13893198023) (lf 17114718415)) (node (node (lf 6241624093) (lf 15436226662) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 12839492374438441746460) (lf 69827243663455)) (node (node (lf 55528894308389) (lf 123159932829786) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 6778806307) (lf 3277083))) (node (node (node (lf 385055) (lf 3285391) (lf 385055) (lf 385055)) (lf 4094009387) (lf 1044949476249747652) (lf 136904835670185)) (node (node (lf 12282159251) (lf 1187847) (lf 12282159251) (lf 12282159251)) (lf 12550856883) (lf 1522266157645053970) (lf 15906709713)) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 16980353181) (lf 141304359002361)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 860289795624386718) (lf 59930162520101) (lf 3260715)))) (node (node (node (node (lf 873787397950718084) (lf 3391803) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 13624713411) (lf 61029808365607)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 5167996997) (lf 1941733)) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (lf 846776247694688404) (lf 52233044189267) (lf 1851570)) (node (node (lf 6509830169) (lf 126455917625396) (lf 6509830169) (lf 6509830169)) (lf 68723570860061) (lf 14967070927) (lf 3449251))) (node (node (node (lf 1237127) (lf 3277139) (lf 1237127) (lf 1237127)) (lf 10920940892388331913224) (lf 15369576645) (lf 57731273498697)) (node (node (lf 12013756563) (lf 1089553) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 1695823) (lf 1957999)) (node (node (lf 981871590655615122) (lf 12215001142) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530070) (lf 999920078253801626) (lf 1711436586065690716)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913260) (lf 141302345490593) (lf 3178773))) (node (node (node (lf 630829) (lf 3457381) (lf 630829) (lf 630829)) (lf 11745468587) (lf 1646665) (lf 136904835915977)) (node (node (lf 6641530511650192507012) (lf 15033171973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187619) (lf 16040714439) (lf 16040911023)) (node (node (lf 14832345243) (lf 16912621692) (lf 14832345243) (lf 14832345243)) (lf 1116994424628740248) (lf 123709890977949) (lf 1720444884831944766)) (node (node (lf 95119098552483) (lf 138553095848026) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 15504023779) (lf 3227941))) (node (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 1044949476249731208) (lf 15906660523)) (node (node (lf 18143619768341) (lf 10201653272) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 1802388) (lf 17248886993)) (node (node (lf 6375858207) (lf 100066832859176) (lf 6375858207) (lf 6375858207)) (lf 105015911276715) (lf 69825498701915) (lf 141304358969569)) (node (node (lf 30239321546787) (lf 139654889193596) (lf 30239321546787) (lf 30239321546787)) (lf 1144019320927797406) (lf 13134550210374361710628) (lf 3244337))))) (node (node (node (node (node (lf 286727) (lf 3375413) (lf 286727) (lf 286727)) (lf 56628540137507) (lf 1441185969645944864) (lf 125909316706469)) (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 13893214411) (lf 15235375275)) (node (node (lf 88520954929301) (lf 12214255623) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125460) (lf 1818822) (lf 1071986469257216176)) (node (node (lf 10671579287) (lf 125355600674856) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 69825364451359) (lf 17249018081))) (node (node (node (lf 565253) (lf 3408193) (lf 565253) (lf 565253)) (lf 8486322024707362447494) (lf 1017924579749298371) (lf 128108608643271)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 14027432139) (lf 15906676941)) (node (node (lf 87421711769747) (lf 16912449543) (lf 87421711769747) (lf 87421711769747)) (lf 1396149973036711958) (lf 104576584825608357357961242) (lf 140754200363192)) (node (node (lf 725166411895472272) (lf 109963377180726) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107741) (lf 17114587343) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3277149) (lf 110512261243017) (lf 110512261243017)) (lf 97318121808009) (lf 56630151028807) (lf 66527500738633)) (node (node (lf 10182728842672787832836) (lf 11275378728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1450033) (lf 6375989319) (lf 1958119)) (node (node (lf 1946378261) (lf 14630469649) (lf 1946378261) (lf 1946378261)) (lf 101717107974297) (lf 68725987057755) (lf 141304224653501)) (node (node (lf 8338730055520019054755) (lf 119860189937736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341815) (lf 1153045214564941984) (lf 3211543))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (lf 11745452195) (lf 128106595147973) (lf 15638241449)) (node (node (lf 100615582834835) (lf 15436128358) (lf 100615582834835) (lf 100615582834835)) (lf 3959840803) (lf 15101206735) (lf 16040960233)) (node (node (lf 14832345237) (lf 100065759117336) (lf 14832345237) (lf 14832345237)) (lf 94905178124558541550665770) (lf 139103053766813) (lf 141304358756543)) (node (node (lf 125906229436579) (lf 138553498501216) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 15504007363) (lf 3408169)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 175925887369248) (lf 1062977070778040484)) (node (node (lf 927837191354318982) (lf 3473785) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 120410416439491) (lf 129757540335786)) (node (node (lf 6789122479188201341064) (lf 13422362631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99517816152213) (lf 14899789974) (lf 1007715)) (node (node (lf 14966579351) (lf 139649252048936) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 140202833862875) (lf 3195139))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (lf 57727112241189) (lf 55530505183301) (lf 1071984270166999206)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 14027432133) (lf 16980484325)) (node (node (lf 120407060603027) (lf 10200743953) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091763) (lf 122610379350219) (lf 8389615707)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 6510338141) (lf 3326221))) (node (node (node (lf 237585) (lf 3408225) (lf 237585) (lf 237585)) (lf 8560118009301034123428) (lf 13893181639) (lf 15638257893)) (node (node (lf 99516339626131) (lf 12214902838) (lf 99516339626131) (lf 99516339626131)) (lf 11879702701) (lf 14027448519) (lf 17114718439)) (node (node (lf 6241394717) (lf 15301640209) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 68725987057741) (lf 140754468700348)) (node (node (lf 55528894275619) (lf 136352864600136) (lf 55528894275619) (lf 55528894275619)) (lf 4228309039) (lf 1859683) (lf 3162395))) (node (node (node (lf 253969) (lf 3309933) (lf 253969) (lf 253969)) (lf 1417261) (lf 128106595147913) (lf 16712016073)) (node (node (lf 12282175639) (lf 16912523388) (lf 12282175639) (lf 12282175639)) (lf 12550840499) (lf 8265082710607389065360) (lf 16040927409)) (node (node (lf 2214846491) (lf 123155503644696) (lf 2214846491) (lf 2214846491)) (lf 94905178124557991190806554) (lf 139103322218701) (lf 140754602934462)) (node (node (lf 125906229502117) (lf 138553766936676) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 1876069) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 6644342851) (lf 1892455)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (lf 15906349229) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 828750302635278472) (lf 15033171975) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163571364) (lf 8120770585) (lf 679987)) (node (node (lf 6509830175) (lf 119858847760436) (lf 6509830175) (lf 6509830175)) (lf 33539064504349) (lf 15101321375) (lf 3285391))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (lf 10920940892388331929636) (lf 13758931139) (lf 1071983720075411622)) (node (node (lf 12013707411) (lf 1105925) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 15906480325) (lf 16980484269)) (node (node (lf 120409073901723) (lf 12080021521) (lf 120409073901723) (lf 120409073901723)) (lf 100617327796375) (lf 122060556427466) (lf 8255135803)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 12986944728738600452128) (lf 3260687))) (node (node (node (lf 630789) (lf 3375461) (lf 630789) (lf 630789)) (lf 8560118009301034107016) (lf 15503777987) (lf 16712016103)) (node (node (lf 10537345173) (lf 13422862408) (lf 10537345173) (lf 10537345173)) (lf 1466419) (lf 14966972619) (lf 17114718383)) (node (node (lf 10805813403) (lf 16643981329) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 15101305051) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 125358956118106) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 6913024067) (lf 3211553))) (node (node (node (lf 647199) (lf 3309935) (lf 647199) (lf 647199)) (lf 7315234859) (lf 936859236700815496) (lf 9150634525732254580904)) (node (node (lf 12282224791) (lf 1105937) (lf 12282224791) (lf 12282224791)) (lf 12282388643) (lf 14832672917) (lf 17248919761)) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (lf 103916399648939) (lf 9298167940976811278492) (lf 17249067261)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196298414) (lf 59930430971941) (lf 3309867)))) (node (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 15235326147) (lf 13208364209916567371846)) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 7315497035) (lf 2072813)) (node (node (lf 50031738740763) (lf 15435874311) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 52233044189211) (lf 2039929)) (node (node (lf 87046200935750735069642768) (lf 136351522422836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4094074925) (lf 17114587355) (lf 3482023))) (node (node (node (lf 1368199) (lf 3178841) (lf 1368199) (lf 1368199)) (lf 97318121824421) (lf 15369609413) (lf 57731273498665)) (node (node (lf 801725406134829203) (lf 1187973) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226791) (lf 5436465227) (lf 69826438291535)) (node (node (lf 981886983952629915) (lf 12482723857) (lf 981886983952629915) (lf 981886983952629915)) (lf 828762948696850582) (lf 120960977551514) (lf 1711436586065690684)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (lf 1135011022429913244) (lf 141302345474257) (lf 3195157))) (node (node (node (lf 9887797121271134814212) (lf 3539301) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102815948431523) (lf 4899528773) (lf 136904835915945)) (node (node (lf 1237015) (lf 15033475168) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 16040845519) (lf 17114718415)) (node (node (lf 10805813397) (lf 17046683665) (lf 10805813397) (lf 10805813397)) (lf 1116994424628641944) (lf 14832853197) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 139652607492186) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 1876195) (lf 3162407))) (node (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 1663051) (lf 15906463915)) (node (node (lf 2214797335) (lf 11274616839) (lf 2214797335) (lf 2214797335)) (lf 6863008549520194945170) (lf 1605780) (lf 17248886961)) (node (node (lf 10805829787) (lf 102265856147496) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 53332690034719) (lf 17249067233)) (node (lf 56627600613411) (lf 9371806279240076607646) (lf 13134568224772871192612) (lf 3260721))))) (node (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (lf 56628540203047) (lf 175926021685296) (lf 130307766132933)) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 120410282221763) (lf 130857723248842)) (node (node (lf 101715094462613) (lf 12214919222) (lf 101715094462613) (lf 101715094462613)) (lf 1387137825643986964) (lf 1818774) (lf 1153052362329948336)) (node (node (lf 12819095707) (lf 126455112319016) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 12913153249393756454942) (lf 1157564759124410592))) (node (node (node (lf 1122437) (lf 3440961) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 1613893) (lf 131407277777095)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 13758980293) (lf 15906676909)) (node (node (lf 102815008792731) (lf 16912539772) (lf 102815008792731) (lf 102815008792731)) (lf 1396146124410372118) (lf 104576584825608357357895706) (lf 17181909176)) (node (node (lf 1008894837821505680) (lf 119858981978166) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723570810925) (lf 17114587295) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3342685) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716168319113) (lf 56630151012419) (lf 66527500738601)) (node (node (lf 86321931657363) (lf 12080021509) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 7449731143) (lf 2089199)) (node (node (lf 6241361947) (lf 14630920282) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 53332555816989) (lf 141304224522429)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 9445746397716005126304) (lf 3227927))) (node (node (node (lf 1679517) (lf 3539303) (lf 1679517) (lf 1679517)) (lf 12550791339) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 10268893331) (lf 16643981317) (lf 10268893331) (lf 10268893331)) (lf 3959840787) (lf 14027432137) (lf 17248936173)) (node (node (lf 14832607389) (lf 102264782405656) (lf 14832607389) (lf 14832607389)) (lf 94905178124558541550665754) (lf 15101305037) (lf 140203773386943)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309471) (lf 15504007331) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 1597507) (lf 1044961022799544484)) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 13893198019) (lf 130857051963562)) (node (node (lf 720660063086346376) (lf 13422878792) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447573) (lf 8120967241) (lf 1007667)) (node (node (lf 14966841503) (lf 100067638165556) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 123710025195679) (lf 3219847))) (node (node (node (lf 1105927) (lf 3490115) (lf 1105927) (lf 1105927)) (lf 57727649128487) (lf 11953832472922519257092) (lf 8781695141208057757862)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 14832771277) (lf 15906676941)) (node (node (lf 120409073885339) (lf 10201735192) (lf 120409073885339) (lf 120409073885339)) (lf 101717107957927) (lf 122610379350171) (lf 8389615675)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 53332690051105) (lf 3162383))) (node (node (node (lf 368657) (lf 3490145) (lf 368657) (lf 368657)) (lf 8560081976655523119240) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 10537312403) (lf 12482723845) (lf 10537312403) (lf 10537312403)) (lf 11879702697) (lf 14966989007) (lf 16040911055)) (node (node (lf 4093878293) (lf 15302008932) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 68725987057693) (lf 139104060407996)) (node (node (lf 29140078370853) (lf 138551887888456) (lf 29140078370853) (lf 29140078370853)) (lf 4228309023) (lf 6913040483) (lf 3195163))) (node (node (node (lf 385041) (lf 3342701) (lf 385041) (lf 385041)) (lf 3288703019) (lf 128107132035269) (lf 16712016041)) (node (node (lf 100615985488019) (lf 17046683653) (lf 100615985488019) (lf 100615985488019)) (lf 12148170915) (lf 6107586627) (lf 17248936145)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 139103322218653) (lf 1153061708313116862)) (node (node (lf 6641602578041397330052) (lf 139653278580836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551833775) (lf 59930430972003) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 97322144410151951708749891) (lf 61029942616163)) (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 1679437) (lf 1639370194458083372)) (node (node (lf 828750302635262088) (lf 15033491552) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163571348) (lf 189122443018264) (lf 1666398938913718322)) (node (node (lf 2214830105) (lf 123157382692916) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 140202833862863) (lf 3350935))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (lf 10920940888539839889416) (lf 15369543875) (lf 1908841)) (node (node (lf 10403111059) (lf 1089543) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15906611405) (lf 139104127590605)) (node (node (lf 120409073868947) (lf 12080783412) (lf 120409073868947) (lf 120409073868947)) (lf 105015642742935) (lf 999920078253801626) (lf 2072701)) (node (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 141302345490653) (lf 3293455))) (node (node (node (lf 368669) (lf 3391845) (lf 368669) (lf 368669)) (lf 1400875) (lf 15503843527) (lf 15638257865)) (node (node (lf 12147957909) (lf 14630469637) (lf 12147957909) (lf 12147957909)) (lf 3691421747) (lf 16040714443) (lf 17114718439)) (node (node (lf 10537361557) (lf 16644186232) (lf 10537361557) (lf 10537361557)) (lf 833265998702641304) (lf 123709890977997) (lf 1720444884832075870)) (node (node (lf 88253503491431971867082756) (lf 126458467762266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148527) (lf 6913024035) (lf 3277089))) (node (node (node (lf 647215) (lf 3342703) (lf 647215) (lf 647215)) (lf 3288703013) (lf 1044945627757707400) (lf 16040960203)) (node (node (lf 6715326495144419672198) (lf 1187975) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 1802436) (lf 17248919729)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 1826911) (lf 141304359002337)) (node (node (lf 8412526040113757855876) (lf 138555109113976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1144019321196298398) (lf 13134568226422340206660) (lf 3178801)))) (node (node (node (node (lf 73733) (lf 3522875) (lf 73733) (lf 73733)) (lf 6715398561535624495238) (lf 13624729795) (lf 13208364209916567371814)) (node (node (lf 1712273) (lf 3473789) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 6241755205) (lf 1941709)) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (lf 1499191) (lf 51133398278171) (lf 25233924200)) (node (node (lf 123705863954589) (lf 138550545711156) (lf 123705863954589) (lf 123705863954589)) (lf 4094074909) (lf 14967070879) (lf 3547567))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 8412634141899923931268) (lf 66527500755017)) (node (node (lf 1220629) (lf 10200743941) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 6376005711) (lf 69826438291503)) (node (node (lf 981886983818403986) (lf 12483436602) (lf 981886983818403986) (lf 981886983818403986)) (lf 855785096552431766) (lf 122060489179290) (lf 1711436586065559612)) (node (node (lf 15235080355) (lf 136351925076026) (lf 15235080355) (lf 15235080355)) (lf 1135011022429847708) (lf 141302345474209) (lf 3227925))) (node (node (node (lf 1286289) (lf 3359079) (lf 1286289) (lf 1286289)) (lf 11611234467) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 15301640197) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 1712209) (lf 17114718383)) (node (node (lf 12684894365) (lf 17046839422) (lf 12684894365) (lf 12684894365)) (lf 1116994424494424216) (lf 16980353243) (lf 14093884496544365527102)) (node (node (lf 125905424130211) (lf 125359358771296) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 15369789635) (lf 3227943))) (node (node (node (lf 1695889) (lf 3424627) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 50033081294923) (lf 16040878283)) (node (node (lf 18143619751945) (lf 11275395112) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 14765555860) (lf 17248690353)) (node (node (lf 10805829783) (lf 109962437656616) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 69825498701903) (lf 17249050873)) (node (lf 30239724216359) (lf 4228358193) (lf 13134568226422339960868) (lf 3309873))))) (node (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (lf 88858040197222780681601030) (lf 175926021685280) (lf 128108474179749)) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 13758980291) (lf 130857723248810)) (node (node (lf 101715094462601) (lf 12482723847) (lf 101715094462601) (lf 101715094462601)) (lf 1387141674136010772) (lf 1622166) (lf 1153052362061512880)) (node (node (lf 14966579355) (lf 136350717116456) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 15101321435) (lf 3162371))) (node (node (node (lf 1220741) (lf 3473729) (lf 1220741) (lf 1220741)) (lf 1384489) (lf 55530236715075) (lf 131407143297191)) (node (node (lf 5570207763) (lf 3408255) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 14832738507) (lf 16980484301)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036613654) (lf 104576584816600607743361050) (lf 16712007864)) (node (node (lf 1008894837821472912) (lf 123157516910646) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 68723570810909) (lf 9371954918371161129118) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128105521160329) (lf 13490512067) (lf 57731139051561)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 3288703017) (lf 7449862223) (lf 1958095)) (node (node (lf 2214830101) (lf 15033171985) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 68725718605901) (lf 140754468831452)) (node (node (lf 29139809902627) (lf 125357748158536) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 1153045214564843680) (lf 3277079))) (node (node (node (lf 1679533) (lf 3178861) (lf 1679533) (lf 1679533)) (lf 12550758563) (lf 128107132035271) (lf 136904835899561)) (node (node (lf 100615985504407) (lf 16644087928) (lf 100615985504407) (lf 100615985504407)) (lf 92484965266054652776169490) (lf 15101206733) (lf 17248936169)) (node (node (lf 8117414157133615939732) (lf 109961363914776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550600218) (lf 16980386013) (lf 140754603065566)) (node (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866551) (lf 1859779) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 5033730115) (lf 1062975421309026468)) (node (node (lf 139273) (lf 3539321) (lf 139273) (lf 139273)) (lf 12684992677) (lf 14698537163) (lf 1941613)) (node (node (lf 828750302635278484) (lf 14630469639) (lf 828750302635278484) (lf 828750302635278484)) (lf 101716973625493) (lf 6510157849) (lf 811091)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 15101321423) (lf 3227907))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (lf 57727649128485) (lf 13490495683) (lf 1044962122311188646)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 15906513101) (lf 15906676909)) (node (node (lf 102815008776339) (lf 11274616849) (lf 102815008776339) (lf 102815008776339)) (lf 101717107957911) (lf 121510733373595) (lf 8523833435)) (node (node (lf 3422871587) (lf 138550679928886) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 6510338081) (lf 3211535))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (lf 8560118005452542083208) (lf 15503794375) (lf 128108608659657)) (node (node (lf 12147925139) (lf 12483338298) (lf 12147925139) (lf 12147925139)) (lf 11879686313) (lf 16040730831) (lf 16040911023)) (node (node (lf 6241361941) (lf 15435874321) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 12839366271999406604316) (lf 2089087)) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (lf 8523341879) (lf 6778806339) (lf 3244315))) (node (node (node (lf 647185) (lf 3162479) (lf 647185) (lf 647185)) (lf 3020251173) (lf 114912455598217) (lf 15638012073)) (node (node (lf 10671546515) (lf 17046741118) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 6107586579) (lf 17248919785)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 16980353229) (lf 140203706269886)) (node (node (lf 8412490009117514285188) (lf 136354877866086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 57731139264549) (lf 3244331)))) (node (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (lf 127005338427555) (lf 13356277955) (lf 61029942616103)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5436448843) (lf 1639378441399271468)) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 1794139) (lf 1859763)) (node (node (lf 6509830173) (lf 125356405981236) (lf 6509830173) (lf 6509830173)) (lf 68723570860077) (lf 140202833862815) (lf 3416479))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (lf 10920940892388331929608) (lf 13758963909) (lf 66527500755045)) (node (node (lf 12013723795) (lf 1187845) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 8707854109071898132676) (lf 139104127590573)) (node (node (lf 837756402579759250) (lf 12214255633) (lf 837756402579759250) (lf 837756402579759250)) (lf 855785096552530086) (lf 122060556427418) (lf 68727732019261)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (lf 851282596235411612) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 630813) (lf 3424613) (lf 630813) (lf 630813)) (lf 1342097980676988962) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 12147990677) (lf 14630821978) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 14966972615) (lf 16040911055)) (node (node (lf 12684861595) (lf 16912449553) (lf 12684861595) (lf 12684861595)) (lf 1116994424628740264) (lf 139103322218715) (lf 1720444884832075838)) (node (node (lf 88255274378863047984037892) (lf 136354072559706) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148511) (lf 13060754226330580041762) (lf 3178789))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094042157) (lf 1044949476249747592) (lf 16040960171)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 14765555860) (lf 15906513073)) (node (node (lf 6375596055) (lf 98967321215016) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 53332690034767) (lf 17249067257)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 13134568226422340206628) (lf 3211569)))) (node (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (lf 8486285992611741450374) (lf 15235342531) (lf 13208337187768711561254)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315497029) (lf 1941677)) (node (node (lf 10404224882845128286226) (lf 16643981319) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 30239992635415) (lf 52232909905947) (lf 141303956185273)) (node (node (lf 123705863954585) (lf 139650057355316) (lf 123705863954585) (lf 123705863954585)) (lf 8389107765) (lf 140202699612367) (lf 3383707))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 1630279) (lf 66527500754985)) (node (node (lf 29138736029715) (lf 10201636888) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 7449747535) (lf 1648378493358686254)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 12013887651) (lf 138550948364346) (lf 12013887651) (lf 12013887651)) (lf 1135011022027194524) (lf 1153045214564942032) (lf 3277077))) (node (node (node (lf 1417361) (lf 3408231) (lf 1417361) (lf 1417361)) (lf 12550774955) (lf 99135754491495030974873608) (lf 16712016101)) (node (node (lf 30238650343447) (lf 15301910628) (lf 30238650343447) (lf 30238650343447)) (lf 3691405347) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 14832853149) (lf 141304358887647)) (node (node (lf 99517413499043) (lf 126458870415456) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 15369789603) (lf 3309863))) (node (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 50032947060803) (lf 16040878251)) (node (node (lf 2214797333) (lf 12080021511) (lf 2214797333) (lf 2214797333)) (lf 29140480991253) (lf 14765555860) (lf 1153052362330144976)) (node (node (lf 12819112095) (lf 119858042454056) (lf 12819112095) (lf 12819112095)) (lf 102816351084699) (lf 69825498701855) (lf 141304224751841)) (node (lf 56628003282983) (lf 4228358177) (lf 128108474425541) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p2453479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164c2824acb8aea1d62564c7770e412b1e50d8802958b15e43ac4ac38b22141254fca9f0fcd2b061c68362957f1b143b34abd892214f255dc5530a6d2ae63ce880a956f1694369808a956b221444c880506092ace174834106752ac61a78726955f21644044aad896a15ca555c883155322944514aa790ba220a552c59b0a151e4e3c981209547150c39e4aa18b9a17e254fc87711152a763c487eb04ad2a6e17a82f300311f7644087dc95331b0c3154a9786c6205e3cf8816952b008400f8304952710e423c4a918c9a1c82534c44f0c5d1fc653488048f271f443c987f104ad2a3e174834506752a363c187209517113c2834a8985ae0e54180485d914a2172543c5cd0bed2a160b28573094e12d43454a838ef21c9253ac4a714e92a0616a88a311521e7c3cc880310422044181840701f20c8a53fc60d0c1612cc357806894f3136453c4a7d84ce1a3253dc6c30d1929e615f808a94ef1ddc3b34a7589521d1a539c3750a6d29c61f583e9011529be2ef871894db1b443b9876694d72154534c8991109299e409886390ee218a518c301144f0714307475f94622794513875f0d021a0c13282671292245446d8a510116134424684d30a16006405b871894a30fac2d2876e946329444f1875f144e0994133825f1292245446d872f14622744248848f091200640458069026a0be42b18a5894c302f41824a518ebe289c132826704be252448a88db0e521cac4f289d10922123c2448019011601a4528813505f20fac52dc165070529661c1818d0a6d29463af8a2704ca099c4a4891511b61ca439589e513a2124452c8019145f04d429b48598f362162516c20106411d7e513826504be252448a88db0ebe28b44f287290e5e278c4e88133026a04b40458a230d4e01a4342856109b614ca516c75f144e099412f8949122a236c51789e30e5627440998135025a29645168a2300d214cc51dc4b50d0928be513875f06fe28ec5178a270ebe0dfc528867f0e312946513894911b605641be86a704ca24543428a230ede04bc528475f94c2289c51d875f0a7a274439789e50e56278c52d8a670e821d9a533ca3b0ebe14f44e8872f13ca1cac4f18a658ee61d22531c56f00d129863af853d13a21cbc36289e494bf186c21f850294b7296c3a686770edd296e1bc8a2f8e9a19e438c475f944e097c1328a2f13a21cac4f18a3b0e5e279452d875f14bb1a6c342475f8cee1d7c3a44a5b8e2e19e43a48763070529561bc8718945f252448a88db0a7629644f2872913c628bc2b180689477289c1328949122a0ddc51d89e514aa278c39589d10a7a29662d0859f0115295651d89e5144e0dbc52a4a578bc21c6252ac77314a71b143b44a518b46022a527c6710e41293630786090cce07b251ec6350e4128ee513837704be252446d87290e5e278c4e883b1149928be2b0853a944f252446d8a27145e1c5c1c38a3b147a2794394872f13c627441d883af149b14ec521c56100d128f651d8a27145e1c5c1c383891292245446d83eb07d228b404586891496278c39589d10b3e14f251dca27145e1c5c1c383891292245446d8a3113ca0fac1f4808b0906123c51d4a2f944e252448a88db145e27945268a2d0d1a290c1c3838505ee0be451e8018948724544a48a2f13ca2934516868d0d0e289c46d8a4b1486278c39589d1091e022c1f48a330711293651789e5144e252448a88db07d60e141c482f705f20064521868b1496278c39589d10b4214f2525c3b10d4d290e4a488db0922121c51dc9d10e56278c1d883af00d128be5138949122a236c394872f13c62744517849114620e1c519c2f705f20062518c72913c60ec45194a2f8d161a9c2b1853a944f252448a88db145e055c5138133026a288c51a8a2d13ca1ca451989e30d4e28c251ac6870d1a0a4c2548068944f28bc0ab894911b6274451a872b144d28be4a4891511b628bc09a80b505f204a409789d107021cbc39589e513c60fa4353808b14621344269850a9473109427d4a2f9292245446d8a23148604cc0968a2f00320bdc1c08a390d0e1a34353848f13c6022c3948a3a9487290c09c815913a21cac4f18a498d361d32523c42509f9291622385069487274439589e30e5e279446d8915129204941f5818703061a9c1c08a3105ee006420e850a948302f427d4a2f9292245446d8133025a289424886a70d1a278c3948a2e947f0aec0e14a3d92922454248848d13a2022c3978a3b87d2279251cc1851292245446d82bf01161b6c26a89e514621ca439789e313a204b43534a3593a21cac4f18a311292236c0ab83af00d2129c51a4a378d8a1a1a51ac9d10e56278c39789e50ee61d1a519c94911b61ca439789e313a20ebc24480689463252448a88db0d161a242f385e9003204d409789d10e5e28be4f28a2d8dba1b6c0454a2b894e129427e4a298f5e1e8e02d878d8f1a1e8a513c6a713c51e1e3c3800a944b179c248868a9447179c2f480189443002c02d878711221e8250fc321143b220c50dc8a510191a9e35486a700d12866247859f0a65285e1ec8756942b0e7c39d4a13889e140a508c203040a283e00580770f16224c3d74a0d8f5e01da505c73914131e6444d4a07883610643424a0581d6141a501c2150c5d280606784fa93ff10e44e249fd81aa13ea4fdc0270162055409b807900d1) (ReplayFast.packedGroup 6 0x28cc1bd8abc8f2f252461883e712721d841e08bf9013a025c53b89550f2e1c7428686351282140c227847912a210e45e34797910a1e5c44b88830f3e203438b895917f214fc47a805f00ba22ec51181350a7a1a0c1c3838b077e1cf4067870d185e02ea3ccc799100e29041814c3197f230aa617c0db064518963048625084530b6133838898571b143b74c298132025c1a88c16983b1a3c3054c1b8e5a0e5439e4c119526250256fc72d15bd301604e809b18092a4e04e80971525301e34786c50e093016362870697f330746088bf9180e25644ae85750a7e301460d8954984f14344a04c1b8e52027404d8c1b0c6a1c7444188850f3e1e5c45188970eaa1ce435c868f0e09306e394809d0136306a612c79f11462d42602c9390e423014283843f184a197c4a64c258e522d4431a88a90f3221843368653126225445cfc5cd173d301639089390e52197c3358c0516b624d45a8839f1829308e03c88f5020a02bc07a4c218e7a074460fc8a115720c0260ecc1117f2301c2ba853f00fa01e42da85a70a5a256449c895d0e5201ec03c83f916a2228c3cf88950e7a0e2c1cf838f126a2bbc49e4c1781aa045260acb590e79304660b8bf9180e2564608895512ba1ca42ba853f013a026c38e8635182a306e38487070d1e1ae460cc73916b21d5260acc1117f2301c60a4c1797f2301c4ac8c1112ba1ca42ba853f013a026c44188850f3e1e5c45188970eaa1ce435c868f0e0a30562da87848f131e2438e4c11981624b460887270e4a16d44a48c138cd62ff2608cbf912ba301c4ac87290aea14fc03e807900be01741a28349077e24d4498839f0e7a225444d879f0f32228c42b87550eb21ae41e083c9127a0bc460887830b4e14b41c14c11813a026c39086350ca61c1432f89510d1e2fcc4a64c0f94ae2542606cacf1095302e04c8097181303ac1a58112980f01f403c855d0ace169a53ec5e914f9301603c88f500c222ec07a8015015e10f427d4c0385aa0c02600c38b0d1e1d225dcc43f17712ffe05e8a3897fb143c4a04bfb819e0c625fcc05d00c216442cd857317ef1dcc5e04bf586ae03541ad4bf383a22a1a5f8c719083e115a5aacb5510192fbe0e885f88cff19fc1c44bed927a24e4178838297d7027404d877d17d3194c3834be78d1e17d25f2c44f12a12f8e227865908ed2f86100861c97bf0f3c5a88bdd86422f6e4548bd9911220425ebc8a917ab22244304bd3813a026c34d870897a317843424bcf8d361d225e6c0eb02252f2e10089309793176438c4bc78c6e25325e2c1d1060d2f0e1a289389783027404d86c5177f1a6c3824bbd8d721c0a5ddc38b06012ee635c861a976f0d3c3914bb594d617da5d9c2190c652ec610c862e975f190c4a0482987922b123cec79d10512eb616e83229413282442b4bab868a0ba41894ba98a7e13f25d3c22908092e9621585f497470f0c1914ba18d1e1d325cfc2010c3d2e7617682ef00312e6e1e783268f17224c3c54b998332102a514ca2900ed2e5e13d827508152e5616a83229727064c1e68408972303041814b8f871a101a5c6c1f70c392e2e16b838d06012e2632e862894171e8402d47899416221a3c3c7890f0d2e1e1cf873c877701dc35f87b5108e21ca1dcc3bb00c60ee25c2c74b0e9215c43534b838b9a1b0c4f74b818e521cf444a879f1146285a5bfc0b701e92df610a825096f712bc255860896f31b3c10b862a96ef29d42494b6188aa2d825bac45316e618a428586cf0d9a03cc0454b73802e114c314862f0d9e08725b8c6cf0e0d2dbe01c803d0a152db62ec860c96d72dac4e4864713092dae31c863b12f9290e2b18a4296d311343144b678d8618a23f3c6550c551e6e3f3879b1017222c38e47b790161edc38e4b658e5e2d4243bc20d067520ce43b883296c7163c225850896c31b343144b5f887213fa5aec28f00d12d6e1a8872496b32aa444a4b578d8a29da5aac8a510a52d4e1cf8aa296a30f3c3ac401d80420074100864104692d3e31a86530cbe2d2e5a588e0969b16bc2044b4b954223725a4c1e90cc6182a5a3c69b0e8d2d162ed8718968707a433185db097f1a6430544bd897a12fa3dbc79d111d1e5603b87950f6d2d061ca8364967f1c5c3434b3d826a14f259dc41708ad2ce61a28726966f0eb43a64b358d5a01a23f4c79d0fd12cce34c870296631aec3aa47e591121f92597c18d05760fda596cb290e792a86011802115412cae21c8608965328244034b278b9a186a592c5cd0c3d2c8e10a862a96430bc41f38382963f21543f14b1d8896141a58dc5a30dbe1d9a58cc44f0c512ade3b48ab70ed52c5e15d808a962b197c3904b138ca61c82588c43f0c352c3e1a28724961b201441144bf897e1d52402c8991009215644c88548fc3286c3f04b0b95ee1c72584c66b0e412c1e2ba8b05889e1422581c43709e92c0640688a510412bfe3cc888695fb1d5c57dc6170e392be63fa87cb91221f2a57bc8871112209257ac67115612bce0c683f895e31d64263875695df0bac1c147af80ee04843d787cd91261f32576c8030f3e228c3ac4aeb875a0e0a574c59515c92b9e271870495cb1b6c3b34ae3887601a2570c2e9068a0ce256fc38f0e792b763cd87e695b71664247853c95b310cc27a4ad78d6e01a256ac4530a152b4e39e8ad1910a2b3e44c8896959b)) (q (ReplayFast.packedGroup 6 0x1ddc55b8c0b05621b4c3bb8bc10ece16446478b09191231d45df487b90f61c52605cbc1191e022c2d28b5696df07743054a719926323c3bb8b0917820bf463c859b0ed61d9c5b78a710da6022c1f781891815324e3bb8b12962f00ec58b4c79991e2f043bb869b0d8a29943b48c7906de29c4344801116ed324636983e90ed1323e2d18a6c991b0b343698706970b2e14645c027005613ea63cc77718f21c82644c7010e0e1ac42754c798eee2f043b487670b4616942c8866b18ea31e41f6808b007200f42834c7987e20ac45df4c7785ae0b544d04c758de213ac256874697831ddc5e04c6f87de16943b54bf183a22fc45f94c319242022a605cc6f0a152c7e58f82348f5b22443d64bf1955e0c025f7c027005613f2437c89110dd2f4e16b8300977b0f9c19f4baf8e521ce25cdc53f15bd28ce178833e90af0dfc38c48159112215a3e4c8890f911e5e3d0855d0f2d203663c88aa8f2f205449c895917f214fc28280db0f2e24d44068a33127a1cb41e18a5e946714fc3d0893917f2141406d8503117623d4519841d0a7a0dec618895d0e52288e1e78a5e901b20344aa881517f214143cb88bb11ea2e6c0728a229737141404d809700f601e402f88bb11ea018407a80af09f6005400985030e32176c2f0843d03e60894231824d16670d5439347978f42154c4a4880d12aa2fe4282881500f601e447a8c29125a03d45bf80b51666257438c853d0cfa1dbc3b3879707e12cce28280b512722ccc1e083d915fa24f2599c505016a036c4ac89390e9e01ec03c83f903322bf449e838f05ba101c580832295fb0e2438c8a9b8d0614f252fc2d519122e1a40ac80d12aa2fe402e88bb11ea14142818c0b01e2205406c84fb082e2a6c51148a38b9a18ec5f7488795361c62406cc75101a1e845fc850501d624b428885531291205645d88f514bd203640687a117f2154c5cd8948901b24e45d7895d079e203406d8c7690232ccc4a6480d92a224e45d7895d12b21ca45fc807b00f214fc1fc85050a06204449c8c8b127a1ca404e809b0e721cf45c3868f071624d45e982eb110e0c9c4068815114a20ac44188af0e3a1d5c31a8bbc910f254404d809711ea01f40fb820112620d34128866f17e1204644d889511122294408888711462bf41934c8b95be0b74644c89b17b20c8a643c82b102931e6431861a975f2fdc3628bf912b22ebc38e88851132225c29f876715be31e25d7c09d013618d460889510d961c0c2f086290d32113c5d7894c982318dc608894c990b1a0c1c44c8380f2017405c8136953722ec47a8a9a99030ba438c4c7f85e21c6263ec6b90d0d2e7645d88f5173a1c6263dc2d314ad31e63cb893c98ef2fe42824c758aba1e82639c323184f1c343ab4bd380f223d407a8b7f016a0e0a52fc2e91447288c38c47a197a625543d0856712922fe452f8b9b8a06113c6134a5f92a22e6c52f4c4f95561d525cdcbd312aa2e6c4a686370f42159c4a4894517f21d143b9895d0af225143978c4f18e331443ac4a5f97a625544a88b9b129a173431b87a10ace25244a28bf914be2f044ae4c6f88ae005400b841f18cf0bec38c4a5f8e5e15e46198755115222244308a5e98270eb41f84bd397f2319c5e98abf12b92f4e3d08567129225142bc872f18ce2e6c4a68c33162625442e68755115222244308bd3179624e46098724979718d43368bca98270d2c3908c13125930ce04e809b186531b61918c6b81b61412634cc0b1259319e3be87a098cb124c34247a197f2027404c805d00c215cc2e3878312aa1e8431a809d1736253404b8be58c8618dc5f2894098c71b0c38147a197f2027404c805d00c215cc2e387a118871e0c4aa4c0f841e18aa3d0cbf900ba01842b98b9b129a256429f809d0132171c4a2872b11e2023445b871d110a221c44c88890ef6225c454895d170e1ce439e8adf126a1a4c348838b074624f402d82eb0f42224462787ad0eae1d64263858300ee1af46074b9b97f2027404c805d00c2310c2b985c71736317e3bd895c98af2b7c568cad10e392e6e621805d00c215cc4a289590e562fe429f8c5712aa2e6c4a88c1118be24d4630c71d110a226444b8b8698bf14fc5fc8c5e982318d431e8c1098bf2e6c4aa88f500fa140c62f84570cc22a4a62fc417088e13ec4a08c5b81aa31625cdc95512b2140c282844f1282316c49a864b1735316e281844f1282141406d845318b6226c44488110a2624b4075893918bb0f3c5ca4c5b917623d460d893d14662d125cdc0db0bb225644aa8b9b1262192438e88851132225c56f8a4112792e6e04d809703d2182c129824d0d1e0d040fb87391272226c5ec8b9a98b3144c4964c57813a02643c185c698ab0bc45a24c538cca2a4a5f6c3c1079e0f245f64c5195561c725f2cbe508ed313e1e0807900ba0f3c1e48939127a0bc41c18139016a1412626c50d12a9312e286894898931dfc2e34bcb97961872623c2ef0e31310e5fc809d01321aac2ed8c4112aa310c4a4850d128231163308b2a98871e042e34c418d56027404d877d187f197c3844c3d87921d5a61dc38d05ae0c0a3d8c7b100ed30e6362876c986f192c3044c358daa1d9a619c6b9177d30be3618bea978f1ae4382484d909e21323cbc06100ba1e5c3bd85729483176c3cfc2eb0e311e5e3bd8c3117f223d445d87970e32) (q (ReplayFast.packedGroup 6 0x1ec26aacd1d1aa720ac4534aed87922bb445cc38d11713546398872f1369353e16e83209a9b09643444d4b89f6105c2834d4993c2150c4eb4d478b4616940084d4587860e3c2024d4384ce328a6a0c9810a1a25f269fc9e50a86276a69ec9ed0c8a262a69dcb3500d210ec3074d3985720af40e14217842e18ca69bc26719e61a1a69accf30d0934ce04484d31a631a3414382689a5f19543144d2d807a00e42834d2b833216ca694cd231a4f0f243ac4d25830e04da691cb51134134864d389631a3f143c4d14d1d87b21d6268dc9b71a3326cc68bc50f12c934564ba89e51a27143c4e74b9f93da262c4f98b9f136134462f48d0f85da1c62686c6e70dde1a12632c72d0e5227025f8c5e70e312dce5b98b7596ea1434289896a96eb2714288896696e727844b8850f13952ade21784729253178c3144925812e0092490c9dd0a2225b248ec9dd0a86274a48cc9a911c6263248ac9110ae613d2488c4fb02c613d2467cbf90ab6233a486c0f106712426395872d13692416140868692030bec01c803b067923f601e803b0c6523e634388f58c1e22960d988a491e725841a5898c91d7176c343860b037e2292471c1d11511237e25984b509fd234e4d4834b12d9233e295855f050e01a2465c317062a0a3c0f748bf805613d245dc6590e4d22e616b88b583a20c02459c3c308090a1e34282870d19229614181ec91330b741e1820106422c042024893940e176c21d8c649123073c54348898c762fc2440c5e316e921fe2f18b728033232c00c487d91d6222243dc8db110121e6473887e90e323bc43e486991a621ea428c8c710f1213e45f8870908f238c434483f91be214241ec8c3109d20e64678846903f235c41f408b917620f201bc8b9107100b645a802c8037006c40f402980522ada012c025006d01160128044808f009402340118022022a007c00f01150036006808a8033241400c4889924a0062440c915003121fe490801890fb24a400c487b921a006243cc901003121c647c801890d3247400c485192320062427c8fd0031211e4848018907f244400c483d91ea006241cc8f300310206040801880ff01fc00c403d807a006201dc03b003100b60168018903f22cc00c40838106006201cc0390031016e40f805a80ef211c03b47c1908e1f022ebc8710bad1e9e43887a68f2321c43c8400b90e2002a3fdc8710ff51e3e440878e8fb322043ec47c591021f123dec8810f7920b644988688fdb224c3f647bb91261eea173c89105cd1fae44887ea8fb722443ed47b591121ed2415c89910f5207644c883e9033226440c47b3914a1eca400c8a510791ffe415881c882b213c20a471590fe1c523dac87d0e291ece43c87148baf21442eb44f1907213c220ac82d08290b9e3ff82e68f57200417340778f6a01da3d3c7b300ed016e3d5805a8f4b1e9402d47918f4e016a005c79100151e3e3c7800a8c4b178c3124b7580222dd25b9c01116e528460198a109827173460946a38bb61a8a64ac03d1929326e1798c9a95d70bac5754bf38c762fca5bcc5e516f1038601880e094f7178453d42c981260b220cdc0910335030e00f80c2942f1cc450b41d5804207520ebc02103ad08260198208840f00cc103442d804610b226fc09509bd330e3948a1496ff1ca43ab4b3b8cca1c9a55bc283198529e604e8ab689d700f459d445780722dfa024c03d08ad00de01b804881b302742754027804e0362168c09b05a1068e04c81a2834f02640d34045806e0112023c037008d10f601e8a7881eb00e407a42238076088a10ec03b043907d601481f4834b02640d2422180760882112c03b0449087e01d821e805700ac21e41f3805207ca0f7c02903dd07c601481f083db00a40f64d0b8332101a684c067077d341e24785329a0b123c3454d0388aa18ca267c701099e1c22680c48f0bc21b5c3424cff8cb61c9a67ec67b0a7533ee18088079112201a67cc1e70c1533de22784708d471a8c34284a50c1133d60c3838299e71a7434f806899e31a9c3a44cef84be0e023d6c7ad00ed33b62c8876a99d71534674c3a70e79339e15582a9064133961f08ce38afe1d62670c0c1074e0c0a66fc14f06051ea602d88470f51337657f871c99b71a3c30744af8e0212bc3834cd981b60c9266bc6670e4d3356394873a8f171e2c0054cd381b6334621f8508999f0994160478d80b61e343fb4b3f967e0e02417c881105d333614e829b0641332e132838099930e2c663c0bd0605331636a8768998706cc0f94cc1837606e41c04cbf8e56150c39c48979132225c39d4cbd85060e0265dc6d50edd32e635c876e996f080c2ea861c996b099c1c04cb385d60e02658c38b038a0c02657c4470a0532b62cd876e995719b43914ca987161cea653c6710e4d3296246842299470e241c0815714692cd63578b34994317dc2fe85cf0859327e10a833690c32224430861c993b0b741ec83649937086419f4c998aba1d2c29b85330526055c53a8068992f06241fac18d0a090fce1fa808507e52ec62f28bb0992b0f9453c4c8f8fe20c02531c57114c532262b5856d00d131e60328067076d31d60c683f6982718dc38e8aa70c3d2ade25784ea94e329c455b8039007601fc0408901151e302c609869b14c9302e3bb8a5297830b741e18320977f0b4c38c4bb78cda2eda55bcc8f1782) (ReplayFast.packedGroup 6 0xc0c1b283630eae028c6d6479386be31943c94e0b801e21e26fec9ad1bfa25c23c9c51705ae0e546e587931b770b5c1ca8c1b0a7e381c6dd87589b970b5c1ca8dca8f27226c44a8807102e2aa45e9839106060d941b187570eb2071c05182a50afe1e4a704c07104ad381e2d58c1a9b9733ac44d8895100e205c6e54e05817e36b264cc57d0afe0b5c1ca8c1b0e76152c54b87a30f5228344358e050eae22a44538807103232641b24e0585ae0e5415283630d2a206c40388e2952f0b5c54b4d5f9abe030a701c2d7072a22144418acf100a20645548c1b19d60d943ac854b0afe3262700c1ab04de095a6ffc005018537f62ba88d69bf7122406c4df9887218426fbc4bd0b6537d621c84f49be710d427a4c9985ae0e44181879101461f440904c1d85ae0e5435e82a513be0d8c2f0865310361ffc40388a117a6238c39d81c5183a277254bc39104e62a5c401445b86be116c64c893514ea26726f8c74b0e921adc5214def8caa2c626f6c50501b603ac5d6898c9bd717442e7878a9933116c1af8c9913c6252453a48498bb6378a2c2c795109216126f4c1b904d1379e401880515521d642ba85051bca03ac4d74de5901e229c19188d30eb1378e350860a9bc30f0c4d84ddf85e60bd44384ddd843211546e64ddb811e024c11c4dd984aa1a1a209c4131055355e1918ce71aae0382634cc691271375e2d784069bab1a843a34b0d961a0c0a6e9c6a71ba317a46e7c25d0d0d370e1c68db18326101a64cc45b06be3264398895d14ea27e264cc45b1b6232646e189f89b9b0044006803a9b970c0c0a183649b8727d44c485171b8537162ec86991b8937262ed86a50c1d371e2ec8dc58c96182a6e1c95712460f246ba87570eb2131c2ba857f1b861c7431f864913e2284c4e64dc3910a223c40288190f3a36a616b83c9071a36a26e0c1d10c8a1edc5e94dbf82c213e26dec1d10bf936ee6db88a89b7307444f44db7900e36d61818db3817a13e26d8c45b193226244fc8db10aea1c8428280db1b66197c4f54db38e4a0b5c1e488b9071a200c4028a1b10460c8c68589af069625ca6d8cdb1162a27aa6bac8af0f3a229c40c88a9100e0b5c1e4838d1ae936c657689889b5f143c4e64dad854a1eba6d4c30306ca101468584070146050416280c30f7a1ec26b9c0a31ae532661af855d0e9636a43a34a758aba1d2c3a3829317de32646d5816100d229d429d80b11a4936ae2ae84f89b530a4c6d3c4f902c20eda635c44f0caa2d9a5c2c7ff115d0e4616b8390918f141c282845308a2169c042821e88b73564463845b13c627444ee899505ae26044f283c911720e345768803102e2aa41b283630eae147c12a86b90d361ecc2e5868691a715d4635445b918e356422d88d312ee265c4ce89930af20f243ac88a9115e2f643ce8b85133619146c74b858e4a2e140cc88f31a9e08045898998970b24d4203838b1709367e277878e9b1f0f2463848d388b6231c6ac82d71b3e234c4a289d30af20f241c68759115222bc4038aff0f3a0c046c7871c928b19144a24da38d2e016c43648d39ab2368c4e989e90af2349c39288a9115e201c5ec879d07920e34685840517a6234c6d2c2291a9d368e6ac8aed05ae15d42bc89d70e4a141406d83c911720e3440188051436208c1918d0b134a0d2c4b44da18a1e25ca6cfc2d708b6231c6ac898312fe15e41e4838d0eb222a445388af100e2f6457f88190f3a0d941b18d0b023204746cf89870e3a190c31b863512fa26142f08d8c9b3f257c1c682d70e4a0d2c2028bd3060625e413a8ccd03962a726cec0eb1515366e4a7891b1451361e0e88bfe989f19244e3445b918e356422d89da9167143c4ba445b933e0b5c4fc898b12ba249c47689ed06be313c4fb88b9071a2024401885910c62c4c58489f308b6273a433cb99116625d41a589b088b71c8431a81d10b9a22243d985f90d1e127c5c284ef09da1d1c0b283b704d6116c34b861f10ce07ec3c34bff90aa20142fc8bff0609313e4f6898b1a7a251638e8885100a22e2463c8c7189d235e0758504918f231c6c3857911ae25146be89d89b3313b44154d9583fe07ec50748c7918e361e477895d1afa27e26bfc38d0605231e4638c4f93c6236c6bf4a93989e1c72463cb15118e27d42ed8699188a239e28689cc918f239c46389351af9239e6ac8d871b2a349c4548aff11ce322c6cc8439152613d453186b70c220a3c3a44d999a82365e31f871c9b2b18d46ca88a915fe1c74473c8e712aa35f26cacd591a4d361e6ac8d8707921d6445488af100e2bfc3ce8d851b2717641c686ab17a607143054d85871a26146c28d919716363e11784049b1b284c5458b1909b6062c2d34d8b8c1a182414881ec9b132dec06c4d879ab218d41e4875911522bfc3258d858e3a27ba6c1c0eb06710e461c88d81839a0c026bfc9491afb1a846be8a630e8d35f635b85db0e920a3c142860f0d0e1a2c21a84d516ed35ee3ce88ae9af30b145144d7787b228b26bac30306ca342c2038141014605ac6b9c12101861ef43e74d7187b20c8a6b7c5d90c9a18a26b6c439139d35ae1628a9d81862a743dc4d6987ba0f6c5144d678186002c3df4d658c6a17da6b1c34b0e49358608e8a209abf1ef43d24d5d8cb21c8240fc94500220034007881e9ab70b5c4154d598e621ccc4ed4d578f8a)))) (q (q (ReplayFast.packedGroup 6 0x26044f08e3d0aea236c4b588d7134e2e447178a130a0a271406d86490646287438e48db8aea278446d89a707b22dd4717cd7713bd2dd607b8e3891b715d407b89e111b62dd42818505088e03c47174e3f8a6e388c27c4a6f85e629ba5d0c38b174138f63988d269c7704642914e3994262dca57dc73115f6349a71bc187017538d6711853a9c67061c29d4e318f4e1f52717cd2d1c5b0bcc715c5e90e31389e10d86329c470554058802695f71cc416b835f0aea15e457d89f513ae157429b81171c4e388c714c2d7071a342c1b288191045388e2bc89d70aea37f471188051bc9389e2ba857913ae157429b83d91bfa26b407b85051c4e13e257dc51115f5389e0788155004d2bee2ba850d15f626244b989cd11ae284c4d789f107b235de31f82010e3a28746a74afb8a1a15e42ba82d706be35dc4bf895f1a82388c46b8a1310062ae44bc89851436223c1ec8a1715f60c826bbc5750e6235dc38e863f0792389c4e18a1313a9389e16b835f0aba388c29b8803022e205c712c38d06c935de2ba82d706be221444188051436388c4b489c311ae284c4d28d7713a9388e2ae8bef09f214dc05e8155016204dc181807907161a9c3a64e198c9e2c625c8c3d911d7235c4d348298d421d322ebc4a10f45116e16b8393172105ce1af845b18ca175c4cf8173132a264c2a188291c2e229a414c9951052264a0b9c5d708b60d7c632899f132a145c70c88eb1152229c4578bd9159e206470b8e25131a15342a5817284e70e5c39d827306c505ce1ec82dd126623143908e2314160e3c19187cb02e63272712c79d1ac6386c4b04e23872e1cec349865f132d385e5678ade91d7175c22d835f18ca267c70c89951c2e265447589611c432b7c450879d1c35387e34988909ae30b746b84e1b8792383a475cd63131a0f6468e8a170aea23ac5678dfa9c33175c22d835f18ca267c70c88a9114e2bfc5678adf0a7e386a70ec51112c1386e4cd8e1b12ee363c32286491c39386e4bb85750e3a18fc70d4e198bae266c22d835f18ca267c4ca85111c310d9e1b1836705ca048270dc9990c92284c4c84e1992c238645678e1b1a4d38764cb8df51321386e2ba88d7131a0b741ec8de49c33265456f8e178b56349a70ac6350c8a18fc32489971332380c4c84e138c7e080450fca1f0e3923ae39e8739072e0e644754e1189460362707c38f1a1537ee46b898d19330b746f24b6d926a0034008800f10a123ae4ca857d0afe1a3c49988ff118a1ae45b68a0d0f461a444cb865f0bb623ac38c4b6d8d721af44cc85e10ca61a1437f8b61163237ea480cd4f1319175e22d85d71932262c1ca8d3f1836226c57f880713ca2f4c47181c513da240458a89f692031c7428686350c7e273c5b689f2918f03ac19e833905e60bd446389009933175c22d835f18ca32644c0897f07921e4a64cc5d705ae116c1ca835f18ca32644e883c91c1e200c55c8817155222841b287590a36306a707c3c91c1e238c58a89dc9c1f274416b839506be31944f08dc113ba383c60d8db71006205c7084e0f9136225457f8aa90e3a1d5c31a863f0c921ae42ed8e0e9c232aa41b2851b0eb1383e4e28b1913bd380e2ec8b2a96db10e45b64c998bae0d7c22d8c650792372c3c988d5121e250c7018e0f13ae38444018ab91552228464c87589c231e4c4718b1513a5383e1ca8dc10e3a274c28686350c7e270c4ea8e0d8bb23632704c43909f535b60af8114914725b44d489c71b3a279a3c9c5430af2306c5ac87588baf175c4c5895b11da279428b82d708b60e541af8c650f26372c3d789f71ada20244018ab910b2286c40b88a106ca0d8c60d873b04e6152c3c887d102e60c8c4d88d63114505ce0b980a9024135b63d789f706be31946e582d7072a0c0c47189ed1b6e226c44a8bd9102e0d946b680a312ea030c6b187b913621f2c1918173024136de1ca82d71b5b0c0c05e8c1d183527fe6e089ed05ae27fa60ec53f09f11e4e2eb898b13ca0b5c22d83950f5e27dc3c9889b100e0c0c47189ed183a25d46b6c0bd09f610e4689479393161ebc4fb839518361e4c4048859183a228e4ba853f1146344a60ecd631bc1228e27a84251bea35744f688a313e52a5e2e6863b0bf11e4e29f87928f5f0b5c1ca8dc113da1ebc44d880713ff0c0c05e850d1ada13ea3d7c3951b8227b460d853f0a1a37d44e7479385ae36d2151c2a304ad175e28b835f08b631943c98981079205164a388d912260b5c1ca85d713c2051444d8895100e205c554830306ca1d5c3ac8af10286028c60e81750f5d210e1818841900e206a2ebc94711b20b5c1ca85d7028a225440b8aa906ca05d43ac414585ae0e5460d873b0a7e128454b8db70a9e206c0a283648a9f153c3c888428baf0b5c1ca8dc113ba175c44d880715fe0c0c38e80bd0c9227fc27d45d7872a37044ee894711b20b5c60d873b0a7e36dc40d85d7029e0c0c55c888f0e3a19246fa89c48baf128416b83950a9e210442288430f96016c1c8827310062ae41b4888f02421c740028007015a18fc2eb87b28f27145c22d835f18ca0f243c98dac9c0f003c41e4dad918224bc16b83951b9636b43ac88a9114e201c567881917a60c0c60d836506c609bc0d580a30a961ea43c887f30fa238240904dad9b9623ec49782d7072a15fc2be8e071136225440388171552) (q (ReplayFast.packedGroup 6 0x393621284f49c972abc54b4c37887630da724c8850e39391e70083628fe31fc41814e458b0e235a435c7a910d51ffe3ff88a09c87047408c80c29c8313e427d85651c63118c20b802a9c53154c27c4e198aca00aa70ac5930b1e3732702c02f0066245c701c1d104692b5e35a8ad69bcf376c0e8894a97f3379c04c809d17f217226fdc0bd1bdb159c27c4de7813202742e34ddf8ace1d2a6b5c5d91c3127ee6bd87589203159c6fa48db9172274a29ac5531be905ce2ba8a12804b0d7c0b98025133e25dc4ca87311ad6236c1e48ddf0aea15e42bf857d1326240429a8de715bd14d629f84f90a0a13d428180af1c7e03a40698105026e36a429a84d109d524061e48731126623fc48087570a06113c4cc86bd141a27ec6f3c8a1159e1e7470d8dfb12c127ee49988c506be2b7c6e9853f0a9614cc29b87a3091209ac4fd84f89bbf0f241c78731132a36c63ac88a7115e2b3c3ce8ba715bd36a63298726974f16c42034901914e2b3c56f854b0a7e1cc41c7873b1ba622bc3ce88a917aa2f6440a83c9126623143358df5132e13d434984250f4636a448089990c76173454b8ba70c39240633586c3120136a61e4893311fe1ae448089990d761af46d88a0c920322ec2f0862b1b5207dc4804dd38a9a0e6439e48db91b635aa6e5c8750d7d35ae0128173133a1df46b54dbb833210226b5c0251ad626726d6c5d503f618726d2c4f51b0b10646b9c4a5005535ae012899b12ee35ac4cb8645004a267c39889950792363c38e85750af2220c4c98a1b0aba14dc6d58ded1c4535ae012899b133e26544bb81731ad6266c39889951bea15743a089931c2a15e46c74d6b8a1a2642606c511132927fe1e48d0a91df193c7014025828a00944ff47af981a16ca012c98b072a0d7c63289e5004a27b40e888e310122ae440288591142208c60d873b0a7e1a3c3d789751c1e0f0c28789b109ea273c212842f152e377c52b89f28f5f14fc4778c1d09ea03242128a9713e61b0c2f08719140e1a1c0df88fc804b262c3d789f7072a0d7c632895d13ca23bc16b802510062ae450d88a118361cec29f8d3f0d1e37d44e784f90a1e13d44ba843508760324069887100d2177c0f0860b0c9a27cc12e87190d16377c24789b10092080466c8506804b262c3d789f715120e5416b8303017a38244e789e50cbe143c60e897518361c9c44d88a106962f643ce89b1004a0f0c6d247af8f5e27924ffc14502e627e43be89fe90cf157427a402592ba2e64205886712ea063c08a8b3b00492f7e0cc80c293ff05144f2898b13ee27e41c68dc113da1aac5e98885100a27fa5e9c71d0a1a18d431f89cf1c0627ca4ffc98b13ee0e344ff4b75817a13f2530c50d139d297e0e28a60845715746fa41ad8a2227920a2c173045606b44c0877d028a278a421ce31033505161e483950e620b5c1508575028a141442180db1836297c44d88a1134e201c3ce88d70606101c07f896a85430f241ca873105ae0a843ac484385ae14fc28d84f906ca02f44214b29900e0c0a57dcacf101d2a765948c1a918f19ac393479396520c0a0d6c1ad072a1cc416b87930af215fc1e488c71b9636ec44d8895100e205c1818d7306c9231e3988dbb11421e7470747938e620f243c98afb0eb1203635d8443101a2cc2461cacf1bc921ae4358694854322a44538807159e36b2137c0bd1839071e3268726835b071c4c4835f035a15d42bc897f0aba141429b84f9030602d471180d3026d06b60e3822b0792230c398835f0eb222a445388af100e1e746c8895f16ea25fc0d689790696235c46380eb0a0e325c6c241ad85ae1cc41c683c910320d9408e811906c62f7c5e98303054206b41378a9c97df0d2c39341c78e620b5c5f78dd313b215e41e4838d0eb222a445388af100e20643ce8bd306060e441b183651b2210140e38119023a35aa6e9c1730efa08aa6d4c5e10e3e18ac196871897df145c1e48bef15f6255c491873105ae1d6457885750afe141406d8dd312e6235c4d783231bca379c50d8819104236a26e9c7310eb215fc578875712ae248c28b82d7071a364471488251046201c40c845b060638141b14bef8792145c3988bef15f61d5a5f7c5170e620d7c35c8afb0aba2fbc3ac85750a6614dc27c84f5094a106471180d3019227ec09b805f1ba601fa719ce330a65236e46d81729c7710e43308d938d3218225c8c7bd018508ae0b9822b11b71cd43c2422b91b622a44038aff0456278c4c089e10e3a18d4322863f13ba364c4ef422b91b62e44115898713ae38343988953123e22bc3ce88a7103222a440382d707220f241c68dc31b520d941b18bd3060601d408c811d038e2a7271cc43f1409378e32585d91bc538be2a28e3a9c1b22bc3ce8d918792228e1c68d0a84572e4446d88a915fe08ac4c4871d0a1a18d4322863f139a27ac70689f08457236c5c885110456228c4bf4d8589ae169a451c8af0f3a229c40c88a9100e1cc416b83c9071a2e2c1b28363080a0c0c13a8119023a0a6416480c30f831f043fe422b91b622a457f8511115e1e74403871d0a1a18d4322863f1b2208ac4d583d91b0908ae31f86450c6a2f6440382d711460f24190822b171536464548aff115e1e74403831d11460f246c24d75871a3642451cd9311452e4628b8afb11b52dd628b8afb8e6235d246dc2d715f6) (ReplayFast.packedGroup 6 0x9e42024f818eea1d2a5f6c7971f02106c27c85e9011602bc28385db129a01f403d80790f2e13e47c0841b0bd2022c0678b6d0b962fb44aa85e112a218dc212871d110a21542fc81d11262017c0f980611ee2026c04b843f08c6304c0fb824c9f031e5c27a4f7f8782342a7bec191080d3de609a83869ee70e7c1814f6f80f601e403e859b0b22207c2a1894897db3dbc030879709ea106c2f5802b0cd63dcc3c189490eee25743be84f91ef22fb42f4808a97db2564394807b00f2017c02e807d01620324067892d16da0efc0cc839f142a2fb47bdceeb080d3de604e809b00f201f434787030cfa17a404580b1015e14ec2d385049eef04d429d4bcb97963dd65eb87569ee71c843cb80610cbe19ac7b94c07813a026c6034f7389ea3dc620d802a9edf176c4a64f6d88363c9a7b5c099012e0d0c0894f6981aa13e27b3c5f90e220c127b2c41d0d093d8e1c789a099670eb46594d73940e35ca7b0c33b1dda0ce27afc2670d153d5e18b831302c23d5a7aec2eb06263d6e1d483ab00d13d6617685df062e0c4c305860d02c212cc7abc29300d128fe2f48675052228fc6514f5587d21b743b74f538cb62ac27a8c34f06a201127a7c59d026214da7a6c4b502ca01a26cfc4ed1b3d3d2e1758e908c63113c5458def0c6224a407285e5007533de49c8655089e13a467b8f4b1e9a2a2c509818b0b1e3ce45bc8019015e13e27a6c9390caa13a467b84b10ad22a2c5098069031616d42c78f3905962dc27a5c017083624a4281862f0d9e38527a4cf450ada32243538f47875e1d227a2c74b14961d1a1dac6a7076a1d2a7a1c815100e39ec2fc4f4189d216fa79fc6571e7b084c3154ba58d222e9279dc4490c5d3ce649c800f001a004400c4f3794262a2c0c580f49baf375c2d5873c9baf22843ce8dd69e6b0bb41778d2c9e671d5c5788ef3053e2832798c2ef0bc20bb447e82e905d634c420e86290c663cbe32b821c9e5b008c01085fc8be317c473d4f2b819e035c09c4e979d2e14da645c2d5064129d66458a749d1b322c7464e159916385272bcc8b1cad2b5e6458ad699e3322c6784b5d99162d72571cc8b15c53a066458e809be3322c6f84ddd991637726e6cc8b1b9934ee6458d3a9afb322c6be4d37991634da6a1cc8b1a85020664580809a6b322c69a48cf9916233a03fcc8b00fd00e664580388107322c041403b991600ea01ecc8b007923f664588fc94c7322c5314b3599162cd2644cc8b1911328e6458ca299e7322c6794a439916290a53fcc8b14fd29366458a4c80d3322c0344a35991628d2353cc8b0d4d292e6458a4a9e5305940ac83849e4f12cc0154f25894a124a75ac2851d693c8e142868a9e430a0c1344f1f85aa323e647871c9e3b0c5418c834f03dd34b66458d2c9e3717843194f198eea1d1a39fc39f0e7d18b62f086c30c59073e0e781c914412ef6645803b00720b4c16a82d700322ef441c4f1783960b641824f158d361bfa789c0f3067132ae1a48caa953b19b45464a89953a2a22788c5e10db23aba787c7730ed13c3639d870b0bed3c2e32b8b229e130e6c0e983069e0f16742824f058092142a781c2c7039e08ca780c38d05ae222277fc5830eb13bf6079833e9df7155c3a34427884e173c2fc4ef98ee61daa731c65b1cc53bde29984db0d093bd636d859f0edd3bce0b781710eb13bc619a850a9ddf1dbc373876a9ddb0aec10f4eeb959e208a774c1f7067d3b9e10f833e85370a9c14d4ee5835e06a4180429b85361012771c0a114413b863c18b129dbf17843164d818736360276ec39b060209d613a84049db7043474985049db3195c3154ed78f4a1f640eb4ed58986186a636c883143631b2769c2bf07f13b4613283e907113b3e1cf83cf05aa22a4457880717b21e7418083211d9b08a4765c39f08092e3e1e18b8e9d931d6457885849d8f09941c44ec5831e170a761c66d06a90f863c9873a82ef0f8419181770eb13b063488dbd093a1ce275fc0a3023d3af62a984fc9d770f8406f83229d731cc41ec82dd1552286c68e88d30645370e1e38dc29d6f1cc41ee8ce2829310240a484049d6b0dcc1344eb383a60e6c1804eb187be339c3ab4eaf84ca1a1a756c3cf06413aae3988c3c9d531ca45c34bb58c8a07445da871c9d4f06340c383849d4b173c2e887869d470d4c3924ea1810e012274fc6291d3b18bc36c821c9d370454088817d0349297635c8a5c9d331ecc44a4e9789a614ea74ac6dd0ed13a4e0c081a49d23035418a4e8f8cd611e2746c3b3076a01a25aec7490e8e182c0b28b5c94eb29d42ae874b0e8e0ebc1d884b300d13a261478e889d1704b429d4e8982ae0efa743c383050a0e22742c1e90c153a0e1cf81d11cfd3a0638c80b305ee00f273fc815100e39f62fb8e7b8e220c0273cc5bf0b9206040d14e7787ce0e0273ac75f0e6626da739c75f136d39c64a4800f001a21ea5b3c5e116cd39be1d286930e7539b61a283369cd714fc27a4e69830603d2733c4c302f22832732c323054e0c92731c2150692093a730cceb0e1a338272fc0bf05b60c0a72ec39f100e20541838301018202fc38882d90bee17e43488693084e2882571c4f909f605945714e5b808611d2698c7171a613966322871c9caf003c00880389cab16045984e538b1e13aa6dbcacf100a36da728c6490e39393e28384d709d5))) (q (ReplayFast.packedGroup 6 0x30160308c0512b923c6408894911e2023445b839f1cbe39845104c1185aa0c925f5cbeb17432e844aa4beb80c22f944ae4be985d2295a5f2c77717d106a62e881a90bed2f2e28889549743204428889488fcf1b2c3f34b9d8d7a2dfc15388be8fc30c943f08234971b00540134a5f982a1d5a443c66d0e4d01860308a5f0f2e0c74408894917da31a4287894109ea10bc4434a5f80c220444a4895514be2544288892d013303ac04c4aeb84f209fc20540998c6e1c74442880510aa173404c8097011a01ec03c88b700fa04340898f6b017a0d1c5b68f09126207445da8a97060e127c1ce839f1b45297e4aa806110222524288850d125a36744a0427784ee0b2245fc5cd0c3921861748e6c8e3f0d146d4408b836207ba030c939011624c438f885712a201844aa8e5911062aa45c64857879e173431d82010c3a21944318c871156309c7564061985e018238fc061011624c438f88a915fe39644aa877d18651c7e3cb893900f601e4408894917da01f45b2881f0e3e1c2c5a885750a6614dc24880b90e311c7e38f89510d72215c5f5806090af255449c808b12621914030879700f601e403e885716da07445da8ba11e3d215e42b8731127a0eb4524485780f201ec03e881112922d945ce881e8e3f01e403d807d1022252449c8b65103e018435c808b12620f3c3a783f917da0804619869b0efa1a1434389550922304462f88831436322c6a7893515d624f2030c939011624c41e7881112921d3c04e809b00f601e403e89590e52018443087030e0a18d43c287970ca61c7c33589511282173410088570d761af445f88a916ca2d4440f85750a66316c28148bf879e23c404c8097011a22dc5ec8bd51d5a0c9c30f82df05c2036c22081130f1e24b406f87b090af194c5e5895080c325643948939011624c41e78811129223c404688b70d1e2184030895518222214441888f159e2aa43ce8baf0e7633945a88af102a2152c2d683a11af21022030c939011624c43478be5126a20444a483cf0e52218403c807b00fa316440f85eb013a026c030879714be1c1c3358857117d2f960e882d5073e307c6614a5f80f201ec03e881112921a3c62c8a5f103d2e765a885751905218635c86c30eae254445485cd0c7608044304a5f8dca297c42bc79717da017400a84910a661a3429d88571a49297e5f68b9c811724e45f6809d0136025c03d8be50d72022c4aa866d0e0e1c0c3be868f12b2297c49a834f04a2310c1128f310e3131662a18b6516b22eba52fc3cf14be226c6614c438136025c12981b104a1022e408894912722f9435c8c1111062aa450d8885100a215438d83cf0e9e23c404688b70f2e310c4a885cd0c6e1aec35e8c590cde250404589590e522e946728b510f5a375c1d083a31415022e03c807b00fa20444a4893916ca207c1e7874f07f22fb434d86850d0e124462f85370aea2d443868731064624f406d826715d6022c5b682f9017633241c14c5f80f2017462f801304ce04da62fc07b00be022c09a826896cb15e45b24c5b883a012262cc811013a026c38387030d361e12621cbed0cae18ac0fb8bbf1d5930465f6871d0c6e190c4a88def12812f9604e8097182225545c688a915fe1c7431a8be4971b24e41e7807b0e9e01e41fc8bed00fa1d5c5bf875b1d561c2c39789590aea24f440f87970d3614cc29b8491026a02e4045826719661a1c1c08b6d0d860e2c4a886370e3a3c7c44581c510c62e340e14c1192720f3c3cb8c110eae1ca44ac877d168d30463368939079e22a452f8ab11269297e5ec88070f2e026c04b82d5191607dc1268a5f09f12fe63368ab09467196c112824890232fe4621881112823e6c04c809d0b823e644ae8df5129a3e3c4ac87290aea316421f8501089e25446088c130e3a07dc4418aa916a2349c3ac8939127a0f045194c5997f220444a08f9b013a01f47c58bed012e018455b847709263432408c811127a3e744aa8c5905ae24d47cd8c5b09f131667ce895518be31627d1c14b080d317e7c78959102224f43968bf91f36027404c85c10aea3e8c4548d2718bd3e8e7d189391f3a25547c78959102224f41c78099012e201c57f8fa50e3a0454324834712613e8e7ce89551f1e2564408893d071e026404b83c305ba3e8c6a28825100e2f6419180db0a2624b40868fa5817a0c0c06a89349f47204449e82dd07863e744aa8f8f12b21cb47cd809d0132023403d8079116e01f47cc85c112ba15d42c38d1d1bca207c4548acf10322f6457f8adf04e6333472885470a921e341644fa181f6101a7cec78317f120467ce80991f3602742e085751f1e2564394881100f601e403e84f9017a1d5445488071f1224e47d08bed0f3d331e27c82d5198d3e865b68f9f873e224e16a830290231ae45fc878312aa20447c789590ef625745f6871d110a2b3c449868f19861e7c49a48938d72224c22c8bed0d0a35cc7cd84f491271ae47cd807d0d323e2c44984f49023027404d86350c8620427cecf9912b93e6e2a987a09d9f3b3c5a84f99813a02643cb85910b813e5e34c894c97d3027404d86cb17d1320e5f685370e320bac6414f958e521d5205cc0b919060bdc0454f938e5a0e3c39d4f91874210127c7c78117f13e362488532940719445014f8b813a02642c385c09f130bc47c3cbed0e313e1620f80489f07) (q (ReplayFast.packedGroup 6 0x17400680111a593e663458685057209a27cbc05d001e0034008883899e301741da8cf10766298a7c5c6851f161a227c7c7bb0f853e2e2f482b704d133c602e83b50ae233c22b0c05d0ac2158c7468cf0876b01741da87469f13017421c8df50c12183448884b5052201a27c3c2010c82187a7b7c717031638da7b6c4d1083a124a7b5c05d091201a42ac81270a6d29a632e8a689ebf03c419f4f3f83ba34e2798c6e10edd34760c18d1c9e43170c37985c09d7f056c0d14eb5857e0adc3434e998c9618aa74ac12d070d39f62c78e778896140a128c66f04a11f6e62f81128faf1f6c3eb4e6d8a4e14840ba8ebe9cd307dc45f4e6781de01fa730c189017513262648e109cab229c50b432987b20b741944c198e523062717c025131d387e14082d09bd3083c1274dd3843618aa6e6c28f070128fe02e8491091204b409a8069147e02026cdcf931b2b2d6471e4d79955220043ac87550a420aac26083ba9acb1ca45a84d33931e0b744c64d279d321ce2692c9b903a225ea48cc91912f1347605a81369a1b01743b58c410ecd33264c68961131e331e1e18e0e993b01740068e56990703a42824c6984220cda62fc1a5034e056c021811098b705841df4c5386920e240dc821e989b0fb474a4c4b8b462b92621c05d001e0044006887c9883062421e42518086094261fc2bd00bd30de079850480bf017402f4c3380ba16946a3800f001a3ce401d8039067d051617e8144921b0bd44864c2f80ba05540344aed8e622bb20e7c021039d09ce3968272828b1d3c0a24c2980663652603c8e11b352fb63968dd297871ab461b4b698e6638ba448c63b11212c5e26d8d3281331cb404c4a338c76387a4aec6cf1e7d25663978e5492ab00d473342178bca085a4a6c7311a3925263988c9c928317a47af493d8daa3c6a49cc2f11ced24d615a8de8925b134462d46018c023db245bc1bf1d6906ce0d98f20902302d4734479780ba003c0068011108d026e5b4809780ba0034008800f11f901f64c3821513dd01ee02e8b1680bf003c6e6405d8f2e017c4a0805d1bea253203cc3d91a9d017e02e894d012e255432f805f127201e459c893480f3026c4088959073e025c4aa8bc317da01744a6865f0c1607144548807116d017e04b895517862fb402e894d0cbe182c0e2881112b201ec03c807d013622a4403805f16da02761cf8c0280bf025c4aa8c2900be24b204dc81112b2025c4aa8bc3180e1ddc4ae87290136027402e894d0cbe1c0c35c8bed1d561d5c49e83cf1465204602e894d102225246208c4c984f0f3c1008c8a98470bdc38c4c0780ba253404e809b187d2ff616d80c297ef0ba4075834306752f960098026978701747cb4a3398fe24e24a8c8a50d0d24c632f8ac887c31cb41ca83e091130d4439347a18cce02321b6c57d166106ee06a834d062d02661ca873a812f2044625408d86a61c9a030c3cf1915017e408894900ba25346298bfc80bb3e1c5e1809701321e5c030895d0ee21d2c1c587470d1e01f403d807916da2fdc16985eb00be01741db82f706da07cc0468931111233144a84097813201844ae877712b21e8403e807b00f22db45fb82d3013201844ae85eb00be0e7c0dd893d05ee07cc046893111122f944a8408d81320234496809b012e01ec1a98a3304a506ee1cf8bf705a60264046892d0136025c03d8f931136201c45c8301126207141a982530492196c0dd822497ef0264046892d1ac60264030877712b91cfe0d981ee813301844ae873f0ee602625e1c08d178624b204cc08d125a2f0c04c4beb81aa13f204cc95917ee01ec03c807d16da0e7c39f89550dce2fac046892d102225245f6850d128219bc6f7893112a2074478f809912713016133868697ef2fdc5f58955011a24b44088949013a025c03d807900fa1c744428855159e14345e1894116da11e450a84250e1617d25fbc06112ba027404d868f0d8a1c0a5f5c9550c6a18dc321895112822f2e2278b668e7f1cfc31a8c048e7f2554046892d17ee1cfc5e1c7971ed11cfe4ac87a100f601e403e8b6d073e1c744428855159e201450a873f0e161c3429f85f506062eb62128b7497430e7c0e88e8311363c34478c8591015227610683368e470f0c5d640b990aa201473e408d81721c8c4ac87a100c225744088949011a216428889550f2e2274287894109ea1c8427c872508c6140c2838f6f0b36308c39c8f8912111e860308c0712b91c8e030895d0f2e02e4046885b0f3a20444a4851112aa1d1c3a5838b0332101c1e087690f420eb449e86e307862f0c39147a1817220444a4808d0a22255442d87970e960e2c55c807b00f201f45b688f103a21e8449848f197da22de5df83008f43023442d8ab901721c941a48cc7127102e60308ba112b902365f589510b9a01844ae88111292023405c8777179502e6030895d180e3594602408d80c225745fb8959102225240cc8bed011a01ec03c88b700fa309c38c8c2f16da07440e981cb073e1e84619853f0a9615343d187f7183e20944118807159e23c420680b91ede14da619c39f0d8a1cfc450879d080e0f0465647a1873e2fb438c82d300f601e403e881f0f421cac6d983e0985f20444a4819905d60ba449e89390e5a0e3c1e18f7b0e75309e030895d180e2e863bb8ba0983f101c205829d05912fde0308bf712b9) (ReplayFast.packedGroup 6 0x42b60589092a157019403383bca15320542fa50a7873e265a851c1df052940e681c90a52146003a852c18d030a14da851c5e91d69428628889749af735ec70d509f85ee0aec84ec2610385426e72c898aa133319439889bea12f262c4f989f71c2626c25a0c819168140e62f4848f0d0a40e42995095804a26fa849c155026d424616b8b40a11f277c4dd8999114625ba7e3cfc713014236168908b8f0a1c12119c2d5046542262f28718a10f0b54709508580d2122469a508385d61a1c34e8cf31d2b3d6c74a50818312060c1c4507f85760fe2553c55f09f10f5e31b88bf154e1c721eac3d507ae283283ec5d90a0e141426b8f84a07b003c81e46b387661acc3a44dd58aba375283dc6c70d92327283cc7050dfe0ab4140866305a141de0998536a0eb198c7ab50738e320bb4177803ca0e31c5c18b506f81de142a836c5e10daa2c62835c9fd01aa13e42588a631d1a41a60f2831aa0cf140c282845520cb03a464e50638bb219443154d6182323582810c44f204141860ab813a80bf169402f46318caa18c282fc77319e1407607280ba80bf168c02f40e381c60d7277ec2f505e634b272bc5d90c9e3e223b0c5a50b461d8410d8e570e2e0bcc82586329caf086c19f8efd0a02085a3b0c2f5001a086c7af46df8ec21b7c82f4761802640dc3b083ed07de40ba3b0d03705ea1dbc3138f5e8dbf1b7c3b7901d1936412c28546df87da0fbc3b086df205e395c04185e320360cd43194e579cae188a82fc76b0ece0fbc80e843d0a1141761ca809920b71ffc1b2505985e601fa676c0eb0a1233b43b383ef08793c3e3698f0ea0af06641cf8c1ea0ab084419f505389f62444013505184220cf280dc01108a2406a76cc6cb1db1413e2488684a09b098c0e1504b88a600f280ec0f320393bf677e833f1ebe4074824d025208600e277ec3ef1df9411e1cf8406a08b0d1c492810c94071764501504388a618ca820ca8b01e2409255bca13099a2ada81fc2b10e0940f6006801110e140ee0c59034a073136c0c682bf001d40de078850aa06b1b343678c9c851b1c1c37f828d05a11f663ec87a4a0672cd4381503185d20d0464f502f88a61154006803c8dbf08642f2800f0dbe340a7efc2e906823b8a311cfdf012e188c285502d843637742855007871e383c8038822a0571b6c3b7502985d20d04634502780d210ec27a50258bca178c01c5023959e32fa810c65d1dbd407e7d584f8a03b1b7c3708c9ca037351c285501987ce1dba7b5c58d1ed5405e36482cd0e05405617782ed10e13b8e10a833a8df71bec37782948faf13e427a8161096601a230cc5370a6604b4244806883af0e7c14d840506023b7411482090fae075a2ebc729079e18642e98ee284f30e7c3948825113622a4765840719862e1c13c8f330296175a809c34b06920112808c3af19dd3e062b38f80a01f19c4806c3490e4d402e3358ac89dc70e7c16a87571152229c457880717b22b3c3ce832106462e1c50a8edd06063b940a784a11dc540266ec8362a00f2b3c55150058e660e3c1e48adf1f26101c20285470a9209fc3d18f32a0071524514500184c6003a2e1c5c10df2170a7ffc4e30b813ff63a68ffb87623fe61d780689fef1d2c3a383b115ad3fd63b98ff1179e3fce1d78a629fe31dcc7a24bf586262fd418c4fef8f023d227c1c26703850eee3ab8af1077509fe13f8f8284eb09ec13a4fed85be07e47564feb827201a40c283af04b60e027f4c6a70e993f9e36386c900192a8e28b890915453f9606484f89fc73f8c4c1863f13cd3f8e31b864513093d364f586451311017602e8f4c9ea301747a84f5d80ba3d727a4c05d1e913d1602e8f449eb301747ac4a7580ba29d2746c05d1d19385602e8e149caf017472b4ad780ba2b5a5aec05d16b92b8e02e8ae29be301746f84ddd80ba377269dc05d1a7535f602e8d7c9a6f017469b4d4380ba350a69ac05d1a69003e02e800e801b0174006401180ba00426a3c05d1a8d298e02e8a62966b017459a4c9580ba3252644c05d1911328e02e8ca299e70174679488180ba2202521c05d148529fe02e8a7e808b0174022404780ba011a21ec05d087901a602e8068946b017451a46a780ba1a9a525c05d14953f8631b81d3150e09fc1804fdf80ba017c0068011001e00f476f4fdd8b9a18dc2fa4bcd868e2f327edc69b0d113f6602e855f0ab601a27ebc0d51fab057c27c4fc3868603547e14fd3851e07ca67ac2f11586164407880f30ede140c26c8c9d19ea0ae41c4815702713f461a38d829f9f1dec6764fcd85220c62705c05d0022382a618c05d0b3e16846184fcb80ba3f2c2d285a300193f2e02e85a50b46003c6a388789eaf01740f48e850c1a12cc7ab4fc98e220c927e3c9a70402277a7e2c78316113d6e02e8f5a9f873a4418b8fc1851e3efe0b283bc9f7b0a4c148831a9f77386c775ceeb1f253ee63dd87d29f6f01743538686890b01740348a43090a14ca703c05d0022381a620c05d067618bc620862a9f6b14f455285331f67056468e4fb18a0a3ebe05780f499eb0fa41c082b90edd2c7e0c68cf487fb2c7c54b4233840218ec2e681d10bf2214c42d8a1b0fd22ae4190823307fa0c027d6c7170c5e24a415e821c9f5701742b2856900d13ea65eb88be9f4f156c29d4fa59f3a27e439589da9f3b1ca439789d89f37))))) (q (q (q (ReplayFast.packedGroup 6 0x13e488f8f97801a431c43447d98fb234ec12c90da95571ae43648fe7001e3e5c81e8e071c1621a45558eaa8b8b163429b910f02f61b9c37485c4a29f0f3c6eb514d81a613e28a5c0d3203d3bde2478ef6a2930ba41a08312a28f01a406b901ea28b167429b5143891e16242995141808e0d6412442a386d20a8c1b2511b8e5a446a893c00d0256449c0344a95952a23121abc6c507f632b2085c35702151f66031812b010209a20eac7d903a944fe16e89ac8fe31fc438e513d8b0e14ca89dc35b1195447e89c848922161a1c12c911ea2731a1415c868aa187154c86151379372285c4d45135937625344d551338dba3532898c303132d44be4f1912d8a2225ca895c1d9038544a60d2810ca24f1b7412c8686a0b30bd482c51238b0e140a88ac285063103b6076855d222a43cc25291171b55445688a846301da15745a3874d0dce10dc6d58e8d02c20edc6e89112a23b0f3c4d0511b872a0da2889c507221b02bc696510b8bd243a6800868681db442c2128635221a12c42798fd90aa600ac879846d0caa444c07686b9223619f48749126a237246403f81310a7a15d40c5912905de02ea48cc5e904ba1a2a076d1130f0a443c6e8870500fe0a04144828b0d0e1c5c86b831901b603b401290d5123226f2889c78522261b247f386c7001e21c443e883910f6446c84c838f0792375a889cdd10e0a0a0414482cb05161a1c3448717091e0c64890510da21a43cc2529111a22e13e2846ce330912021488785370316163405d91112119443e0938131222201a2071c33f066e038c01c510da22a118c88684f90b3a14dc0aa8d1d0a11443688691150caa443c35c86c91fce1b1c0078e070f2e382c79c883f04020f5a887d1150caa442c88690d507f618d421b84f92186445c2ba848f223a448c2f48683221e444c110806905960b02886d11508c6443488c5129804a26f44df89c118ca2a4a893c025137a26e44bd8d2513761c74892ca6b152d446e3648fe7207a3e5c88d8e0aa2471a1c88e9001223e0964890d1131885447e0348269019a020288ec0d7019e01a46e88871107221e488dd0991b1d4466283871901e217a401c51178a66442429d51159b0a19cc3618bd0a22700347038f971c162db441f838f1b81246663b871d110a220c42a8805143624644dc897b1a4a2a5c4dd491997462462888cdd100fd443e27c80d7019a31dc423883d107221e400c83c31c25443617482f305ea214443e883d107e20e41c78dc110f1442e885846321a1442e2cd91009a670f0c4d74c7798ee34ca884c1872159441e4d9850d136d44164df83d9135d440e1e489b8a203361401584b10a6543fe1e489bea1fb07444ce50db801a04da86ac9bf135e0f0c86a4ea1937e278c4ce88a312e535ce664899487f70fec86d8ea11ae612c487d50f185d643c287dc65f0cd600aa750c3fb1d42436e20d84190d163ad4503837d0a7a063486d50f984be1a2a87bcf791a5943ce331866f0055439e38c90d985f20bdc69650af8bfe1c6284bc9b1133e0b5484b4ea19ae615741fd90f30c9610e42ff855321b21e148578c7f21ce3a841fc50af811242bc81f50f590221422879cd73096200ac2368e3121b215742a983fb0f0a40fc87350f185ee07c286bc7170bd2435a873d0e707f243be0c4818d0a11439e1f285030b3242d600790b4a1b335cc1fd90e70bfe43647ec50e79ae612c471890d0a1b3097c51b50d18b36140a862c2eb218940e61be853c9a0b062464e4b1794860ebc6f843fb9ae643442ff8eb5162e197c1fd4b17802e3f9458b818d00210fee6b990d10bfe3ad42a98fd907f6063468290b487f7439c86885ff1d6a35cc21c84f31fb2436481c83fb031205fc87786511e0943be492810d16e5436675a90d91a0a42ca873d0d10bfe35cc87390ed8a561d9434250eb937a306c4cd50e98e323444177807ea1cf43442ff8eb51ae61c647f28fd90a0a062405b8d0500713f9600a84911fc9439601289c0a1c7156403450e182c6059418c5039810e40e286fc34121712aae5558e50a1bb0d0c85c50db89b6004286cce2d21b1341612e800f0bd2341286cc189030a01fc17a80baa1af02ec03f50d5937e26bc4f889f51aee2622869cadf137143466b984b11c6243440c6852b0b32430464e8506a1a335cc25890cf9c62140a81fc2bf207d40e604483fa9fcb3f9429e4c679d1a319a7f2c159030a04da6b9d0391ae63f942ff8eb5086a429421c90cf1dca020c434865f218d433e29b837b1689432601e8aa4a18b3d6c18c4fe5a14a35cc8678fe5207243142178ee51a5943168528ee51b0a432426d80111a593f968528d7320720afc1f190c5219236142318fe509f23ebc2834ecf8e523b3a867cd73207243367c68a2f219700e401e8508a1931a241be853aa18b0afc50380809ae735cc85285ff1d6a43141fb50c7801a39c2862d0a50b36430a683cd07001935ce85290c31ae640e485290b4a18742dc29b4d73a0720afc8608a071ae6020423190bea1830afc6a68f8a9ce3020c43c850d0b0e39c2772c00d09a63dda0ebcee503ad42fe27c80af0a0d42f638e89f697f70bbc5fd50bb819602ea712c2d71c490fc604483f0a1730ba418b4d259a4a263a85bd0ad09f142d62cc8f9aa16714142818c9d01e2114401e4d7b9af638f2858c34d062942be23684ab01b1) (q (ReplayFast.packedGroup 6 0x382e3028ee499fb33f41c34e078d3207b26dfcdbf13ed2db67ec85368f2f0fac1f383e9001a0f041f483eb1e721e5c7058e07210e2db258bcbd919152b962cf8ae483db03b40f685db0c1e425c58b89518bb6198c3738950962f2c5c3a3516f87ca0f8c0074f7985f23de284bcb3703d6290a7fcc6350e393e5e7ec84fc91eb111c2114531a21a13ea1fdc1351ff228ba0f6c0ed0cc60fec52085db22ce3abc81e81330a6230b40f6453187820f9484b43fb8bb63abc8b3917d0a6216748c041ed8c1e22941fd81ec8a6345f42ed86610cc603b431a85310c1e078c2ce85db1d5e459c0088f968a63176c757916711ea15d451286870d161ae4298916f031a3a9c6169177071145be2ba916f188546060068e0aa2fb176c076917d0c1e07ac8bfcfd90c3145f62ed86610cc603b447a9167144a01242814eaf8d923aba8bdceb51995438e2aa90e29b9b37340f64f05802232747825167891e1b1c34251618aa613d28aec6bd0f59456e0f590c48bff27c44c489f5135e421c4ce401990a200644238879210e20f21fdc28f07090dde00881330a7903b61bb84b101da38c41fd850281db17fc21a90e701d944961cf899aa1e70f24555410b924a042a878d15b13ed38ce86282eb050638ca699cd33137d433e3628a069dcb0ddc1fd84b1219e0ddc7ec83fb0bfe10e421a80ed22ba43e2741ce8311350fee1fd841b06ee14ac89c8f9487f70ddc1fd80ed1dca21a4846c52d1ff30e2412f8fd89f2b16642ce80109def128439d437786ee106c20c88529d9f0f0c4dc4e718e9a10cc7fc4e339eb60e026dfc3cf135934065a889a894eb08441604a73899a136c38248539c663bdc89c801088db1ddc648437788da0ddc29984a521f5213e7bb8d2c86ef0fec0768ee510a611b4076865f0cd6361429d83770d121b143738a75109d22de1bf868a90d30be4696485387f603b465a846d0e9a302c427c46d0cbe03b43358d851eee20fc336883d0ca6211c212884f10a2074454b8853155221f40418081007200ec88085751c6643ec033806507f636fc38b833f1d9d11b61fd80ed14e63b942ba8635116e11b487984a51eee14ec43c83770d121ae436286e710e21d1c549872910f911b645b83fb01da29cc77288691a02213c31a867308da39c2772c9410a6230b2738c38b1ce21c5c6428f7710f2214401d8039107a20fc19f81d11e3e0062642c7170a623212738c42521e212947fd8e711a724492738d0f10a6215d48bb838904be0994340806902c244948468ee4916f29cc2ba80ed07f618d465a88b721e6019403384a51eee38cc3a68879007600e4040887d01061c744418aa91b7e1c5c19f80191aca166c4384dbfa2ce421481e86b91f2932d617b8cb4998304d469648b79a0221a43398463222613e2434c6070bfe29cc07683fb0c6a22dc414866110d20bdc1338cc1038521a62cd85751b7e14c41c1838505f2099403f8e7110d136fe7bb868510f221c48b0887c916f17fc53980ed07f618d445b90f1094a14c46168ffb0aea36fc8bbc2f906e621e4438887d0d0e458639491769b7f43c4298838904be36fc03450f1a2c214ea45bc5ff1dee03b436285a11a721a1c8858081116e2d12616c2f7185934e62d082f9026a3b447724a738a661294879917b109e03b430c825f0a6e04cc299848f1a020fec212863514e60e0459f90f10dd60a52539ca2f14e60a3c89285e91a8634e4007512590f2214441f8847107a1c740e89124a2f703b430c825f145e0fec8bd838105ee432a8bdc0ed14e62d128b9c20b0581340607683fb1a023c448b982f704ce003c0998388a2e717840768d2d05f21c62767c5751dca2db481e8f3918863b3c70350fd89ae136c31950af84b6070a119c9ed1316267c11989b099df43f44c44cbd879e26aa427c0ed07f60bac42784b109e63f647ad8cbd2189213e27c917301da42bc1fd8cef1b0a213a8bccd851281213e27c80cf1ed22504434887b0a1e213a857c2eb215d45de35c8a92a2eb10ec862517387f603b427c917322ea361489e517589f233be06b82eb086e33ba8b9c0d705d610ec677cf5b19de01a28b8cb9d145114e6099858d0a71427684e800ea2df1ca454951678d8a42128b0c3770d1503b607691670cd643ec6c29160a2db086c19b516b9b0a445a8b4d10d1ec1459e32f80eca2cb25dc5f0898ca2c7041439251618962444285cc9e7130a22e44cc4e4b83a2392c45c49ff95f62b7a0dbc2e9068a42e438c81b711950d5e1e189aa81db0d5c2ae80ed0c9627fa868c87b0a1a21a27e1cf350e3127fe86883570a7e03b430386350cc613cc2a989ff137a27bc4f0898713ee27d456f8d95113622845ec879d22aa386c6fe4d959b2a2b7a4ffc5530a7e27fc012871d137e2214567915693ff14fc79a831907161c74442888f159e1e748af89bf13f2278c86a8fc313fe25ca8afcc650e7945764968502a2b726f48accadf16b23aaa473c8e713c5455e632873d071e2704754898ea1a30fec076843921a145561008bc0a2a71cf41c78b87131d43468688cad09b201228a8c38f073e263a8a2cefd0e31447e1e489b2a1b7052c2054de189ae012205ac0b500712aae6f089c08fb30f244dd4357955603b42ff83570cc6198430387d8955703b42ff864b0cc23bdc02491450306141a3eccef715561a1c88587d90a6e) (ReplayFast.packedGroup 6 0x119c347869b0d3e33cc4f58d8f0e52265c2d6c71d110a2b3c50a4467821207b43398b1108ce15748c1919f234e4692233c1ed0212260c4f38917129618d44f587510e52277447a89970e3a2214441888f159e2014554879d19d6119c5498b310eb21af41e98a0d142a0e7c75487bb105a152c34a81cd058e36041838b9917f9119e0f68635021223d44cb871d111e1e744418aa9110a2b3c57f8751004a26e44ee89eb0e52245c4a588dd0ce62c442338a151d520f442d6854b15d6464247ac10903da1d4407689fd1241224612e90a2906b179c24888f482130424378c55d0d36172607684f4821307b43398b110c6a0424448868f0d3e1bbc3788cf31fb217246c78835130a27c45d08998906b07b433986350b9a20d438e8a6b17cd363e7ec8b7581ae13e22e4c5c902b638a2448c1090c6a03b43a88d8f130a27c43949177004a26644dd81d10e3a2a4c44288830d722b3c4028aa90eb20f04448839f16ea0c1a8bbc9df01da27f475ec51112dd363e3a880ed021207b43398b110c6a20d2550c51112bd20d675e8835118223ec4978989130214444af89fd0e3a2a4c4bb888515fe1aec35e8279159e462c1e9919519d628a241acebd0b9a11646c780250e3a2a4c442888b1106223444786bb0d7a215456e8863155221343ce8aa1230e46243ac83c1100a21542e68b5107a628343d687bb105a20d48bb89e3137e267467789af176a2a5c8d182f1093e0b6c8cb8697071601541638f091732030a8bbc805159e21548c58a330f4645dc1d189950e7a07440a783069b1f3af44fe8e5911062aa43ac83c12332363c896cf97136d3af638687291ce623a44ab89891d7a267467791a29d7b27f489648918a7e3f6439e825f07162cfa3a8c0ed22c104260f68673162215d444881ed0ce62c443a889f10e5215d408489df1d7a26ec3ec838f1bad3af60f6867316221d444f88635130a1c744428acf232a220c554885515fe1ca42ba810913be238448d894f08ce0f0465e83d105e246448cb8ec11eb62662588c69d0912139421b855b096d1d462ba875111231a7c7ec8b6d185e13e23a8c63511221ca43a889890b9a39644458ebd10c62c42448c1ed0ce615d40848635112226244c0892f11f6230438e88851116220c567918b10c62aa48ca8b9d2321224644888a915fe3962448c8911cb140de288892a9f2f14444b248919116218c07685cd03da19cc2ba81090c6a3e5c4488753206d22462e6888b10c6462444288551542223c3ce8aff0eae224435c91ab2342009484a8279131d46862ba89fd212614fc8d051ab8122024c20450938a6e3e344a884fd221e424a8d0c88b10c607fc2e69189110a2154550912f159e462c56f9191136d3e5e447879d11162b740f686351f2e0244049918708123d6c17583c1232d3e5e31a888b10c617348c4888510aa2a8457f84670ea63e5a233c0ed0aea1d5c35c91a908ce3e3451786191ba2214413c887c88cf07b4339857502121e147ec825f0d0e1c5c8d0828b08ce1c128d4cf5b05d613d48d0cfd904be468434441098aa62aec7a085c322863e3437786e702a605ec07681090346442c27b80c90079469e7fd8a48a34b00944dc51a38b9a2ed472c888510aa20141808d81152e0e7424f8da2a34314bc1c3519f9d1a1d328cecbed1ad1466e41a84dea3333d6c175919787060e04096918c9ce71cc473951958d260e8466a51938a061414225844701e2442c865446788ce140a8c8c7290afa15fc50687a30a9a0e8c39e41ff83fe1af445f4891911e1e7444288551121463e25085f4a31b097c0344fa3911e1e744428acf07463e8c39e518b959e21543488fdd093a2eba8c4c0350066187a8c3cde7126546165218618a307155c3c08b46a2fb122425b4f91858e3e420bcc75307a205e430d84c30b092f9e31a842517ce3b928bbc7a309be15340cb85b28e7f0a0c39f489184fe224284bc17b02a6068a81bca931f2f186c21f8ebd8aea140a084cabb09d2154c7a085c30dde05ec0a980ed034611cc08484f69be303c4223803c92a3033c27e47e19d56263a0f6c7e11c161aac0f689510bb6183c0f581e314863e6441484891d1925463f08e0b0d56176c30789510e8e37c41478a4291f3161c47c4e0782b214f2647cc2f09f923e628188d70a0a24b45b985330a7a156468e47e19c0e382c31a86630cc2176c34c88f91382262c4e78c8f0c1e07140f581e31f3212242488069202a21c409580cb0176320406d89f313620b7410080e50fc201044ba4c8f93f2270434c85db1c16267c16b83950c1e27dc4cf8635038a323a47cce0b11f21a642ed860f03d6381c0f18f991b5b12240348c7d81ae3e5a47cce0721321a643318e0b11f227d44de8025133626f416b83950bb60f2463e8807060602f475e4c7d903622a41b1875704aa31f247cce070d32176c8b386610cc6382c31a88f8987b0e5416b8362944f144c4b948f991f242642ed8a27004a161c61e86b90d0a124449690370a1603cc8858038987b1c744418aa91879289e4d991071c8a2556289896491f3426438e8883155223e44aa89ba91f3176c47c8c3c92ab31dc38e8885100a2a544418a1b1116218c2ed8907127625ec4c789a10402384c19283df12aa23e635c88f892ab2a4c30e8dad0c4225542e9878b0142289c1825087832a28a279cc49500d1))) (q (ReplayFast.packedGroup 6 0x145c47c8e3d1152229c40a8bd5159e20643cc8be7174a461c5f687a90f221fcc056899b09fa254406b9117177212240348cf310f209742f482ed1cd102b63e882d7212230f43da80ad024213c4038800904ad2276179889c8f3321545678ba50f3123e64de853f1b291b8e31a884713de07b44f485cd168222a45ea881517ce3b94535918310f21b8c47c4a6b821207b442389f50e522d044538acf0c6a27bc4f485cd11522f5440a8be71dca2e0453586c70d9246040c6907694d704240f6884713ea1ca45a088a7159e18d44f789e90b9a22a45ea881517ce3b945c0887b0cde272c7ca8879026a28bc7a78f7715b6431c24480d9059a29ac845899b0d1e330a5c0c53f1fb21cf434f82cf0716465a5a0c84713ea1ca400d81090cde07b43aa87590d720f0447c813505f23a1c6d648f99a86413c43c869f19e612447ec8e8a90f7211c00d89ef03da27a42e68e95137a38f445488151701211e0f681090cde21ec4e3905d108d21ee084866f168221ec47c88a9114e2054567850d21d6278c4ef85cd17ce31f47359142a1d707b482e48f991f221ec00d81090cde38f488348f990f6426400d88f90211427671e898ea0bb154c89e8d8522c123e633788f91a5121ee31a8c511d2a2d0443d91408dc730b4371901d826600b27cac5e904ce29f417b8d370d0e123c031868f22fe2a1c2ce81c500f64272772c491177204b42af853a90f73a545a0801b0e521d543ac86b90782350c286918310f6179c248868d050e09947ca917e9b5b3f646d64e9583da042433785531b5b13d47728d851d1633ca535c83514d52d0600d81090cde18d44e68b4118a21ca488f875898fb20545f391929683042433789cd0e52272400d86351682264463e89c50e3a22144418acf23162aa47378ceb11a224fc50589cd0e52242c59887550eb21af41e987ac98fb19bc4e485cd0c6a1c74442885517032f9c8b04b41906a3f64535869d0b9129ae7ec91991d2a01a41be8c7d14d63b9257ec1cb05451e668c3919c8037006c4fa87290aea04246d6899b0f3226f416b8afd1fb22db47c68533022e12242478069024e04ac8c088790d920b341319173005a0f04347905c95fb26f44cd81ed13d227bc2e681090cde15d431a826b00c61a7c2e280ed13c22bf444d8bd5177216ac44a881713c20e5439489cb0a1e2dcc6fe83d91702252461e86b9022e09546e8868710f21c5c064901c95fb15f44cd89bd05ae1ca44a9891f11ca15d4875853f0a9614dc8ce915d022e2d044534799933627d44a9891f11ca15d48bf869f059e03b457e907b232e26b41c582d51b7e1e6413c4dad8aea042433781ed22563f647c68533220236b2895c1090aea4684337869f0b8a03b489551a38a961a445d751a1906a45fa68ecd1d125a1422153c8bf054e1d5a41ac69f10694576394857d0afe2fb48ce8a0b22ba1d5a8cbc25f1ef2434443c48f591ea14f28c9d1612255461e349839719a9006e00d8cf30d3e15d40f681090cde3f645b6853302aa45c66c284fc8037006c0768575191f3f645b685330912323a016c5e922ce003c364910a8037006c2ba81ed021219bc01689c70b8a211a016c01b0aea042433785c5005a239a8a0c50d13c52ee62f3849108462ee469a402d81da13d42ba801b0b8a09ac84c81090c6a14fc8a0871d110a222c4418acf10c62aa48af8baf0d22450c2be857f005a306c1cc89991266231447f9170805b23340165143936e306c4ca402d931e241c49d802d137545062e280ed0cde44ae4fe8b728b8b019c2a98abb1f1a171485b50d183b2097414a4fe78bce12441434cfd95be26ea504cadf1365006e2ba801b07f71a7c8bf401b8aea07b4084866f0036271c1fd88478a1a27721fdd17f00ce41ec2a985c5145e450c504883e82f312244a040378912058c034401b821219bc00d8037139214344ef40378aea45fc12f80370bd20bdc6e88cfd225500de2ba917f106a0b3c12f806720f6434409a82f907f63de429e828f091e1e1406c8705207e3f9c73083e5019208948a0402d99d645c200dc57520f618d428b85a90aa62aec8a18a2f0c3204cc13588351412211c016801b10a200dc43e8ad10e5217346618b870d221c742a7888b1f46218c0bc4e6185f20fec730800ca0f7179c24891671d5e0dda81cc6b916fd3a561758e9500d139a66e8912b0d7239a267ec6b917fb07dc1eb4a098bd23abc007483587520b3c12f81e50529042641a869b021227d441a868f130e07b44f489ef0d3e33cc6c7899b14122fca535c2eb1eb633f2433c83714d520d641a80ed10cd28265048cc2906b07b43398109106a261c4f4899b03a2461c4fa912515da2ff483d89bc95fb0bc481c9177209e1b1c364918102662bf2827cd4310f2179c827503987ca0f8c8c0848f0d8e40e4344507ba0f616742cc91810d92099475783e3190a1a228c3c9f50aea41ec4cd912517f941ee28280f320f6464a8c1c13505f20fec56d83890b3a09940064d438bd20bdc6a1517785f20fea5fec953123e23944d68dbf1806201c13c4835821227d40f680ed13d227bc4c3867313fa45844b889e117fa26f46bd8575106a13ec0678d1121952ff6588919923521ae436386c910ae46041f289ac97430f941f1918094d7283426f81930b6523d64a0813510f1119e5198a09232904260f686350212) (q (ReplayFast.packedGroup 6 0x28d414283bc90a305fc0c48112907f41942824765891228ea2b0c56113dd006e8aa8a671f0d006600d859b00321d9400d86610d8a1a647aa883914a23c1241cc5db22cd1d9600d859b00363bbc00c8e0b00361cde362869903d91bee3968c3c8df314dc27e81852159186641f853683db176c75a86870366183a00cc1ed0032006c30c8c310df21bbc64846f984ca1b4c1f48eaf14021a2230cc01b1dde006400d81ed07d20fac8c0861915c9162e247858b1c0e2862143c48f050d186600d801903da0fa41f591810dde123c83d88f483db006400d81ed0df218647878c308df3006400d81ed0ee61be46188765056e3f6c2958b468df3006c30cc773157d162e679916683db006c2c581ec8ac345544d641ed80360d8400d859b003207b437789e113ea208c076801b0d8a00644de8cad078215844cd89fd1c1e25c22b0c823101e228c16b897111ae14144d680db174507b64de89f5159e2b7c29f81ec89ef0f9c77743618b360d8218fc61f063e1eca1b0cd5b0a0a2b9477786d31a0907c61f48d430101006600d86c51b5a006c3628d5b0036166c00c86f901da006c36281f11f1a14dc8be885083e318d400c81f10ac2006c3bd871d1116218c4428805159e19cc1138773077203b436285170a7e157c7ec826b1ba213dc30c873713e227ac4df899d13c617341c682d717162ee40e288390df6027c12a8eef02d2223c3ce88831436221440c83c107de10142038361135e33340cb88cf82422be416447378c6a006c2b087730ef600640f8853f0e3a22145678a090a1a450a30cc71d110a2b3c30c848f0a7a42b427d4619801a004441c44f79fb214fc31a80190ac2006c38e8885100a1dcc1dc8bbd038a30ac1f684f7137e2e2c4ce44f7959e215467e90d322a62a1c3968737131e3c7c4d041f180361dcc2b08019077203b4362866f0c32167c2d0802d03e2233c4299121162202045de8069019a13da5dec2590df5233e2d0859f1fb214ac46791330bce448230ccb11003203b400d86c50c323e3429b8851a21e20fe85684fc8c33006c7778fd900361dcc2b08019077219bc3628dd103e21bec12c853f0c6a1c744428acf1fca20e430c800d107b0624282461981da123c29e80b109f5006600d8773003219bc2cd86c522fe3d5412f86891856123c1f58f048033158400d86350e3a00644428fd90c32201469c88530b4200b4428883f107a21f41cf8bbc90a7179c2488852953704d454d8f78977b2ef445a401980361b146e8825f144a1a1c344848f14020f041f483e707d6003400c4a01990a3bba2b0c561191e33ca2b0c0ed0ac219bc8c945618ce62c442b08d8f00d1158600d85610ce603b47fc8885159e2c443628dd1235213d429f8a010ed21d9c57290ed0b4237fa500c53f00361b146e880ed0ac2280477a8eef0b42233c6ffc52b0bce44cc0068838940314fc00d87631fca280441cc83910f936b63778d5b8b361d9a41ccadf107115863b98560941328244e64cdd81ca00e2657cadf136d2ff686580e50a09162e3bd86c50b161d9a438c25f17fa28944384c8f80c6363a63ece1d13292ff612f8f7897030ad40dc8224967b04d404149518e62356a48cc4891ff5211e0698e288ac315841da4287850e45fa3a5cfbd1fb11bc629f8f688dd73af44ef41c38bd2070a2e4c15b02ba0c521fdccaf1e69006e378801a83db1bbc2e4401b803627dc0f6866f139e0fec28689e48d63029c061467d8e0a384434443fb8b0e0fea0f6c1ed0036262c4fc89ed13e617344fb8b3d2136226c4428855100a2f9c8b089e50a2225d44fe899f073e074418083070e1a02f42e2cba9170d14be7b490a0890b10fc59241798d3a05e21fdc01b03da27b44f985cd07f614bc242855d13820e2c4fb86350b8a267c16b871d0fe2221405e885517ce13f22e2c3fb0aba211a242c52f07f6006c7fd86b107620ebc2428a43145e05e4438452f87f615743a586ef0e990fee00d81ed13da27dc4f989f9167a226c1fd838b0a5e319485583b922be1cec29f868f1f1a14cc0769015212613f44a886b90d0219f4188887117fa070a297c38b22fe1a7c147828b075241ec4cf852f145e14dc80e88708a5f27dc31a871d110a20144fc917f0d3e41ec033853f0aa61cf43c2870d0fe20c0405e81d1131619bc297853d091e036438286b90d9219f41eb903d1cc207dc03f82f7215d14be2978135123221c21fdcb3d1136209440d801b13f207b44f689f711da256c31a83fb170231944e0838f1f261a3c34886930a6e045c2e289e517da282c3d287a30fd61ef43fb86eb133e370416b87f120ae37fc15146eb8a66122429b8f8d01da424c375868109fa254461790a310e1171607685c5191d2e0600d8b3d11360fec5178f8d10e2099c17b8cb5070e06140968cf300590fee4fc853f15be0fec4e04b3d803627dc31a8cdc87f70fec83d8c7d005a2e04438848f167931f60998b6d04be3de41c382f710e12e06016903d10e209947bc4b4185ee0e1a557c2ad0e0929ae2fc8aaf180523e615b838290f715745a3487999e61b246a648478d3603b48cf83b50df245f23ccc3af04be43e438b838680371bc400d46e3871a1012278c9b705ae2652084c9470b0902b60a58c1e8037211c37189bd10f6278431a81090cde272c00d89f50e5227bc0f689e90b9a20344a9891f11ca) (ReplayFast.packedGroup 6 0x1c4c1b251d19b121c0a8e7d1c90c7a18fc2ed86991d0a25f2774cee90c3d473634482810e05472e8e1899c83c3177c0f0860aa39318dc31e89c68c472b5c034874d051e182a2c5c34d1ead0dde1f69044836b166c65d83771f2a162c32581b48b1717842c5859b19760ddc7ca86d5220247242af8cf31d6a20f431151c98df232ea8e3c9eb133a2ed44c451c58c0a03b28e1ce25137d470606c8702a26327ac85391309d2b190c322897c91fb0e7c3f8459f9d2a25921bbca570daa178471581f105f20a1c47e859f06ed46fe1098edea37b065c203428385d643141d48283070d46ee1799088a2870bc484645a1932a258428789908b3f167c2d08010967b0e7c8a142878b3e1b6c24782870a7a179c59e4fd5834a056c7ea43618eee0d828dcc5db1f111d2e7b480d506a21d2c1a889fd01da1c9a7b9cf731ae518066c286891b0a180434650b986462c048234f3da17226ea64fc43520a51b6636c8f3c988308541a48c41193d46de36c868c826f14f42998159026d46d64e68da113c546ce1a888ba8b9317240d24f3187d23cc28d8cbd9172946be5bc800e982b1ca460a8754a35b1cfc1c351a9879e26ba8d3c0611339469626b84db0c510ace15982af0c550ae615a82b90c55468612f869f0d0d34260328d0884b7096c1c3519da31e01ec21e862a807b00ec01e862ea32f11542815193932e0b544d4518f8c5e30fc314409b8dae026a8c0c4d509a218a226cc62b09b218ba8b3ccf30d1137fe769916707f1020647c8f7905ee02026a9c2d51aa52dae5b58dff138d45f612a82c09bff37fc4f34a5f8e52297a8bbc2d105020a2c1c051738cda1c828b3c2b10e0d457e34c85db1d5d45767798406a2870b543c95141a28204cc8bb8c2d00fd4506042808706ed44f60f5831886c30d84390513791ba245c4a58a28a25703ac1a590c71b0544a64fc912117b634a277acef51381449e4db89a722aa2602890c9bf131245544d7500d8cda023254dc66d201904d617587191c5600f409a8a9b0b3a140400680bb061a23e288fc5df184523e647c8386984f27c44ce8989184e26ba384c7090dfe0acc168511b81e63272522cd2d01ea291288bc3cf05aa230a715c2f71c55435e2818505125a435a879c9a922aa260a876c3cf064543ae333834f044942d62cc859d216931a617883e318d1158e2b18a4315ae33e286bc8110a79434e14983be90ef03ac43b50c780f60cea5eecbdd0ead1e4e3c9873ca15f07142fd50ab8eee2eda84cc3e71139420e170878e82f30bac2f482672156420c363800f02660e1c0bc8f5a953704d454d90990a7942ae36482652105428e39f81ef051e3de284cc4891eb5424e2ed82eb03c63e0a848c06303d629fa845c667069e3d5a7aec2eb1eb63d7418a81eb01a201a283dc60f01da182a83bc2f1066d335e1a48cd6a03b197c8284b2985aa4074594506b87d61daa0f8c1f105f204d476850658ce202321bbc49106ed07c636e826503e2179c82dc4910d19314e178833918a60cfa777c7590eaa0f0435c8d4296531ca416a83cf16513556248826700fd094e396873113f1093e39882dd1aa908960f48eef04a6093c1578224a0a3176c6c9504f869e335a822c34720a140762eb8eaca02b1c1c53cca790e01359e60183030396359a803c5db0d323ad27fcc28b0e090bee00a801705f53fae1e38e249ebf010c8944f3386be401a09ec01302791b861f686e09bab16a40a247998d521e626bec5e721ad356e1a6906a8faf01743eb4b1b85ea3d7a359cdd51af9025e36a8d5b0bc2331458d87670b4a025a1dac7810d6632241da409780f618cc04b82b70d1a3ad42548f6c9af31cbc6bc4c679ff6319a730c1351cc1175e01985d69943024c7994b859e5a328209ecfeb02790ff631d83fc8ec31cc45c2410992260422370c6e10ec1188e64e8622947f19ec51f4c338b4630ca5cec6371739162e2cf858a83ff18ec0ff4e3380ce38ca55bc44b156d2b163978ac49fcb41140874fad802e3eb27dac59b1f6933d61f38cf487c30b5c1f04fbd8abe453243cc06310f107c636e81f09f670b5c88d4f959fca3e327bbc72d21211f5e14987d6976717945d94ced8b2233b279fc5df1e7d377610d8ddc9a6f17a469b4f6186be43ca245c5df09152f0e2ec8bc29eb31d3c84c4f2588323c9202ec29300b93d56048809308153d3e1e886bd0eb520e634c88389e1f1dfc3904b8587923aac5c28e249be314146f88502899f1c2426780d89deb27944ba8aab1362262c6478e0e836b14142ed86990e32182c05b81b521953bbe0f18f589dcb22945124ebd85121c22708d1391c21069e0b3817f034d3a561e189628ef3141428187791a1939ae3bc87209cd31a7c3844e1d85ba383c4b14b298f6a09e226fcb2904f101d626f8075059138460d9868a9c0f12d425687089bff19044c14dc9857608926d6cfd903d637226c7c5df1a1d34e689b89ec99ab0a241458318991f2c048aa4c3d97b60c9a5dcc0190cd62ee428241b7868a344417481b70e323d842f3910c9863226c66a4bbd802a03d25dcc503125a14cc7d9853c97471fac7004af985ba1cb41c78f930786416a572c7ef1c01122e35b81e10c1d0fc604383f0826f021c00a848b026e14f255fc49d231d299e4cb85cd133128ee8718f6b0a6528268859127010128060f38dc891eb)))) (q (q (ReplayFast.packedGroup 6 0xd442558ee1206632bc4db89a7159e3262819d03312d2259482bc5791b2940ce2878e2113653dce4fc857913b13d8e5b386c31eda1a127b0c3c115dd1c7e69f89f889571c7c3298ab10955318e79b8dae96f32aa45b244ab8a7e36a41a88653001a21fc27c84f5019e34b479b8b791e4e00ac03384ab05a2318a739c65316ce17848394109934e0b747398e851b2a456444d84c717b23aec67381089d0b32bc39c868f0bc21b0c788862b20ba1a1a71bc159235936263618700987f3d8c4d74bb7870e0e040c28ed295572aac7b0911c82470f3c4d2400d801a078c6e2400d8ca62ce40068c3f0bb2194c85b8bb7024530fe20b901c96e33d846a7462785662dc2091c5d91d3a42da077c08905a1003632985d9007a2d8471b80ef231e003461f844f05661a6438187010f063622077c6530bb22d84177908b2122021407782d10c4e2b340918d6b1b1240ca71bc6530bb200f4315862f0d9e40bc0778acd02462cd471b412385de048c85d4e378ca638dc6d4462781de189c10e906f031a2b825dbcbb70dca3a1271bcf350bb2371c5b081e3061e00f471b918f001a113c36782b323a138de0778e370a0935fe7158f589a2b135c64b90c6961b0b545864c5b9d0e316c1c14ac796a20f3c8d888a88f1b1ca463b878d0aea141406d8d1522ae14fc27c8e3f017a2b1c8768d65934e15e44d24ac7a3c22b1c7b94d15913647b4450478d8e5235fc05e84f90a7e46fa2d0c9f913c625cc4d7899d137e43b46c84027804e13e427d84b10056005420b8d4b01ea02be0c58502804f16842ba85030a0a02bc8298027082e019401545a1a3b635942d089f913c625cc4d7899d03320f3c8da84068b4347bc403889b10062aa48ed8d651a2a089c2d087291a021ca47378b5119862e1c464893712c6269c348854d0f1a415a8f7d1db017a16848da91f30605359605e88251042201c5548ea123de26746b2898ca3df47bc8f9c2d51a4147c628789a6a3df02f44128807060646d61cf91b49d43267c4d88f9f13f135fe63b8f591d4220948768807131a35fc4d04ea19eb234a445488071ee643fc7504f7398ee3dca876c821155220945ec8d2911a643b28f6cbd90f3a47828f5c06923d3033469651e7a3be3eba586c38d161a2e3a8f0cc7723c1479647c83f8a3c73aac88e8756a3c33174876898d12c636444d04c5d932a31744d3425b85ee096a71acdab0aba38d28eec6a923ba393e7278504a3bb47748efc087031613ac28151dd9f5e03d427c80150ade00aa8edc66d141f1df439046a989f6414c05780150a0a378428344438d52298a220c4410886283a297c52f13c911ae235892489bf0e7c26f5087886e13fa162c405080e0b1484351d98e2e108a063c0c71a59475e22591d58b46140a7ebc4351221045606b83511fae04528e6c2d1055a0ac41c0504981ca41228e0c35319fd382e27a8727038e382a8dfcd2916b2455a3bcc5910ef134365618d0d0a053b361cf83cf1d5209e4450880717b21e741808ecd1d5945f61cf82fd1546455c04189b4a24f2f6413c43e1937a0f844cd4f998bb62cd430781eb03c63e642538068a22b1e047a0416fa38a13d20b6c16f02da0c8a887c5db1d09241634f89050e0143ce0f5860aa1973a144994e178a7e385a421c6511d0905060b58141108543260f38a7ea187198406c50b78bb2192c314508f86ae423a831d12713bd41760dc821c9f9b080411b4fb584be1a227cac34d04493e3610a90629d9f3b3c4d44f058c6e1c7274cc5d91d3136ee1648dba9bcf26dc1e189a69ba329fc0f380689a0f178432d86d8954b1a8442491c50c1d28664ef863d13891be68e4859b939214c632189e686c30b0c8be41f18cba46fa041c5311fb21b142af8cf31ba23f9c2cd808300ff01fc077850481070d840418aa50b3607c429886c51fb2157c67986f91ba23f9c00690ca8df3138424791cc8a6328640f8859b0d8a44046838f8d0df107c62cd836101062a94362808503e2157c7ec8cf31fce0b2c01687030a061414230853083e3166c29b81f1010a42da698cfd9195b14ac43c4b6d9fc61c7255dc04302192ad6021824c954b195400c41d9859619bc10581d9049529d68c99130947724cc6f3892e94130b3453a4797a1e626e237ccc9d001e4322352c05d1f9918661ac824a850f2ad438e41b585d6423209bc449084504c645c8986810704dc2cd80830aa63e3455d81b5050e2ee430c8a3b02621a940f0807e8c33166c14390c301050a1e2cd80830aa6286455d81f1026632745614137a0ba020e2cd81b506c21b1400c82870f2e04dc04185db0d3220e482890910d46182c34390cf16da28240d94137810e44042af8fd90ab633cc6e880d90e060a041458289144a2fec03f40838f2e0a1c0da836100321b142cd86190abe3f6467986f91ba20224247813701061a2469880cf036644523cbc287036a0d8400c86c50b361e5c6568f951e0a012437c818915493c163628a19091e157c7ec8fb519e6132c8e646f98b361b1465681b50df23c12880cf8d0a6614dc244812719e6443a3cbc5db0d3220e46c4860b0d0e1c0c0d982cd114918667c691010c311be67ca82b122021be42af855b19e64702143c1b506c200642cd86c522fe0a1c80c80670d3e468406c87030e2e0a2c14482cf0ede2fd43cb42878db6123c53e8286a3a7) (q (ReplayFast.packedGroup 6 0xec166826909472d8400742698d86195c2f082690c55108e29f90e31f4a1ce2134c03b059a0b3c32b820f0d86178413486850dfe128c0b3426999e61bdc0ce8e150b8d00ee32b86c313ee1c04257870709c63cfc007803b0d3e1b0c2f0868d02cf3cdc5b3403b8cae1b0c38384e30e021a3c67984e90d3227b434d8f3f001e273c34f85e10cf609a4315819d0c8627e410789350076049438e8885159e3eac066853902ce3e9465442698d86195c380867b19e61c1c271868f09d21a644f6869b13f23cfc00789cf0c861a7c79189b10bc2005c13481250e3a22144418855159e201450d862d03ee3d442fa842508a6108a7a8c70b0e22285439d8321133e0e2c7b0462d9e4618b420b8fab09fa02f406b8ea09e7f17844ae40298052093279bcf6b1ed93c8e10a86cf8cae2a62366c6cf0d9a003a697ce150a1511362268d2e956b28343ca87a310ea462c35f4a998bc22a6230ccab50c313bae1a18d829d3b25344698d709d3713ec742c4b102ca15ca6afc1cb000a3c5c180814d1abd317e4008894979b010c46b80eb179a060462f4e699f1a00f410a8a03087a062419d845320b132762d285a3001d319e01880331822240a155c75505561d62624c66916552ba6574800e8dd31ba43924b5d8bb61a843a3860909622d72566c3ef001d236e46d897e8dd31dfc34d8b470ad615b42ab874919120a2c1428c630d8e1b2400786e90d16124c00a801718ce1c641978acc8dd31dfc34d8b470ad615b42ab874919120a2c1428c630d8e1b0c36486e91cd219ac00785e90bce3e1488985e70bd234b47b78c49033e425c0be8d7c8dd31dfc374872098c71a2451a87050842138c249479797b21ed42e68796988712cc27a4c3181120fe2613c08909252f9e27a84f9096630ba2e4c25f14c5090644485c917ee03ac120846b0a1118762bc8e3c8987080403c436b96621aec261862084e31c4416c82db0f1e30a43d886bd0c39095e1b5894904e2095a316c6570c5912fe32f84be97971e042b38b46954f0f3c16a84de95033e042b382931e3121f62748472801f003c7cd45a188721216330905088fb018c12f8fb6816711f424286531b5202cc63184f888fb2fe423e89e3135e27e41e7899d0b42197c39383551d0a21f45ec8b9501b6197c80e91b91c9d21f64b989af079e20944548d0b16ca0e2c4ec8bfb179511f623e89f119fe0d4c742447da01a27ac2e689af133a278c4fc8973033216841af887d03ee080c1028aa705aa27e41e78957124623a44ec8fa51ee62d946f2882b158e2a0440e80ab1b3e037c1cd839d0f9e1ec43d2811f0a8211f42924aa79c5627ac2e68613135e267416a83cf17f62f2c1c58d091fa6101c4128815100e2f641818b95017a036c27d8aa70a0e393c5f3846500d20a2c1264bfb992e16748a04bcb97962fec7158c4304ca3de48298a4501ea393a5fdc4d70896435a43ec9af13c616844b989f9079e469c5ec88251152342c5b2838b13b238ac0138bcb088e21f47bc918304ca325c1fc4bcb8a06141c2ce85991022327422b88f8890b27c44b989af13f226241008485133a0d546138727102618d4335865f15ba27344f580411c0512164f889af131208044f1897303322fec24285db168a3cd47eb8c30890b27c44f5848505d638ac5f88bcb10fa033c6bfc4fb096213e25fdc9f9079e1c347ac8d7f06420bac5ec8b4517e2209443e840707162fea242c9890c7626bc1009129224215d4409850310c612125e5cf5b1c562fec43e40b38e4e3a14059835510fe13ec00684b1179600aa742c65312e626bc1a7899d151a02cc56489e309f227e42d08a791b5e2a2c50980db0aea2b1a059c65318c60d3c7428a8d1592168438c90e701663cdc8298435004d16864fc89af133a0b547ac85a09d0b318c1a785e30bca17648868a8d15162b240134c6398c6033c1aa4c6392e63b8463189e294f33e947ec85e10d864682313c2e91ead06d680a81b5051900e607480e5235e00e2159c62705661b3c53c4e738a02062c8c740af85d20bb422b904b015d04561a881151c3b035474d45c986a20ba46048d8302fe17226b7ceeb1a892c6e2ec8e9d1add00f65018453042a19442ec84d91f1a2c6c01e82f319363cfc88d4e0f89e60c620d1c5bf0b8e057c0d14ad395a61c726c7c05d02ca179c25884191e4601a2691c43509fa01743074d199286020c4ad4d138e5626c404189a49863311c6c7879f1a5a10d47cc8df282e739fc61841099dc2194c0848173159227920b9cc9302e506d606c806705a105ce0b981b50aea04245098d12836b04246d48f51095605cc6498199036a212c5678adf193227020dac5b30a1e13745f189ce82e736a41a88109192625d2084c10902e606d25fdc2eb0026033c5fd84fb09f23c742588c2580c615ca0dacc251b520d143a7810916261ca47a883511dc2194c5f18a13089e2a2c79b84e10dda3b7c0c590bf00f6169c0da8e1d112a383c5548d22984b36a41a7834502121ca42558ee10ca6269c7428a13112a15d46124109821232662f0879e97f7428c5fd41099b520d3c1a2872906a212ac77086531932145c0848e1d1c1e346270ec4ab0ca61ce43478b670bc21b0c7b28e729c1f1d3c555872911422b3c3ce8e1d1c1e37944b14e0f8e9e2aac7074109936e04244b54c998e9e36a41a28aab0e52) (ReplayFast.packedGroup 6 0x3e6e49285bd8b7a2d6a7a8c0d521b93d1e0758e4e9833150c60c4d7985aa173431d8d8699f7080431d8e02979f1fe460f4a21817a3822428d12719151d1e16a8cfa88d7148c2908143081e2882088c0eb06960bc4502811108d61c9a0d2cbcf075e292c531874680e70f4c6bc407180e201cc35f41118672044c088885101a60692783c0d31fd133ee0e88c9a98430e7c16a8c20982f1964545828901cb039481245bd86a23da408a85bd182d2cb65968300993709e41cf8cfa96372d8487384530ded24365c3826f154d12ce00b845316350bd61a588d7140a1154259818d05ea1c5c89544b3921a326a17aca0508aa235c0c6912b087a0bcc17a84b2866b467426c91a5066a40b264dd04b0a02326a761c18d2339398e2128a969563154c2c3808d156238fa653c6cd1dbd2df61e7899e963303a478342899f362c620f9cca72376011c7318b7d051207ca177c2ed05dd33fe1a48cfe9253114c49443b782c20a3c18883b69d133fdc53186b71e8d382e15d822298030b547664b559d120e22576c0490996021c0d14a718e423b0c3924a459212454a36dc6db0dba003a507c4350c1121ee00b8015194e111c1a485030a0e062c522477d8cce0234875834f1ea11d760e28848841f083c53442ef85d20bbc8258e9e8e9300944bd46e995521872197c6e90efa407450786530cd6358c58786a91c161c94727832f179e1c6463c8f708dd31d24507901d0efa2d6c39286e90aea1414281810509f213ec2b78e308e931df4507866b0ca6407467891dc8dd321ec50786530cda40743be8a710dd2265c4c189a913a6279c4f682010e5e0f3c6458bd9168e1a6c454874916ca1d740b289dd0d7232242b588b5850a0a2c63146e9941e19b43298a710dd226644c289f31c162bb44dd46e994e222d45aa8a0f0cda1ba4705905913411ba6507866d0ca629c43748e0b1aa91ba616a8a710efa0f3c51686e9141e19b40128e0b12f52d56507866d12ee26348aa8e0b131d22d6538887b0efa2f6445488b5133e264c4c68b650dd2265245ac8b51c1631da45ac80f100a21543be901d141e19b4329866b14e22d548378979116a30045f9506f97b222a4538887b141e19b431a877d177625fc4c58b650dd226025ddc81310c62b7440788550b9a08047c381d11c06117454b4b55938e26444be89a31392273c16a81d104020f3c7568b55101e1a3c4028bbb0e9121ee3be887a9c171df47058bcea0b326344bc8aed1361414e1e489b4a06725ec32389b2817702ec696502793820b5c4cf479798ee201c3cb8f3c916b26344d488b512f1407632f8fd78efa2d72157c2bd055e1c027cdc659089e284c26d86f69adb43e423e84d51e4931be6258c4d18de003a5ebcbd717c1189e2ed862681a303446b64f9985a21c0a7c6c66110913de6707874c9ee71ae47db40cb819634b25bdc6b721e5165e5bd87088b2b16542cb44bf8bb612fa434cffb1051165e2cb800e8103020447c81bf10d1340e01d89f2993f180c27e42f985fa27b459782fd13da1e847158b4505f2327c6964b2f8bb638ac5a28d8b05f210d469646c78d8e1b24007424185d20d2c6c18bf7165e0902618c087186110a63c584290f452d5616a8bf316aa28b2297c2eb070d12a629789f687eb1a1c26a868a82ab1b5c681413585d604d452b8154826b0bac13288f907020f8c15f881107ea0c6409a831485231a1c34684a9092504d604482eb1c561c6428381ef0522179c09a8067092635321fac2eb11f202c45f88e2b1a59055617583f506260c5439f8381070e06140aa800e87eb0bac1a28f790e7e099c18c87190bce34b488680b107063dcc1fa800e9ee7021c7b983f89ef30e041c38f3f030a20440078f738b4614120aac0b102aa04e42cc81b71f61354e6a98b509edf1d9c3b48c91031a003a7b5ce2307053d8e7ad830d1afd3d8625884fa9d8f0f8c7634e0b9ff61df42b78f449a7f14fc7058d3e9eaf021c04483f69ea3329c0234f3f870e0e040c283f89e6f0fac1f4800e9ce71b7464e4e61994e270a60cc579183135564f989b1131645544e04ca5886a18325a0c451194928be1338b4082c7176c41c869922be46843428687001e42146aa8a2f02c639821edc6bd07b61d5a6cccf6d0d11174e2e98d9899531124623c42f08e12bee87889f48e0f178c22986fd8a06163c37bc5071ce6140a33dcfab204d19d659a860b0c1207ac21d80688c5b035c2b484f8815f17645e48c47015d16ee007821d21f90a4614881ee884746948c740af815e108a0bec5e109523db40be45b98af2253229cc9c50af2273a259d04b0c6643bc03d442385da412c283419d896612d427a417d8cea18a201dc03b0bc21b0c4f289f70a1a14e20b3ca6113c900ee32b86c30076059c0be869d09ce1c0a0bec9f700761e040b389f90cae1b0c2f0895d02fa1a3c34c869f13da0674211889b15fe1c7432185399bde273a0cec6571532059c2f0895d041e05f467986f30d8618a40ce902e84d32dc457d8f92833b06741078268895f049c29d417d8d861c0c2dd85b709c6003c88085e11ec5059e37e86f502ce16e416686570d8617843429181001e05f428241678d86178432b862b059e1b0c2f0816700d20b341078685094e09a670a85c082cf0b3c32b86c30bc2019413481670d0909a616686570bc2128a01dc6570bc2))) (q (ReplayFast.packedGroup 6 0xd2c1a286a8804f2fe480680269cb7111c2178e5aa27b006437f512b9f563d02674c54919d144a629f8ad2a24f330405d51238ef6447664885950ecd44661648408a0072ecc49480f1200542ae32b82151dbd400e76f821b1a5d14c68e485309dab03cc8d780f081cb141c28180e901ca108a01cc45308aa00e2747cee308a63bf2009ce8f0306004a747c0b503060052741c6af188938d62298d5d896200aa598cb310d763b5268dc2d502ed337e16a83a719be2b4a658c3cf04f1234e2c183d30eb112ae0e28b2c8483178453440738956400c1208ee1008a01cc68d8b13087223bc3798e8e8957476c25589b7048201cc2ec864d200625942878f89136512ae741898f137e22d412080730c9a12ac46940739d06263c255824100e6196c6ae89bf116a32c4469ce6b19fe27044d090b911a6288a658ce831aba26fc8a88073131e400c4b284ab048226dc8be88a10f3a342c658900f20162aaa6aed1db00e726e48018e8304823494039835511760cbc80189651d06263c4df90ab1aba226a039d0031d06090403989b5223222848559033092238d288cce831a4a400c4dc8965131e090455c832f137e42ac8a8889b060e02f46ae84fb085e40ce2f091449abb233449d8907206501ce7418d252006263c4dc89650482233449d890722322ae43ce832f137e42ac8a8889b112a0c0438980731aba40ce4d990331cb901ce801896509560904309893b120e1e0c3bb89b71382342c2bc8072a233228419790ab9d06263c2558241137e3aa464989c0a007090417a8241238225ec741898f134212ac466893b120e0cbc4df88b5184230044dc89c10c9a2b227fbd1b31f353c667d584fe9df706442044e8384820cbc08489be9c7f344406744ab84823b8471f89a1136e0cbc4df8543136a020c4e082410956263c29f88cd1276241c7fb84f89c7f26dc19789bf0a8626d412084ab0ca614fc17a8e3f216a086c54c4ddf8cb20a22698c44f2245345e516871117c111860e284be848311841208a838cbe2a32230c2410cbe2a0c23087270696346a686c0f11c9d2a0e825824088c3090432f8ac90482412c5418d0d131e345c3c184609a2f2c541204d0d865e26fc4dd8a8312f6268410089c11342233449d890715562142541c2410cce2a0c8ed89bf15921e344e04a8399ae0902165c5dd019d090612082cb1a1a0d248078a83136626dc8068d169a1b0b2c120877721563a8c53842cb84820b2c3bc89b69563164468642cb92f6090404189b513720cbc3bb89bf116a150c1658d6316b62684610898e85970b2c12044619f36346a165c5a92016346a120c32f116a26fc4dd89c11372233449d8907059626d423082410f063f145878d63195626cc5b5898f1a4a25944bd8e5d1912119c44d88a904f21a445c3895907a60f44801424184822a6c4bd4241937e26dc4e08579137218ec2338ab1068a09044638d1a9563089c4df89b70a8626e445a893b120e263c692915122a63224596889b112a1a4438982db05b2201c7a1880108d60c1a230c9b9065e26fc4e089bb0f1a25ec31d84608f1b0cbc8068bf90cda2a343c64461934226ec4dc820108c215d42818505087e036c5928865190e2aac193446193762684100832f116a27044dc846101b6141c21f8b2510c622ac6944461865e22d44dd89a1040227045558d30859726e419788b5138226ec16589a108c225ec31d820115562ac4592843f0a06141c2ba80db1a6330f46944ab190ca218c64388ab064e234c6944461865e26fc4e0900d17f219b4558878c85972a6c16585e7092244442af8fd91a6a21e436390b5186d0b2e0db898f1c5a26ec4dc897b0c760cbc45a89bf177603c428285990b3a42d402486c719122c443478d310cd613d427c846123d21c0c1658068996326cc28689bd2382345a644ce83142915b62b688b5937e094c04189088adb159c2b689c10d363c622b6c7810d363bec6a8456b81061a6c3628b470ada32242b588b51bbd2a962ed8aa5196220a288ac4c7053e1eb287ecbf711ae084470a4b058b2603a458250f18d7a43c2514d18b173a28a2878c3d10ead2ba61a38bcc8ed72ba462685f58b2a1daa17dcdeb0bee17d40e5842884c737b4878871905f602dc2b384f50b0e163c2c9800f1e4a098a17dcded21e21c647f782faa1e3178c2f2910ca1db43b4034409981321ffe3ff86faa1df37b42b380d31be62b5c33d90ed83c2032286ec4f91be60322235c01f08d5435e18e90eca17331948df508fa11e26ea775c2d52171038e77e80e290e3020c4384bbb9dfa44625b8c647177529e618e8b7087b71cc41ed487794f2094a179c2f310ed3b1e2b3911499eb020c67a4d2d85e23b1a5e8c2e91dd504e636a8bd0819f033c6964129825234b2097c12f1a5903c60788d2c818b031469640c9819234b205bc0b71a5902c60588d2c813f027c6964015802a04e2009c013027103d600980f4a18f0a143444b5f81a615a45af50bfa1b22d1285dc50f12d142de287896282bb199c8dc415382ba054c51750a3a35227e2845cb7d1319351e6a38502a0df3274835d06b001d41664f1819912e5412e33291b895d331341f78ae8a05b0f0c79940cd9a5a033427c5025804a2682095c12b1a59094e1298c65137d098e13191b695b72b6c007501d89e644f47ec409b8136003a7fbc0bd154d) (q (ReplayFast.packedGroup 6 0x3d2239c9fd09ea13ec4888045019e01a4223847299f7337405d464f8c9e006266cc5db0d3241ea5f5c26317d529ae2e882e30f6528c638b82d3146112be0b28161095e124405d4919819213ea45dc0170bd23b7a2dec28f02c201a222eccc10a76246452c43fd8d921a1c12c908483ff07fc35e83d11ee90cb6232810c807f00fc825845c807f11741fe898b13da16f44cf832d13e60cbc33589f9007e2fbc02290e50cd62fbc4cf832f13f20e7c31d81d10cb2109454b8f4310b6226c55c83010e1a1cf429f8a810e3d196617884fb08f2388c2708c5b1a5a0f94007403f873e27b44f985cd131618ec0e889b1013a29ac404842515ba218c67d8b9f007e10fc23a432d88ba19642de83fd0bc222ec38c832d004a01cc71590d908923a7a196d145065a3cea2dec5bd065e04244fc45bd93e611741fe81b719b23a4c77a85bc9d271174738ccd9118e34fe7b1813499b30d444634473895a11ca459c4f909ea034c3538e7090ff0094039445d924a0ff4459845d05ea3d1c60488d712223a4a22ec45d0b7b0cbc4fc445d924a22cc2de83fd21ca1174329887f2359117649288b30b7a267c4c589b1139e27cc3208cd913da07442e6845c99b30ff439a8925116616f4872898b13e608044cf8ee519b214fc69f8fed89ea13e47bcc1051c9d3b967d286990bb642fc772907a99b30b5459e8b87017a226c27d8bd919b122ce4e783fd11662792720c5030a0e062c87e43fd93163f144e787831dc227cc1fe8b0f13623e6c3908a830e4a18b44f685cd1ef246cc21f8e4100360c3409a80729ef3139c7bc43fd9316267c546865f13da074419789f91dc227cc3c18fc5139e3fb44ba86a9008210941fe8a970402216c4d88ab911c6455c0398f7118fd3fb677089f3151a197c4f685cd131607447e289cf0c820cbc4fc87831ac626c422ec39f1af229ac3f1885f19f611745cf4d739ae626c27c8c0c909f13de62b28e789e930bac2f48f63019e0c6276fc6870d161354249456d9ab23e943bf856c9c1b0e041f28da787c6003a6b9c2d50f65336666c8e4e9a47033c18a4d038c521154282876f03124672668c4f9230213ea65dce0d0c39327e2f185e5019d2b2e7ea80c902192a061788bf1193d05e6540817907822b2c8664cb99236253c47089ab197a1d1a64fcc7f1c5a43346608d2d0a763a5c00790a519092ef628185070b262ef2259c64d096531ce32d85e11a0e2d8485a800f0d864402606c6c30d0d2df62f5871b1a7a18dc6814a5994b223e429b853b09a6003a52cc13314b12b8e7118c5a88ff0c6c0f58ae309f60c5421a8f3486370c5c23f831a86632a2c227847706621bb476f4a81a33205e4244869d0ab614ec4298cc08d6b0ae470f8702891743645e4447f8e2e348c79a426394c60ecc13142cb8bbe0b2a131c57114c62b5c0f5826306321c5c79a836b886a183a131ca6303d615c456b84f304c507f674482eb03fa298c3a081eb1ef20c64131c60f09160b2a0fec2eb166e2b5c35a80d7218a327c38c4163932214344ca4155931a25dc4b09185133605544cc8163133a07f484585111c2626547f78c7683fb058c4ce9185133607f463e422b8ece1da41f48c9c83fb1dd42b38a811f023d246d3416392ee46144cd8155133218fc4c6820112c224cc46288ff0e3a22144458883111e218c5548a1b0f3a45544c781fd1326020c4cf908b04561ca41b590f11f463e4419386b916a2037c2ba8ab502c6265a0fec72b11062aa44cd81fd0aea30345a8899e83fb266c44588631106286c0fe80db0c7e080413183210e22334430f426387822df43b786b919a218820fec63f04020c9c19283c116fa1c446068cb917c105568c2899b131a25dc49988c511fe46ec8df8263133a1cac63988851106223c567881d15521e740aa899f21163fb48028b5111a62bc47d18f910aea141406d8323064e1c4c17081fd0f4e28343e887a30f16047c2a3847f0a4d05564c68977230a266c8df8263133a31cc447879d02aa263c6b9872301b62b0a0aac961230a266c4c691bf181a32ec06d815499773cc436a8a51001e115428341559e621b542f08cbb14a20f04007832703ee0552606c591181941ae2ca906a84c746144cd89610a2226544cd85131322284c1318a8aa37f46144cd8c87111e31cc4bb51bb932646144cd89610a2226546988513132146161aa8da906aa231c4c6897706aa266410086a91c9e1c9c39280db0dde1e0c3bb80ed132a267c8458993187b30f45b2422b8e9e422c4c691bb133208ac3ab88a915fe31ce72c89970e3a192472b8990845726343a7908b23762664394872f0e6226744c9898f0bc208ac4418aa9143631cc3ad80db0aea142c8c2845308fa097c1d790d9176d08ae72c871d132e19241158990a37718fc8dd870d1c2546ee6288756a36b2e345f29112a367140c283859321fb3ebc5de802b09f50bce17990fc8eff1dfc7a451b18e0e46b62f090e69a0b0afc6824d8b882e362a8d4c38b1e7d1ffe3ff8c1aa34f178463f47db8bc603c2128c40b05861c12105c2cd010a010c128820b19ba1f6a8c7cc9d1cee20fa70ec34d1c39338e1e98ce2a3070e8c2a68ad2988f111c6234c378b2630da8c0c4b11ee145f630f82a90c3545761e9915c9d230d0c7484f7b9ef61cf2236c77708da312c837515780ca139c2588e78a2a7) (ReplayFast.packedGroup 6 0x144c480893e975708c44a9806b00da0134037804b009e0ae46cb8c06866f08c44a9806b00da0134037804b009e0ae4603863f0e3a2eac118895312b60cdc4ab806b00da0134037804b009e0ae4603863f044e222c4478add0f3a28ec35584d914c92eae4ad833720be255a19bc23112a601ac036804d00de012c02782b9180e18fc38e8bab1266223c3ce888b15ba256c035806d009a01bc025804f0572301c11889530c7e024c0478091046e07dc100893705d210241e08337068624ac7e78511128d2eae5d5888e992b0c4c1a190369813235c60481811fa908c6118832f12ad30361e0840897571e745aac39f1ea92cde035806d009a01bc025804f0572301c049808f1f992a3e0d88bf684632cdc49982b9044e08c47aa91ab07160e3c1e0893b151e24dc1e7846d12b52a3e1758bab10c206c410f8089056a3832118cb37126601ac036804d00de012c02782b9180e024c04788250fca2a3c31a863b129612fc59c81c5126e08041184a8f8fca1f24499806b00da0134037804b009e0ae46038093011e02446ed8237038a07dc100893705d20d14547831701b602f40808f74966f01ac036804d00de012c02782b9180e089c17e839f1eaa20943f28b37226e18ec51d4b37873e3d544118acf104a201c3f2806b00da0134037804b009e0ae460384bf038a376c18086410e1a24fc5c3853f1be9209e21784f48c5f2c143668d6a89b30e2c7aa42b98572254c26c894b0d32371c0e28a9f0c922c3449f44d981260ae44a9808f0c8a3cec7a38e5885732cdc15c810912ad100e3958d188573136415c8dc512950ae620189331e7617841138a99057206e410e8b3712ae3cec54c81f716aa1f8c6db91a71275100e3618933166e255c79d85e100de01b4035804f009601345bd9137181a18bc201890516a9100e1c5809301221f8c56e8db7104e24ec65183c108053036026804f00d601b4037804b1e762dec89b8b3712ae2d9c54c8a7b083a07dc86c8b55127636dc3f1462f809a013c035806d00de012c79d8b7b226e1b0c4998b3712ae178431781f716aa1f8c6db893b070e29ec3438cf3025a05f25aac1d10126023c118462f9e762a6226cc227114a071459b895712663cec2f08093011e02441cf840b104a208c3f288071b6e08c404e8301127607dc49b82d30c5613643178e0d192a2d525bdc6991b692a7e38e8a9f1bb52cde7bf894b0bc23cec3508c0d16f6098c59b4b7b90922dec35086091c221294531919e981b089c79d8f7f129617843508849114a30327bfc32f12a6191479d8093011e1c747a3c88b15ba08dc482c1f715310ab63438701120a0ab41684f3b9e76194c4a94f3b9e8e222c56e8f3a9eeb2fdc4954f47809a013c035806d00de012c3258e59226d3cee3258635044e024c0478a3b046e07dc52b8eed1e693bd621784fa9ddb178422986330a0640ec2834d8b9b163eb26b9c5db21e532166db8e489657033c27c4b0d8bc231aa477c25f070d193e2ed86990c9e2caa38fc66923711ade35b85490a8e1ea235bc73d0e720e8c34887a885f301a47d58b02807f0be454e803e85f300fc19789f90cda279411388ed124e1adc4ed8fa50e3e32144ba88ef161a06644cf80bf15360e7c5c38f7b136222544508aab07960b543ce8b2d08162e5c16482f90fea1fe40e58ea51b3e35ca642d00d007d2c36197871f1f4a00fc4fc88ef133e2a6c59e89b091df2fe401f46b7807e279435b84f9017a32144e0911109121244776897503322c34477899e961b00fc54d8b0d136123be1a788ee9ddb0cbc3a58fbd01920ee46798069059e4342642c03f190a40344ba4c858d6e2a0427c803f01ee02f435b832f13f227945fc8e2b133e388c866839f0a763a84248880521ce208c7bf8c849dcb199c31346e594b2124486c4625883a1b9420b86249d872cd4357914a9d3f15a42ed8a7e9d2702d42854a378bb628da37dc77720161b143b483c10df6095430084f49d0746947614db58bc23032632c80518c932b64028acf072a0b5c7548c658a7e36d2209d0cf00551046208841298c315245694a4385d22fdc7768d8290ef180448c46b78106154c4f2855f065e27e435b89b1007e14fc43b88ef06a60d3c4ba899f03320e7c5218c6104a62aac7bd4c6181063f6486c8bd30782325c1fc8eeb01b632b42824bd39fb2423474388110a09290e2178b8d09f523be0418887007d21de04184ab0d6e00fc2a980268d6f020c54d803e8ac7079417483170aaf2fc406744ab810612ac2ab8cd7007d155e2b185570bb6290a2b1c55d010627e4255856318ca457c41c903d07ca450c8a04563810615744fc85530a7e27dc4c589e50d322f4c4428acf0e7a0e2c2ab84ab1fb221dc2b190e505d21ada2b1c5570d323f64041855d13f212ac29f82f10d6e158c4cf48778c7e19244e788ef13e521c61c78ad28ac731844fb45578c96158a255c0830956158c2ab855d13f1158e04180190ac600fa2abc5db0aad1ade0f5901d0c21155e04185570d6e267a2abc39f010612ac4f989b11fb2157c7418a4314fe273c01f898b038a27dc3208f1e8957020c4d8853f0bb2192c2ab89f910e2267c16a839f0abe21dc2558a7e94873f642af90c890e3176432586b7a1223f622b1c6670031155e52186b703c2020c2ab907b0ac62dec147887121c903d65098a8b0316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc432f8b3912060f3c61e41018c26199c08088ff0efa0d3c31341018202249c092d1db12461ca40188cd71206319c16a8a23101e0e7c63241018cce023447b91db1246184c0178031010639ac48789130e56150c0cc812511fe2e1c44d87c90202143c05e82419c12242a092c77d069e3b9204acdf903ce298a049c08f1f11024670188fa811f177c2ee891880df0b7c841406d92121ccc4ec406b84ce097c0978125090e01a202fc085010e383479f404f865e275a026c65b1a0e178436a8c9d1a05012e64e9066805300a44a98095125e012c8ed895680970254497802912a6012c1a78933069224dc16a839f16aa20944118807159e0c0c05e84f90a7e1cf47548402809700a44a98095110e24ba014c04d009e01ac036806f00960abc89b805f0c8624fc31b894f0052251c227863501ca40da014c59512ae0134027806b00da01bc02582af226e017c321893f09d218d4047893701260244014895b0ef62c2c37f893b0d1e35ba014c59512ae0134027806b00da01bc02582af226e017c31b894f0c8624fc01481f7011e24dc12083cf0e5220944108bd915520c9c5a880db160d1656026804f00d601b4037804b055e44dc02f8643127e13a431a87811e2a0246026804f00d601b4037804b055e44dc02f86370d86253a02fc04d009e01ac036806f00960abc89b802903ee017c60383d70d72023c5c0871d111e1e744418a1b126e2f047aa89fb12760e2c1e08381167e0bac34d893316aa255a02fc71d111e1e74361805f0482256a02fc029012a24bc109809301223034014805f0edd0abe34c8595012a24bc331802903ee023c49b8093012217d44ad82af078210244128bd9178216fa2fac095125e198c495910f12650abe3bd82af0be924ae01481f7011e24dc12083cf162e20922cac947012a24bc331850d237224fa105c439122100a6014893f0416144c495420b9286082c4a3808f126e16541e783c312b624ec2c88f3120cd16560478937012a24bc0498091081220944108bd91552165406d8b95064624cc16982b88b2b2b0c282859512b5250e014893f00de01b4035804f00960134603863d13f600a449f85131256082c4a3808f126e0f041e7895b0b222b0c3b780e90db516fe585893a8b2b15d42c387590e5e250a120c08f126e024c04883cf0811082e014850d127d00a604a892f005209044a74029812a24bc3378595128e252c2ca89470b7e256c04a892f0cde023c49b80930122223c3ce84091eaa0f041e1838b127628ec288892b0086396c8c7820b059a1b4c160834d005128ee88f84391f1213ec38b85dd01620e0a4a5c095125e1c7428886371256252c327ce5b1f1210e42ef89188b7f023c49b871b00de01b4035804f009601341e791ab10422aa45b289430c9e28ea2cac095125e19bc047893709d216544ab87810b7e256c1e789fb0c6e2d744a545bf812a24bc33784e90b2a255c3c0856a8b2b02544978af7104a208c4108bd915fe2b3c554871d166e256c3bd8c8d1616165449d8b9b0b7d2cde31b894b011e24dc04a892f079e2dfc30b86990bb6322c8654b0b8ef6448c64886d120d52bde0478937012602442048d4507820f3c49d895b0ef632442fa4ab3967e097c531874c953f3eac6fa460d8596183251dd1370c6e27ee38e8af72355136609480688423407c069867a811f28ec26c8933012a24bc047809113f624ac289893f1cfa30dc0078211153e24ec17883e319ea0cfc4ad80db1566209441187c9159e040405e8ded12ae30747544ab392663d545aa838b12ae3dac6f64a9f94761364499838d1eaa0b5c4128823100e36dc1818dfb12ad27ee51d8095125e03ac7228943186e235c2ba85910b1e256c007872f208a0f044fd91aa9477025449789470a2214344958ae9127d1e6e1088e152165186e1a086690c4d13661748095125e0d04047809109b224ac2888513128e24fc61b8e7d001e31a4814821107822acc06d91ab104a1f2408080bd09f237b418b8fc10629136604a892f06820bcc4a3850d179a24fa19bc53f096a2f1c52f42b981aa06ec0f2901e8463209c77e409580d601b4026806f0096013c15c8c070462254c31f8093011e024404a89570e3a222c4478add0f3a08dc0fb8201126e0cdc35c8f5508122d541c5838f078224cc49d82e915de350c19f80b50bce1e7a19bc06b00da0134037804b009e0ae46038093011e08c44a9863f066e02544ab871d11162b7411b8201126e1ca4549857511ae24ac035806d009a01bc025804f0572301c049808f0462254c31f8337012a255c38e888b15ba08dc10089370e522a4c2ba81f710c62a7c0e285130a06141449f843f088e112c079861b1dfa03c400785cb2099025604a893309b20ed44a344d980d601b4026806f0096013c15c8c070462254c31f879b0462254c04a893300d601b4026806f0096013c15c8c070c7e28ec58584d8947701ac036804d00de012c02782b9180e024c047823112a618fc11b8201126e0ba46ed81c519290256035806d009a01bc025804f0572301c11889530c7e089c048809505fa2eac445888d111e2b74426879d1bb628ec59b81c50d5624dc68c8781128e3d541c5874d0a7e16cc288857511ae24aa68cc337044e34644a38dd51d1224ea68cc23112a6346449586ab057203ac7c6907d0c1e235c7298a049a33) (q (ReplayFast.packedGroup 6 0x19144458add1c0a08d447f81c51ea10906048891f0482242c1378a050b2909be01a891b04de0abc47b83471d1d0abe048891f04820a26289890a84df024448f8241121603ac2ca4241806a246c11bc65d042a2a2c2278a6917621f6a0e3c091123e00d448d865d0481049632e8101889e0392048c03512362c4c1978923006a246c01887770212249c47f87290202243c04888fb19fe240c639853f144502460488917006a246c0848653044e0494323890b089e1c9c6ef8c170a0e178c2f280f106a904963bb89270122245c01a891b021223fc3298033005e380c3f18cad0d861784039892921cd040639487831226024448b8035123600cc01780310a8615e47548ac71136227c48187e5109a0bd467f88f7008a23ec6958e0309ba191c5f1890a812300d448d85d90c9a02440808913186e1c1c37e83351bba3bf43159035067d0406048803512360bd447b864d0bb20a240e34091806a246c54880351236193409289231e1e244c048890f120600c43b889270e5e04042bc8ac711fd0496048890f1206040447f8c67101e2b3c4028124838f143c48541258e562e1c1378f9e820300d4006891a8123024401a891b0c9a1764080834f05de1c62080c035123619342ec8fd71246020c49388ff18ce203c6db80730e32436417b81251b15024601a81c7123500d601a8101147a00d408080910b9a2c5448b41798ed21d9c75a8c9c812300cc017918910ca1fa40bc8917046e024411b918910ca321c01a82af0692319a157c03502021c9211bc03511fe46244328101046e2c3c4814237806a321c0198031064a0c9c16e8073079e11b44934179806a040458a403587de23dc48f8237124e040401980350806244c6098917055e05e4637890282f3220c50d8613006600c418e81790c6a18f431f8c11121623ec47f80431f290abe01a80331826245c157871c88070fbc47b891f046e249c080859119da2c2c48189070786100a1f7c91f0a22244c48f8237124e3f3c48f8101046e249c07b8083121e0f0422f890307de0f9c1f68907193a003c53689231e66244c27181a288bf247c22f85111225117e48f8101046e249c2c88b0b120e100e201856b1245100e0188033064e2f64412880f159e2b7c1c7853f1d8a101a0bcc033006205e211bc237122600cc01a8c13122e14342d0890a846f100c4818101006600c422f82370c6a18dc48b83cf064e2f64454869916ba1bfc81c8922846f202c0808033005e00d456e8863164a188448b86b90d321c1437f82c30cc608dc47d445f806600bc01a84dd09d2242c31e880b15ba20cc431853508be2c9430f8425122e172c34c8fab0c1e28040e2823511f514d631e802f006a20cc726845e8807100c29a85bf140a10e42238a6f123116fe309890b0c7a14344898e4511ae28144878c370b1e13ac397800f009227f427a891111fe14fc2b3801512462b4c1ca8d2d120d14d601980350b7d100e019803511ee100c47d863f0bea23fc28885131226242c2df862d0a6a240421c8df50cf63e7449184fb0a7e07ac1658cdb0f1117d631f88f70a26242c288891305fa00cc01a8c130e3a245c442888b120210e46fa8acf10c6248c27d89110a7e306c8c491b5171a241c2e58e80880723dc01980351826245c28984028b7f304c48b44bf8a2223da120c50d121505e6445888310c6286c7e491888203040448f817911fe00cc01880351826245c25f888b1106218c50d85bf12061c8c19289070e22187c3cf863d059609022dfc101123e00d40198c13122e12fc445886302f223fc2df88fb0c7e46242e58c808b7f0ba40f4861b0376242c2cac51311ed12fe0bc88ff0202247c38e86350c7a242c7c4832988720b2c27d417982f2249c041890f0ef61dcc48989230a861cac5c3889b15fe0ca2201c71f12150ca601a80330202247c60989170a221c7447b82af8a1a18d431f890b0c9e23ea0bcc17912260abc3c080350066040448f8c13122e176c4918329110a36dc63f8906865300d40198101123e304c48b86990bb61c7431a863d0c7e4144305890b11f607742748431202e03c461b8b63001d0abe0bc8913006a00cc080891f1826245c4818c67101e321c402888f0e3a18d42ed86990f02182c49181c5013905e601a80330202247c60989170e9e16a43c281791206319c16a880f17b220144548b65121e157455241798e9e04042d480350066247c609891702f2198c5a29051086a3bf20bcc101123e0bf447d80250c7e241c38e8c7f1116172c4319188820305e43bb8101122e0cbc3c189131246249c019802f006a0abc59288650fd2321c701806111f62a6c48142af806218d431c863b121623ec3939065069223dc4818199079e3baa0bcc7770202245c019803511fe1e0c4898179164a18e431d890b15ea23ea0bcc9270c2600cc018886510c6321c4558179120e38f430e83290aea243c4818bb9167105e6175832f12461ca471587190bce05e4487857916ca1d6448183c101e22b820bcc1791982033c2ad82831fb105be51a826711e90406157816f02021d3c32f8a8d004a01cc34c9051097e22942ed868b083242fa0b7c16f065e248a0b7c16f055f1ddc4934115924a04520b7c16f0f06244a0b7c2af121e1d2c47b840302de47146d64403806600c459c8903079e0c9c5ec88251c36290403942af8066) (ReplayFast.packedGroup 6 0x3d4c87547a5934a048c46a82d511861e92505ca0113b22354827899314162694510879094170d2459d4a018e36013a4fdc18718a5256e61a8e831989255e28789c28fbb476486c42078bea1f741034953a3ce393a4a7c4d71f61252e3c18b0e928f477c7274943840228b475683c1181600fa08ac8c7022924fe8638f8a92773a9c2d349379dfa0cfa04ac669012924ce3348df5012b082c56b80948eeb1dd4678492f8402245a368c0890da23e62495c067184919d62ed867485db0bb4844492785d23a42491c34d20d1247e3a0914d0d4d133e21a90d8826f178c09b431b81aa0d340f4831a81df1c2426780ef01b11ab613f87e2897710ec35644979a56125c25d850f08be1e0248dc0770ffa0b2248bcb6517b63ab2489c7210f062b24059490f81aa0d0c23f490d8cc6189e1a0862692170fb456649078282101a307c3b70c1d240e4c5861d12f524065b086cd1ba6003a47fc6611bf123ee84e899e91ef062c22b48f5802e07ba45ac993196626d2458c5dd0bbe031a356c6ad0c21185616a86bb0d7a226c44a8bd915fe2aa438e85111a36185c30a85f518221ed43e280ab01c10e960e683a51e3d22ae7ad88f890d705442a74105820a13ea433cfe30f1112be0998e87070612bc1df486593ee27b41eb89f286ef03ac1bb8fca8387099c0e14851849e1eca419ce670175151629485250dbe1514238480b9af2203a3f4c6330be91f961ce91bc8f0f217450d8d168d6f09e45ec8786855f16fc201406f855e279a001c00300dd00a601486b68fc700a443547db800600a465847c9800600a476442fb8052000c17d47b18052000c88a47ad8052000c514446b800600a423547478052000c3a347a9800600a442847a78052000c64d47a5800600a448644298052000c21447a38052357a220c003005211023cac00300522ad2138c029000609c23c8c00300522a9a26fc0030052137a162c00300520b120a0c003005205020eac02903a91e3e0018d668f1700a46d14787800600a45944781800600a443345858052000c2c2477d8052000c8c845d78052175a1ddc02900060eea1eac02900060f523a5c0030052358213cc029000609e238fc0031d491b7e0018d9e8dab000c65041cf800600a40e746cf800600a472e4667800637aa32ec029000635a22a7c0290a9d193e00180291aad002e001800a8c9b000c3c5463380061e3a315c0030f0d18860018029141917d600180290f6116fe01480030f59165600180290f2915ae00180290f4d01de001802900ed14d60148790897f00a43d4405b8052016a238c0290f49117e01487a2880700a450543ef805230a219ac02914210c96014800313222734468897d1802268a177c0290006265c4d4919311ba260c76689ea855f26644c28cb913e10a2674a8c4f130509be382903f05a1095e27a91570055093e89f89bc848344d44f942358cde11c210bc9f7137a27bc4f489ad0b9a093a0e3c68d09a60a42054c5e30bca399a036c06d116902460098506809700a4001881905ba285c4a683d91ae23ac40bb84c71aae01dc05487f304ad00d63948d1280673cd406a8ef48063163c2c9800e805f163c8cb40038122247c01789030006319c47f804b122600cc01883250a2223dc06a8327079e249c169803512361b2c7b484fb17921c6431891808007024448f804b1226000c01a891b190e223c72c850d042e245a025c0030122247c01a891b0096321c4478e590e3a245c3248216809700bc481803300620c9c39183cf120e2c2c49340038006321c44781c68007024448f802f120623ec02588f70a22244c0018923006600c463383270e4623fc1e78907124e0eb47c041c78006248c048891f005e23ec02588f70a22244c2b380350482246a001c8fb009623dc048891f005e240c01a891b006600c4001890f0106249c1e78729064e2f644548b510aea144c509890a800700a4048891f005e240c47d804b11ee000c458872b038e23fc63382d5073e203c6438acf100a223c39e8a15013a338438e854704fa17cc76b41c78122247c017804b11ee144448980351236071c11a8c87111e090638e86350a2613e448580f5089e1c1c8894235805e240c01a891b006600c463d8324838f145c048891f005e240c02588f70a22244c01a891b006600c429f85651f5607940e38327064a1c8c1e082d3120e3d6c862871915de178c2f2812f1e55071e048891f11ee144448980351236203c6438acf111e2b7c38e89070c6a46c2025c02f120600cc018804b11fe08d449181c712260ae47b482d305d614fc19289ff120d071e06a834d006a246c0e3812501ca27f47b4847f1c6908d60258d5b11fd012e048891f005e240c01a891b18ce2f6464388a9111e195c02589270e3a0494072890b0072143432185051226245c2ba858721de3e945a8404b806a246c11a8213009508d601a86cf1235085e72b890a805f00bc4938091123e085c48984bf006a246c46b86e10095085e0178927006a246c2c886de805f024448f824111f608d4489802f11ee0a2461b80351236024448f844f14262a2c73e8e571a6215d40078917121e086c322872f15261ae431982170fb500be61b88fb006a246c502802f01d6114c6ee85d91dfa0cfc3258334846b024448f803512361434288890b1b3a23da017c091123e00cc01789171cb2))) (q (ReplayFast.packedGroup 6 0x27c410082f5139a196c00689eb0b9a27ec4fc80b31d5a159440991b310c610fc7c3456b8ad6278c3c18cab131200344f583311612252c677899d05ea27c4354842522ae2a5c7b8885b157222e463f89be8ad727ec17a89730b52143c54d856b1399280e7ac8f9d11130bc4405ca8117f62fc42af8fd90d8e38b4679825f19821a2469687d5891e003a2b5c66b16122ce444482f10cd62ce454d804512ae19645f88a811c5a13cc0789126866315ac19889888ad70bd40068f5303e615aa198cee113c6194c17a8973044e01143ea89af0e421c9c1988dae897b12f42df919a8fab0c742b5c65305ea244a1fec56b0fa90bd680682f51ac60ff444482f1101522264fd87832129202e17a834b11ae28140758d151b050ff617a834b001a0ba406a8f51151e232a17ac3fd05ea189437bc66b1f3518964c489af13e208044fd89f9001a27ac4ce80610cd62dc44e643fd8ca60bd64d78989001a27ac4fd872721460d444ce8cef05ea27c460b89cd0c8e00344f582f513e20b544fd89f907fa37947ac84b38bc22c6a1fec00d13d620145ff88b90b962c6c4df42f585aa202c51641118bb231045918a030c4a3bf2006c3fd001a197c2ec8b6112261bdc2299144801b0ff4006899d209628a432f8a8d13c627ec4fc82f5135e0b542598111122e07dc41cc6c31d3112ce17a84b30cbe17645b08925151a2c6437b91af00722b2a1feca291312197c54689e313f627e44f88a3511121c9c4ce834b135e0b5449789d90bb61a6441c8fbd16320ff40074a3592e6197c54689e3209636ba514c65f151a278c82589cd201a3682511d10d0a09024e21c809294432cd423649fba01627ea50bcb8f16021c8a508c2b520b906c60d8821e94170f9c6a149fb8d8a324c4f88777139a1de44f18a7718961da41158c9d12160ac44d790150cda197c4c4912113d62dc44ce8b5b1b41250e04183e904ca3ca434484a70ae51fb63f686208eff055c00946fb9f262be444d851f0f691b9628789708d9f15747f4812d0dca3a2a2e2cd591aa22702211ca13089e1674211456d922233ca12dc571123204f62b78a630aba3fec09e825a88db10e40478c44866f15bc531855d04ba22ea184c66f09ca11e2146c6370fe10346021834d1ed2034470e4287897e1ff2137c64503a20a1a0c1c39f060e39ec18080bd0bf21c3421285c482df15e42ba896911ae2692046d11d1f49013e2f4816e803702344bf804f13260c244e981d1065e276400d87770d8a2d5c3b4813500e632447b783e7099a269414682d5013a194c40189d51436250a09ac1d111c62a24401853f102e1bea027c01b0eee013c58789a4809f060c039804f13aa0cbc4ec801b0eee1de44e8808d12fe04d45ad8968830711b400d4135991e331a027c32f0212276200dc13500e600fc046897f0612274c38d88d5009e2764829801b1326074416b87a6803704444e8808d1f8a270c3c1813500e625fc18489d316b63b844ea85cd1296269400d865b087e15948d94135822227442b6803f011a25fc18489d30efe276409a8993030627ec3c18a0b19121a3c19b83e507c61b1c00784e31ff209ba19bc11113a215b43bf89d90612274c01f8135132602344bf8a0b19121a3c3c189fb05e2060c6848a11066e1b3c034825f1d0e318c45d80130d923b9a367c77f13b200fc046897f0612274c08889d10ada04d44c9878314163224347818313f6284419b86910d263f144e181d111aa04fc0ab8c2d1a5a087c83b834b12d21b3c44d854f1d512846178828b22ee0efc0ab8d2c830700fc3bf89d9026a264c4fd811113a2282c3c1808d12fe0c244e98135132607443bf89d90ada23547e2839f13863224347818307820f941f186c7001e138c38282c3080a20946b186cf12d1060e1788783196a0e041c1825f04ca473419b821f067e060c3638ae7001d0cde3298d88826b0c240468a1106a204d401f8a11068a2694184808d0222274409183510efe27644e9897f07160ea41d58f5b0f063b8467984e713aa39e442b8337094e1ae416882650d11284608889d10f061c92506cc9913a9282e046897f0612274c31d8ee113a91dfe088877f13a1044638d8111009e3e92088c5a9011a044403980250b5202345058969022b0d4408a4a0b807e0c244e9871b009e276408489d5022201cc046897f11aa35ec23381ff12a738842be857f0a9615341574111807e1c6c02789d912a6264c08889fb8612274c046897f11aa269409187468223254c2d4811112af0bc45f88b0d177638b42258df101e2169c04283e513f504461788bf1011a16a48d38c7f0bd2044468686a892a70c240468e71138602347cd90ba811b02348068968811b282c04689568cb713d44a984f8811b02344c9834f1cc2143c50541f38cb60d240f9408d811a14fc46a91db09f2276405e8777007e2a6c3c889a494172a744e84957949e255a046d17317f2264c197866d0eee1e0c4ec803f13a20e7c75488a10f3a02344b48d0b1536048a500cfa90ead0c2658a83090eee00fa3d2c92518110c2658a878306111e862ec8c7e86131e841848699001a371c4528b7a861328043a787a112fe27644ea8309132600940398c550f49230e4528dcc8f4b23544d2812304021ea2184c65f0e4e2d1438b8f35061232923d0ccd714161e840238a0113b21d3c7d287a51326) (q (ReplayFast.packedGroup 6 0x115e4a98d7a87fb197c01680270e4e0d5409a802d004e0ca41fe89471c9e115c32d84f308d61a946b9446b805a009c19489a312c63eac8f843fd8e4e1aa427d830f0c190ca60228665167610e423a8355088e0ca4839435386a6402c4d143538ef203b607689a6826b009c016832f0ca626bc0848b32809b1574367874310a5009e09a8027009a26c2013c74f06a6269c09a802d12c6009c72b8d1e804f0d4c09a8b0d004d0d4e7708135826a2a744d34135a3b604d44d7802d15ea26348058670826b268c076d0b7005b00b4076898c805b00b437b866d005903b6016866d005a197c4bc82fd005a18d409a89a9065e26bc01a8c890d1e1ddc3c186530cd626c44d380ed135500b60168726826b1c8409a866b134504d609a8271865e26ba09ac7210cbe2d6c4c68ea312f226a413889b1026a296c039427193521c8431a8b5b131a3a8c4bc803519121a3c589845913560d4c4d3874f01db00940398e2b04e2006c0768a39144a2462138c6350a8609c21a9cb5b131a1c843298a3a805b1c8419789af07fa1e0c016853f06a626a4479846a86a70d440418353004a211c03944619be613e427a80c901a610ec2ef8622805b3ef427c84f5005a37cc59a843b21d900b6041835306a226a4235802d20490ff619789af201a25e44d2803511921c9c3908ac906a21e0c4d8898d134e35942a183fd113622544038aa910021d4423081d113511d461cf8b2d15120c1c38982d90a46148460a814309821d42235c9a3065e26bc3938351131a0e7c3908783134e2b244d8900d12f200d40e8864702e61a4c3488877134a35942a183fd165a226c44a871305b20b6c4038f43100211ac1834877865e26bc56489b10e4e0d444c6839f0e42268c80689790c8e07440b9868f0bd61e0c0128073163238ac3638a39144a21da51cc26504be42d48bf48f3a0161cd4832897901ee26a401a89b1118e0d4447983fd073e074444d8b2d102a201c1698307017a28e452b806e9473074451c8a96927f10ec5f5428594a6298c142828b088615c4534808314de0fc4362893f1f6e10845bb4a6f921629cc5364a699fe63fc252dcc4b192241ba527c97f0106262a524c20507960c820b6c88f0f3a220c50d83cd02da101a046c7351f4a1dec362808c8f8b220c55483cf15e243c450e8e130bea0b843e280e0943b18fc100871d143a0c9a51ec3a321b5280e227865517621c1c0788506916325a44da83d905ba3aec3e44889916241c242cc2d5110a2014181888f0f3a220c50d8edd172a342c23880a1172121161e788090b562d42404c8af0f3a2e9a3dbc9df0a2214344b78ae9139104863db812113dd1ede1138fe30f6e089c7f188090d1e279c0e8853f1cb2216444289f110aa1d341c5884490b33964442880510aa074429f839f108b39ec1838bad0bf104864f3853f11c228ec19789df13e2150c2a5854d0036020c4f98cb9140621144018805100e205c411889b142a39bc347853510a62a0471687d113761f6404f8e251b860482422c9e7065e27c451d89df0a86006c04189f31972089c17e88891e79202629f89e703a2211473f889b149220244028859110a3c3438e8a3c949307441808e7b0e1a2ed46448a3d93de0cbc4f8484587160e7c52489f08aa3016c42285509477095c19848bb8cc210e42748a9f08f2079c022402d97f6034c6798b11005a1b1c0348fe7019107e64418a1b1552221403c81f900951d46754889510021ca43ac83d305560e7c17a85f50f9a1b7c29188130ea121ee57184f9117613ea3a8c79305b6047a338c2fd153619c443d85750a061aa432d841709621d44015487b807e21ec4538acf1d5228d629f865a90f7095c01f872916a23482338c73504ae2a6c01f82fd02ba1e32237c1e71bf111a600785a70a0a3ebc40884f909f63a1447c415d90f6436454d815d1c5628d46e48c31192e003c36382cd04ca28ec3388fd30fae0934381846908de444c27d4a3ba1ee23e449d80b50a0928d657184f909f62f4c45dc4b10ae6056452d47d58faa1a22423c65f165d1d4621a803f217e1e32150c267196a342445d42578ef200fc17e873515060a8412b8a9d00dd095e7e282a111c22a0c3bc803f05fa095c3ec878319563cf4192c80704f1095e54182fd05e22fc451487831ac631fc12b85650ad23eac7b88cf304be13ec7118389070e0f9414586c718c50a863c183251ac61c847e28779007e2a0c17e86a922ae3dc47188c7f0a0601cc2ba82a0864b2a745418fc516d61e0c39287210ef200fc17e857b0ea2006c138853f1fd909c61cf872905fa1cd4754832505de226c5678815057a2d3c4bc81d104e11d463c187210ea2211c6794a298aa645847148a8122d527ee6d9879092270f3c3d4485b91a625642df42718b9a226c44a8815100e2f54554842706022cc446982708f870284191419f8a0e14142c78f8482271a1c70f870481cf067c07381128af71e0c53842bd85aa0f3c6f242238442088c70582bd1a8515de3e185770af618840708e648dc31b8464e48138146050c08f462582421f34310456b897a16ca1fecb8713190cc6197800c85eb234c1558620838708340e140b387fa066a006c00d0ad60bd43358912801b15ac17a89130cda003417a89fb0ad60cc405987830e4a244c4d789891026189416e8d3f137d204e2b589af0662) (ReplayFast.packedGroup 6 0x1a44201805b106211e42fc842d000e0024173841088f30bc474889690036275c0218ec713b218dc38e888f0f3a220c554888b10c622142e6808d09d223540e2831322920c644bf804501ae127423c887d09ee10fc4ed8b270c3e45f459882290f2a0f4c77d449d885e10dc7a486d28863010c50943f38192033c1ae436183a2060a186c82716550b362ca8dca846b223c3ce88831436221440c83c3046909863bd876a82db22cc06440438c3627642c889db1f3a00c43648575061a18d40b689a502462d4445488a7115e205457f8acf0f3a0d841d183a1073e264c1f989c3008618c44bf8431059a1a3c13044318036275c2d488d50e7214fc2a78df50c4a12744e98fdd13a90fce00d89d70c8618f472889d313aa25fc2ec895c86c31cec202868f0586098638085b70e0508d616e838f178235141b181f706c105b630d89d90b22276c1f985750b5223540b689b520a638f4049838f1b2a366c457899309421e745e8840704fe25a40ca854e82db0c3401883f305e208d400d89d720aa0cfc4bf821b02d908d618686350b1e00c41f986c90036275c280877f0dee400c13089d313aa03c431e863f138625fc274843104690c3630d859113b6163c01883f30aea1d440919053061a1d0c132877f85e238343bf83888e8716444ed861b1f3a006c4eb89d90e3a22145678993142a1a3c1f980310aea1d44091905305e2163c364833f056a38342838d091b310c361f980310b22276c30d85750ea2048c82982f10b1e1d0c19f8339056a38341d4830d203d1d0e2c889db0c3615d43a8812320a614043cf85e71775186e1da899301263fbc4da43f38b2200c415d86c90aea006c4eb87430f8e274c3d489b507e6024c4c98e9913aa18f431f89c30c3625fa3e3c01b13ae191431b864312fe275481089c28f53006c4eb89db0aea00c43a18fef13b20f8c4d283c11f3a1d6445488af0f3a201c31a87a91386192431e858b92fe162c4ea47a98aea00c40c6874307c618d42748dff0b6a37d23a1c9db07821d0c1f98fef0ea3006c4eb8f9d18e11d0e00d89d707c626d4390cc511c791bde00d89d70c8a18dc4bf90ab13a9162e30988d50bd617640eb8993015e0bac2c541d7873e1ea416a81d68d931b2401846d3a31a3b7a367c2bf031a136c00746cb9ae23aec06e833489b30b5475844839d8221aa09ac135168901ae132825f00d6003c241848d09b119964e9863713a918c600d89d70c9218fc32289c313aa395c4e9462f8d22117a312ca13151613e42c98fae8c4726d450d8aa911620b74758447588ea2742306c5131385175656c8b2a8b5f0c4427c44f381a208ba271c5cd16621eb223ac01b0a22275a22bcb0b13b50a967b48968835306a416f832085372afc435422f8a2225a20bac425175105c64bf814193a2006c4eb850d1386274400d89d70a222ba44b440938036275c04989db06be171482980f91d560e3471e8af102d60504203416b871a0b5c4128823100e206418183631c4a0a940ba80a3028618920a0c01b13ae024c4ed835f20a6171407c8af11d560e3477985af0282208c202829f0f9105061c682d7100a206418183631c4a03fc152814081f30e3416b88a9114e22bc4038aff10321e745c583030e3a0d8c71284071dba10141178147053205ac05188ce81270d7c07c8575012616444e8416d8c7e275207cc38d05ae0d7c2798457134a0f0c0b888851106223c0b6880514361e745c5830317821c8c76e8405053608a405080f908e905c60c7801b13ae1c742d789d10ef6171c27489c30c7a19244ea817112fd115e279818f06be006c4eb845713b236dc442871d0b5e27443bd85c709c613a448589c30eda18f436589d48b5f16bc04944f386be006c4eb84cf13a2024c2ba851112d2141446b80db142e2692267c77b156111763fa82c88127006c4eb89b5071a1174288871d0a1a25a431a89c3099e200c5548e3d13b6463c369863113aa18dc04989d2899f0b5c00d89d7060602f470489d311b618dc09289d488bb26d41c682d7110a220c44788051b6e2aa450d879d17160c0c4ec8e3d1b86276c22e89a507862f043918edd080a228c114829b014211d607082c90ff61f1a22ec4570ee6313464e44579df229b448543fd8036275c322863712fe3c8c4ea42f384fa1f8a046c08d121108962ea86328087006c4eb871d0c6a0bcc1fe897f008604941a689d5044a18dc4e943fd8036275c38e8e590c7e274c31789d485e7006c4eb80eb17ee2f441a182f316c625fc03d863f160a27521a9c01b0e3a275a138c9d3010627b2103c2f71f0507b671185bd070d07760ee86511bd106fe27a84f9086e47aa026c1a50aba013486c845c816f1c643b7868706f21a1c34281ed037e24b421a80b70a1505c632b877b005904d62678a3081db1734592917d040d00b62f0895a804f009c1a989b0804f09c407681350f062c240168a3501da04d44d583fd0e6a1e0c58489a3135200d43a7802712f218ec2e6802d12c623242bd846708ae179c3cf89a1155636548ac8c3f15be3dec35d889b114205c440a879d174a0b1222bc0ed026a00b43c18b0908ae15d4576850288af009c1fe80ed005a15ec3c187251b2a11d2076c3fd026a26ac4d48035004e25e401689631192269c07689a30cd61c9c1aa846703fe115c23acd3f00e511ae29f8e3f09f1)))) (q (q (ReplayFast.packedGroup 6 0x1c4e8809b11062aa467190f106da16fc3fa888f0f3a221440281f91326089c0a089a502460b545a88edd05922d320fec00713a2006c4eb851103f90bb600d89d7000e2744288871d03fb25a42868631138625fc09289330cc907e600d89d7000e274411781a3136a0bac17e809b0e9e006c4eb800713a203dc0fc89a506ce0eb40fe844d17ea274c39f897f1cb222d45db805f110630c483f8aa91276338c3e289d505da41242824401814a1f0a1b3c01b13ae001c4e8809b03f2048c4d280f7034626d41758f6913fa12c47ad844d12fe18c41a987510afe1f1450641f9834626d4175801b13ae0d0c0fc897f06ce3d7420089d91d220354318843b071644a427e44018686068c4da8367127e3d721b3c1f912fe006c4eb800713a2274c72c888315520d0c18e80f7034626d4175809b01aa05bc77788ca83f3001c0a041a38346276400d89d7000e274404989930136143428889c312d203440198f6912fe098c2b789d31d1a396474881f9134909b61e486d508021f3422f826d06cd031e10c88cb15aa031a025caf105ba012c002864e876b0f2440485ab1c79068e04d83c9000e27441c78dd71b61026e0d189d30136264c00d89d7000e2744288896901aa0ed2165c2cb0c0645d21dac00713a2006c4eb850d1c12270a0d1c01b13ae17ac04d8993000e0ed44ec80af085a25fc72c888510aa068c06a845707160e3c4da82eb08920c644ea81c503de2a5c4958a4688af026c4c981a30036275c1da89d9085a25fc32286f115a5113606a90b0885b006c4eb809b000e2744286842c8893026c64c8992885b264c00d89d7000e274427989c2876b276c04d905f13250dae06a822e853b17741b54135834a1d0409a409b8136276404989b51fea276a09ac5c9167d026e00d89d7000e27444ed850d073e1cd404989b505fa270c2088885159e201450a868f026a1b1414e89d50bc2195422681391e22026c31483eb08923db468483b4853b001c4e889c3082222145678ceb11aa2e1c2a589d31cde12fc3fe8a150d1e223c3ce880510aa0e7c14e842d0b62307a218c2db0c6510b61b089d2853b006c4eb86310c6e0a744bf44118036275c1a9863520da46e433243b5996a43641c18381025e099440f42e7894e1a1214ec9d30bb6312214dc5cb18fd09ce2978689025233ca0dfc5e90bce1a0c26984d11d2614ba0d1c969000e11d20bfc22b0ec6327413289431e522ab20b8c9392032054e1328c9c827b15c409e40af8bd202bc2f48093184626d2057cd0f1325023600389d10036275c2868a131385010e003801b13ae39640b84007815e276c003899301262c2c4da4007815e276c00389c30086006c4eb808d0e3a144c31a863d1586140c4b4803913a90236057808d08ae26d2046c885159e023405789db076a27643bd80430b5223541c78adf02fe0f0461c408d815e276c3ba808d13b102be05789a50086054c46b896882a7006c4eb80070c1902be057861b13b102be00389c302a63eac04680af037e221456783cf11062aa446a8aff04f2264c5bf86b9034609cc5d7868f09f23eac06b80691a6e139c0678487140e12da139c3a11f5616a446a886b092a2dd403441a3815e0f3c00389c30b5223540bf81a2837f006c4eb871d0c8618f44e989d51be6122a0bfc885111e0a74567879d04fe1cea057c01b13ae0f3c00389c30b5223544da817f01260b741c78993015e1c74442829d159e206413940af8036275c32186310c7a274c4bf89d5063602ba0a9c153071e06fc4da415382a614fc031826b011a006c4eb83cf000e270c2d488d50536274c59a829d0e3a18d428984f903c237cc0648968853b22147d18acf1dee153a14dc6430e3a22147d18acf0a9e1a4439d41bf82a609ac00d89d7063a1d3c00389c30b5223541c5839f10d6264c17581bf13a6190c38e88850d3e097c42a8bb70d0e172c5d24153811a006c4eb831d0e9e001c4e1817f03460e2c1cf899305d6054c12f8bb6837f0bac0318067166a07ac5fa90c505962d220d1c01b13ae0f3c39e8ad31136228431a86430c6218f4403879d0b16274a0bfc01b13ae001c4e185a9136a024c1c78adf13262b4c44a86430c62188c4e9831b12fd054e34f806704be468434487170bc2176c2f384930a6202248d48ad2800f010c46a843113aa001c76389d9011a05fc4ed812303462214441888f15fe2b3c554879d04f22dfc4c986b902a614fc2b28fab0e7a2b7c34f838b136a0bac12f91a11e7e1a242f38c2682a7010c76389d909d20c342e0818f080e0e3c4da81531a6d068e00d89d70e3a18dc31889d312fe37d41058b3500123eaa0bfc0431d8e2764274877b1e8244ac36280430ef6171c0c7853f011a1db41e0817f1ef6068c1c7839f136a264c17580d519aa1a94382414b9f56016e41381be801319a42374007800e16844e9400780863b1c4ec808d0036275c18e843113aa11642d488d50c6e173438e88851116220c4478acf10c62aa43ce805b0e762b4c34986910a7e153c7a08fa3029628f43bd829d13b62cc41e99053079217d403b882f0ffa307c00381d10452264c45f830d0ea63bba003c805159e21540c185f9085a001c00487ab0821016e2d4801b00863b1c4ec808d13ae10c44ea86370b9a1c744428855063a116446a838b071e0e8c1d0839f136a264c14d87890d1e) (q (ReplayFast.packedGroup 6 0xa8602682a10706057412f816500d212c427d815d009a097c53182a117e238fc62d42a182ba01346a18bf104be04a405880691ec201346a18bf1016213e2115c26504be2fec8bf8fd9001e134c74b884f06fe2fc20aec04d1a8605740fe871720b643620fecbf119820e220aec04d1a8605740fe821f97e202c41c441fd83fa1c5c86c868d083213d20fec15d009a3ca40fe8cf31a862cfc3438f5b1ff61c5c2f380b118b5057627c815d03fb12d4253868882bb013427c8f2900d2468402680691c66350c00987170bce176c80884f9016b07f42b9404d802601341be837b17e238ac66080b1025206140ae8cf30d1202d40b6c4931e4a129c27e40b59862134c53b404d9c5602d4026801302da2fc42f38379192e05743468419083a123427a891109f6140c28391b51e6e169c2da916282db4364873816d0d060e1c10f81a51ff61d1425284f4843f4364873816d0d060e1c05a804d043e34241f48c9d1eda140a0b6d0e7217e0a841f583e9001e05b43b18a2323ae33420b6c2a102da08aa150c16d21ce43640098c31043e1e6453182a1001e06246be91e90d4e3fa41b7868885430adc47c8a4b0d11087e0098c31217e436405a804d03fa087c64b8468843f436400980c91f2202ec495818905a247920fec57b1f8a3e4470c891882db004c64b815c816b0bac5f880131c561e7c5208e3f0176062405a815d02da097c1b78f1c82db14bc34488df1eb5057636d8ed2816b1a0c2978a2b1eb50136009808317f60fe402682b70a5e3d6c2448fa6809b38ac5fd808300260fe4769815d0a7612448738f910bc215ec715804d0106004c05a865a82bb020c715804d0026154c7ec8fe721ce02042f0805d1a9a14ac282850319ba24b405ac15d06aa231a009c2f1101605b40fe83e705e2004c1a4833921321de45f880b5221a2c8474d84f882db05b40fe401383fa004c0b6c7710349004e150816d03fa0f9c3bc82f112560bb40b282d110c22b84009821f07110bb61f382f112722c840ac8013067e087e15a8a57043d0a860b681fd07ce1de4178813d05410b460b283be854332d42f48267150905b60fe83e705e205b41688a0b196a30b413386db02ae420457090d305410b460fe82f117e205b41f387791f22295c5a281b710f507ce8e081f283fb07f419842078bd2081a152c2f117e238ac07841fda34e0bc45f88c7f0bd207f415284371a190a96152873518fe17a41788bf1234e0bb448c86a883fb1cd40fe82d112290bb6463866b0696404c32c42d1854a1cd417682f117e231540fe802b21f6231c8078bef202621ec1f283e30d8e003c27084770e063db47da82d085db31541788bf10e6a07f434e89571e4e2452152cc55068a231c63f82f117e238fc668425b86e202ea117ccbf0e760e7c4ca41fda34e315412b81fd1296265a0fec5eb18fe252c77087831f8a358c35491571ee107e600f8021060d05b63b88f44815f01cc4de409b807e27da049c50d0a22273c09289748017220c554800b0f6617344f987d91589002e447879d11062aa444288050dbe13b427787f90c9a002c3df809313820e3460f83030332065c06140938af22b143aa87d90d760bd2046c3af04be05fa021ca6300b5006e0b684f8800f006c4eb800713a2010c385870d011a276404d899301260bb44da88850a1a14440fe89c312d20694057891f08da274c5ff81d112fe19bc0dfce5b21b2032466e8abb017605ec7ea41a3a2f61a2c3438f3f09aa38320bfc2cf0529050604689d90136264c0498ff51369048e86c825a8137006c4eb800713a20dac04689d90136298c2b78e8d0ae2010c09185c51c660a0c12f86a7030a005476f86c71fb606fc2494123811a276404d85710d4e298c00389d10036275c286851109f6270c4b4918f23ae3c94899409b8036275c00389d11ed208ba046c0430e6a3e94362804312121cd47d28a510086242404689930e6a3e9400389d10036275c04d881f07d21dbc288817f0549026e0218909011a264c1758bf1015e033c39a8fa50112327400d89d70136275404689930086242452089d30c6e0d4c4418a1b05d61cd47d2870d203240ac4d283c10646036c28580bb09a20dc41be82728137010c2f0808d13261e7c484408d873e010c39a8fa512121c3400389d10036275c2868511138625a4208918f110a0fa436e880518560c0c0bf8db28087048c00d89d703f2264c04689d908ae274c0d189b5073e026c3a780070f0a274446a854d0a9621144d2804307fa22144418aff159e2aa413c8a15232a338c1e8868f08061df42df8a930d761ae44ea85e11e463c448d0868505a2044c38086550991048e00389d10036275c28889690a1a270c0fc8993011a27641cf809b170e2b4c318897f028204944d281230c2a2752091c1f9132602344ec839f0136001c09189d088af07e44c9808d13b20e7c0d189b50136001c4e885db08ae31fc091c9a50246211452f4457811a026c3a7800700361e14224c6b9085b1a642ed8687188a1a14264907886cf17a4602416f893e1e2a055c0ab0c9d023617688831552026c00d89d7000e27442868511138625a40b789d5011a36742ba81230eb105be0fe801b13ae001c4e8851112d2026c17688831552338c4458863034626d41b3897f0f8a26940b782f1140a03ac63f8759087e172c1e08ee886cf) (ReplayFast.packedGroup 6 0xc845ca8405080e07dc06d822d031e03ec4c48973021e04341228207017505260068d09133a27d41c5870d017a05842de8c5b0fe201a4869804f06de18d414586870bc2176c6e485ff13e218648e441118106094c86c8111091e1a041c48d050d9e141208ac083013612ac4cf89ed16fa1fc2088c53d0106094c86c86cf0712099485a40118106094c2488abd0a763f647f384db0bce097c87c8293070a3a9c15f8010821704cc363410984ca0f8c504410593fa12c422681bb1ab63d6c7e040e18c6e18f44cb8e09132102d600689e112e23ccc4fa408d98fe0bc404680bb025e003c1f18339067e415415a8e0d001a3d8c1ae407393f225d47f7807313620bc446b8a0501d631fc26b841f011a032405d8dab025e169a046c2f1037a45bc19f407393f23fbc4ba809b00e627b4070899f05aa024c4428805016a02f4069826f060a0c0c353898b038a0e2c3a6808d14c502d64fc84f9088602d2049c9e501361c7484d8637012627ca05ac9f909f2298c27d80b513f213e45318dab09f6041420d8d6c820b27e44ba84f9027a13ec21285710ade0384039831d1fde337401580bb151604bc4f98f5f04650386039831d05d63da44fe83ad089a035409e855d0ade298c2b88e0f0e7e0a0c7198bb700be30c400a8f2504e501ce04d8fef13ca1aac2368a60807f0034355846d1fde13e427d856f0ae210d486c813d19ba41f405d812f1faa043c086810b048e3742016cda50d11009e277878e8027178452b914508a63bb41998506801b009c329800d0eee00b2006c01300e604240828025004e194c084800d03e60444655400d807e004c197878d0019009e0098073065e00343968109022a038401f8149201a2a6c0138c7721ae19c46644149820a0384084814881c3402c564866d01c1067604181408213042457a81b7002601cc0ce802703220b74197822b001a00fc1298aab1bca2b3c5f8846b15bd0676084904b15ea06720c8cf3507f6111c0c84109821209a444380e084d304241a780e084af0c2c2ab41b7836e0d4444341b786a204240db421f8a8a1504292419191ee141a0aec89b112a2f645548e9c822b087c08a810502ba260407b88d9002601cc197800d0e5a0e3c115803f0792095c4ef80e1004a0d1401383291f8e0b7444c90d713ba2f74163840704d21aec0c886910589095e0098073020a0574197800d045600fc1e4821f022a260407b8653021213c44ca83551b6e229c12b875b0aea2204281850508aa3b5212bc653002601cc35c89291dfa095c40388b91792277212bc01300e60f24197800d071e1cb440d889b06c6330c12a868f1b6904261978109001908ae8058c9301c1087e0ae8da9036f231c070419d97d206da0aec88702ba476c006415d8692004c3368ac90f1a00fa0a4c01310fd02ce41288a90292102457888d301650456197810512d6057408a89df1fee004c0398653159200920aec105201a25aa08ac10512d600343098013022a203c8318bef0cd61e9208ac10512d6004c0398db7022a2652070c0e10cbe004c03989310e4e04140128345033903860ae81b701c21c943bb8105033b067401340e182ba04141a2802701c206720aec105002605740708e2e82bb0414009807302ba1c943bb802482bb004c039832f001a36dc453880f0e3605740138e9d01c2026a0aec01300e604141a59153084a0574115821f12de143c4e4422b92da143c4e3421f802604140398e4b0e921ddc637415d93be260472589dc820b004c03983310e5a1de401f8ee1151a3f145418783153a095c31a8725020a009c51491531ac62c3c00391571c6225844cc8a67132e45444bb88c51322140c23383c90aea1d646ca880d115e151c3ce8f7d058904163c187251f8a3b84009807306621cb43bc803f063a0b741ec8de5020a2b3c29f815c833b004c039803f033a3e6c012419d802601cc39882dd07b23794567831d0cb614fc197800d02bb004c56f8072820b13e427a8f790cb503863bc8b570eee1b14625842d0ed2327415b82b10c0215b433e409199ba41f2037c5e104ca3c440be91b6809b3e3c070401382ba01340098e2b033a01bc048812903f90246488806300ca179c21784350832105c72091390a0e140c7de80d3203e351c07484db0b4d01be0ce8e2b02ba013404880691afe041403781fda1b219fc873406f9c56067404880691afe04140ae86b900262fc42f38433090e0bac27a87dd1682293489c8fa7171a14fc531843f088e114c0078007001a03a439585050aea39cc01f8755201a22a45b58bd505de2c9c037410581622fc42f38487116d02460ce8e2b009a097c04884f509f2087c05ac71721b2106487c4091809a067404883af04be019c00980b51d0e1c5c86c90f9144a363c20e85730a0e140c5de81050b6a1c9205ac04d033a02441d783a904be019c715801306ea2fc45a281fd0169024612f8381070a1c5c86c90f9144a1074048419d82ba013433b87d7070a33cc0318f2917cd057602680131a86057412f82650456001c150871705d64364176868f033a01a4488842f086a105c28385031a8e39040c5803f01a613e429f8a6300621094006872b201a08bc2dd806f11360bbc5b585cd21510bb63428a07090e244403442e789ea245425a82e6854301346a1815d04be004c5f887190bc20a847c8805b0cb5))) (q (ReplayFast.packedGroup 6 0x3c450482c101162db44f489ef130e18ec644899b01960c640ab80ba80bb003404181410d1e01ec450879d1136201c44a85e70bd21c5c2e5813f002201744f089e9137a21446a489ad021e2be466380cb022e33ec4b8407b9f2632fc4db405d801e179c2f485cb0d1e004402e807b0ec614142818cdd1f5e3e1449084f909f614fc21284650e72219c44d824d102a42ba02ec6790bce17a4041876f058247a402e814982b213e202ec5e9044219e42f387170d1e004448a91e90c0202ec27c8cdd0a0214fc02e892108ee1ce43c4823d114218dc707879d211d045667984cf0d8a020c5288a5b0dde01bc0a48f37001e04546a182650e2e179c0948388829300342d18e770a0614145b9892d08a229f466e41158d8a294406284cf01063cdc007876f04ca071c346841905cd01be2f0806e822318dc38e888510aa3f742e685f7111e1e744418a1b103a0b545da81cb03a620ac2e98a4909de1b7c32687cf0ff211c416485410a2212645c98577023e1492037c06f0945043e00689ad09da13bc38988e5224a266c610809d0f1e072c0e981990dbe2f3a086cc9d0ec6332a062c69b14ca1dcc1428b46816f04147b440b5899e176c36286990d0a020c0bc8773016e02d40448f2505cd02d63628699016a176c34280c5010632743b7810d1e4a1cda086c6c50ede1a6405a85db0d0a03142688a0507e10316528836704ca003c64e80c4816f1b142ed80b5021a1dbc52a86c5021a1dbc80386990bb602d40d9860b1b8a198405b410d8d321b142ed86850106168c7928485021700345b941078a2232ba062c48d09a2337428540b58d3228da040c00d010231bc075850711ae327437085a30ec60ddc4f78f85125a2f444c3913913361a3c34c8f0113d1020600682610d8a020c63780eb15d21dcc283898713ea112c2238d4912163bf43b78bd1067e32744cd82b5038e2a242ed8db8806b00344cd82d70ee6004436289f5224a020c1308d490e7a2254400889b100e01b4425882313c223940a08971006a02d40cc8e5f08b615d41e28b2d0f26102c5cb8497017a14845b984ed1c1227a447181cb059218cc3fc406d801a020c0088acf1b6e02bc5858d490e7900d6006808302821dbc80c8767078226f43bd80b4803318dc3db401180223e9436280111f4a01b404080350032179c0a9868680330064040801100da3e9486c8ed1193900660408011006a00640368fa500d6179c05885a3193a09940b6868880d71a1c03586848103003400880070e563e940369019135e03143b783c113ea1c3404089eb0bc227c431b8c6d0e3903160088fa50ede004401a868500da1a1c1328fa507d6003c2688502810300d4008806d1f4a176c343868504ca294400784d123a900de06280ba806b1a6434e8011000e1cac347806d1f4a1c2c01a831d05e20f9c80c8037021230ca01bc00d13ea471c7ad8170806b003400880070e5627d40368fa5006a2c2c2f0875f0a1a043a01ac011000e1cac4d789eb13e200d40068011000e1cac4fa8f9d07960f3401b8c1307ae1314360859510e900de008806d1f4a0f040fb8036806b003400880070e5627d44f88637135e33cc00c806d1f4a1c3401a871d1106286c19180db01020fa41f5901b21b204a407dd1e901750206008806d1f4a00de52d876f0dea333c64e4035801a0044003872b135e27d438681f7143d006600880070e5601b47d28a0b135e350c53e801704ce17a414883670d320034008806d000e1cac4fa83c10d1e1c3438589eb00321bbc0be89f10c6e1c74442888310aa286c2fb8321038a07dc10340198022312c7d240118106094c00881330032436466082670bd200d43468ca306ce28fc247916f07f100d604182530216004200cc08304a6004409980190d8e3f9a00cc4910bce020c1298011026604b403480190a661b1c3b240198106094c008812d0a5a01a4621885280230044041825321b200640408383070e28bc12f8a5915b606340c4853d006e02ea00cc00d0222020c129801907523d6c1d58489009e213c02e90e3095a1d943c285e1227900660418253022203ec394809b0716267c00c804f06ce05240b28699006a04344f681c516fa3c7a00cc08304a6044407d8d0921b204548668e97003234b4007818d031612ba00cc00d1d2e43340418729133e026c1c590d90a2e1c3401a801900d2058405d80db0316003c132838907822e544078c87100a223c18090bd038a2df466c82708033003401a8e9701061ca44cf809b21b2145c386825f1d0e0a2c14782930d0e0f04852807b0bc2176c00c89f313da384c5be8a4f11fa092c12680bd06b2041c05d4115810603ec394899f04a6044404d838b21b21c34168805d0956045412f8e8713da02f434483c116fa02ec247871d01b64204441800f143634b45ca803481f7020c088825301f60ea47ad83ab0912013c7ec884e81f70444041825321b203ec6968149036e02ec0b08c5b21a60dbc1f287d4836f020c129811101e2052653e8c2d091e45ba07dc00d133a27d41c581110106094c86c90a3135e052407d85e9009e0d9c0b2869913d604340e28f1f0c6e190c4f8810f9bde2732086c08304a630b42f4909f15e614da07dc0fb0106094c86c80bb01b62e545ec8825080e03fc66e897281f700344fa808304a6436438687f10606200c4028a1b1046) (q (ReplayFast.packedGroup 6 0x1fe407080cb20b209fc88c4107899e02d4062805d00de00d400c8083028201b40408885159e150c56f80e1020e2592070c06f004e133c05a8f6901a227f42588412812f277c4f8854319f9020678289df0a2214344b780d1139101b600889eb137227744f389a9123a0e3c8168ad312da03448e4401981c2089c00880830282006447489bf13c627ac4f8899d05ae0e3431b85cd0fe21c74442888f10aa201440c882b0ba61e747f08b8b09de072c36f862b0fde1fe43dc82a3183e06647214019810605048a88099110a00642a1891d1e0a277a00cc06d00322772036c5110032279c4b68ae923922b4a00cc01915a500d6006806f044e017406284cf016a0044041814113c227d44f48d49012e44944cd806d1046043c63780d3137a020401a410f801a449439e889b100e266c4f785cd11ca26b416a8c030f6a072c0e9810f0dbe065c5e740d380de1b1480c81091939025e0068083099e03144fa8d49016a278403780110d8a025c4de8adf071e225445088170f3a034c070824f135a0f0c663836312e2095430089fc81c33444041834105d22fc40788e3f01760ce418a818520c1034e00689f51a9227844de8adf11421e740688d1112e20c34663892b1f7e26b41a082e92292095c18a4097801a1b1404b85750ede3cdc098800d018a27d40418011099e01bc4f08d490d8a025c2ba876f0782034c1c582eb089a1b9204bc00d0d8a031400884cf004e27d40418d4914b60bac04b876f1e6e0f04037800d05d6020c6a489e101a60e2c07041319cee272a070c00d23ae11345b940d3801a0bac7bd819912e20d340dd81050b5e3d2a04bc0830282327408682651da20e2c34481170e7a11ec62f852480df009c362808300de0224042910b012e099434386890e2e179c76880b102d9025e006805d018a004426780b501c2025c4f089e3027226da04bc00d012e020c0a086c5016a133c062805d00de1dbc2ba80d301c204c45e887690112009c042910b02a627d44de897115be0e3c44f88a1109a1e745b981491a562e6418685e709ba0b0c5dd892b0e06118c239415380223f8c288897310e22592098c00d002204c44cd899d131e04e67f188708263003408a8a451136201c57f8b6d13d204c44de4115801a27d44df89eb128a2622070c00d0106050436280b5099e031402e806f012e1dbc2ba80d301c204542a189f5137e27ac4c489451339045600689e113c626dc4ca8fe31909038629f806f0112009c362808522160ba45f88b2a81a7003414b801121aa034c6a4854316da26dc11a89a681a7034c00689bd130e27fc2b040d39fc621c45b68867220e23344db89b9137625ec4d08ad3111a1a4c348845904020e8c426845f18260f5c2628780812f01bc044802701060fa475a90c10bce3c9424984a709e901be3628c9d0ede01bc04b883d001d025e006805d004e02d4362844b09a2132c33986890e060a04368406f993a140a02ec0270d8a020c02e83671e22294464e902f00de4064797893c80bb009c09c86c50bc21a1c041805d126a0ad40dc80671eda2d9c32b80970439026656780830282454455189b71b6e265204bcc9d1de21dba02ec00d004e04e42f080c5099e02d404187e7127a3b6454c841d0c6a01744fa89e9137a35244c38adf1136201c45c8fc313350176041814111ce1c744428acf100a3f0c8a88a45154624744db898111c62652013c0830d3e045401380970dde05f454c893514f5009e006811519e604fc34f869d0d1e031426780b500221b14041814100ba054c01389e113ea27a44de89ef1a9201ec1c785cd11362254450880717b2205c3ce8099049e26b42b088510786261c087836313fa034412a86008133003408a80811379009e041802701d6141c7b6868d126a026446b80d30b463f94275815f09fd02662258447121624da013c13f0022020c0a080d3004e01ec44d889515fe02644dc8f051375026640b8aff100e20541c780e102ca31dc3cb87b30e3a026453389e70bde39ea0b2cf6913fa1c6429f82d30066349c300825506c63b3c2e6835681c30e3c38980e113fa1c6421280330c0209541b18ecf1fba0d5a070c083028213b42778713071e03dc54a871d16da02644f389ab0f1e266204cc6350106472431b80e123ae396c767809904aa0a42013c00d01ee004447489bf13c627ac4f889af21aa143431b85cd05ba273438e80d1110a267440285d310560e340134153801a03142678153001a020c0a080b5099e0314347811502ca032c637805d0022150c0b88149137905c6288896f12da18dc3c44165801a27844f189dd13be01ec31b8ad082a744bc4fa4149990200d2065c00d010605040658de70b3e34cc8118511104626f466389ac8197032c490912f00f6226c57f808b8e3a18dc375405d99e617a42f391e90d8a01743b483c1099e031408a85e90bce1a7434780b5010605040458cdd0196245421286eb124218dc4788fdc819700344f089f5137a3ccc4b8408b8bce17a438b8cf3029202ea02ec6c5022a17a42f3808b00ba168c3b783f101e21412045ce670b4a141202ec00d0bce17a4679868f018a02d402e89f513d627c431b871d110a21547ee842523d213ea02ec00d001e1bcc37a86ef0cf2179c2f48717022a1a7c34e8cf30d1e031426780b500221b14041814100f6226c57f805d07da) (ReplayFast.packedGroup 6 0x1a121efc3df0d7a081450044438bca303a219cdb71ca910a6185854d0f5d106e2f086d70835109e69b84230bce2ff2211c68523420c7c034441f806220fa072c0e50072141220ec12706a9106e1978684883317645b0441780d204b41aa4413865e0d141ab4411863e0d5a1fec3311be90fce0858df307990fc68b6911b06710fb646b837709f230dc6f985031d7e3ffc02443eb86a60d521f4c00f0d9a389a1f3c64b1d7a371a1f0c5d90c96240219ec333067a01a21ebc133068e0d52165c6630595003677e800d22d10ede50284471231078e3a683b709f900de4fe84351e6a27f47b484b106ba43840ac81e3006d0c5618a831903d204c21e6ca051bc2235a1e5c10f0e9e034c0b2820117ba034a1e2c5df16dd0f0e2ee8a0e877f17643288cf8859707a45a482cb0c210eb61a980ba874310ec862860703d603ba14ec29d019d0e166718af10c410dfe32a810086530d24194800e818f0ba41a18bd105762fdc0758c75018d061e0c3813a86fb0d5c884800686f7025c44980d286f31794873400181a615e408380971aa600043f286df08e1064e0cb8193055d046640e881916d204648e9437786ee2d7c510437791762a7c35788fe86eb04944cc41f3932a025c11e850d03e5084e1098ca685772fdc15d8bd08343068419e85c086e300c446b436f865e0d5a176c5e705d90dae1a0856280531cac014400185b20002035c36700d50d7628b857286b7145c2d340158a2e00521acc517092504ee28b813a800f14ec00343578a66001a1aac537000d0d4e6608006825704ac00343518ab6001a1a7c55f000d049e0938006825b04b400341338266001a1a5c55d000d0d262ce8006868f163400343458b12001a19fc587000d0cf62ac80068667155400343318aa6001a197c48f000d0ca62cc800686431244003431f8912001a185c735002233aa17dc73500222e1a17bc3cf0d6d000600087a285eb217418f422f8e5608ba177c72f05e90ace79682fa8113022415942e78a86415a0c8c03303210b4e397885a85a3108c6c642c18022470a15fc01123950ade8e380b4856b175c48942a1845a2e7a149c6631ba10a461a18a4285171cbc4694283804610a20eac02103a9019e0338282850b00c485941c385ee070a140c5e3208509ce1788e0c84d318d48e742618bc21b6212bca0319ed08761a3821c84a744bc05a424f8ade2c0a09ec2f70279093622c8530841f1794107403b800600ea123c5d91085091650c810c847b31f404b4235a20e02ba119cf4d016908b669e809a8457248403642219a82043a10ec0eb0439087e52e8754843b0854771833d0e2e3bf422990430d9e142a10bc53d000d07ce2368990838f1c5c2f2821b0bc606e20dec5dd0bbe03c20ddc7310eb106e6078833e806f337401b400d801a0fca0dbc00d10c906ce006913a831f0034127418d801a085a0c5c00d15f500ee006803a830b0034254417d801a0f820bcc00d174105c6006856082db00342ff4165801a36fa0afc00d2249054e00690d4829300345fa40e3801a038a03ec00d00f905060068dfc827300345c14131801a0d6a088c00d06b9043e0068986821b00344f04107801a2392070c00d06b1034e00689ac819700343c240b5801a27d204cc00d1395025e006899a810700344b8406f801a27ba036c00d13d101760068672806b338c15585be804f26742a189948033033c02e4003801a009c06284cf0d8a006400180e1006a2dca02ecb2b1aba13ea01aca5106ce475c1868943001d000e362802700320d9c0698a5b06be00d4037822700ba031426780b50022020c0a0806d0006221438e8635012e18dc8e481bf1241025e05a84cf018a0174362801100de089c01a801914b6034c041814106be01b400188850e3a18d4013836713be1bac28681bf1391000e0418141159e025c00189df16a6266204bc98d16a6269a001c08302822b3c11788050e9e000c39e85430a92151c48e88d9132a1a4c2f882d5005211c4439809680072b3c42a808302821d3c1c5839f214e0e8c1d088c514ce1a4431b802908e221cc04b82d305be000c08681d50ede109c79b91d71321025e31b871d1106286c44588631056292436f8081840632dc60984c50d8101b600888e913c627ac4f889af133a18dc2e682d50e3a2214441888f10aa201440e882b0ba6286c3ce8fe109de2924036839d02221e2c288849b093e17e40e586df0c9a1f3c3fc85770592087c5c9811e80db13bc16a8f1f03961b7c3fc8c1f032e06643c74019806a01bc02e80c5099e02d40088083028200640368c77010223a44df89eb13e226bc699899d071a18dc2e6871d1e3e221444181cb103220ac50d86df06c62924572408181020044041814122a202642a18aa3101e208c44d88070a1a032c4dd89ab13321bac4e48723167a025c5c740cb802245445698c770c6e47244dc8ecf1352248489887231ef6025e05e80db031e2aea040c9e313ba277c04c86371c9101b605a84cf018a017403780350032089c0088083028201b404088851106223c42a8acf14361e7404b86371696032c03d81070d2626dc6f389a700520e3c16e87fd080a292416440cb899e02d4062805d00de00d400c8083028201b4040888510aa2b3c04b863716961734447879d1106286c1138011137e26bc69982dd064220ac52482030dbe))))) (q (q (q (ReplayFast.packedGroup 6 0x30ea030c34b09ea10bc27c824f06aa045c85680b1185e049c3b085e904ba3dca022c03317960004021806100e603a4397809f008a22a445388af100e2bfc40c879d0e3a144407982d707920e345c58e250dc60c0c1b182991c862e8c3dc40f39372259472c863712f604944dd404580662f2c000804300c201cc04f872f0eb21d546948e3d22061ae402289bb0c6e38b438e888510aa14444b28ae9076e240c6928e62808b2a2c509844f1b3a41040798bb317120d6c0788045156d03a64cb898f11f600944548aff0e3a08f431b8374813f13c44ee89b7132a04ec1c68e3d115222bc4038aff0f3a0c0c38e84070c6e03fc4ef837f12d501ce39785750af2284c27889dd136e265409d89df0c6e173438e8885103220ac28f8e2480c300040198043069613e405e80610e1a1cc434d8b0d131e26e43a689bb07160a32030c0730aea00041a584f900860184454880715fe00cc5e5871d017a00041a584f5085e010c04f851101d230ec4dc89651cb218dc064897b041e26ea074c9970c6e2c344cc4061865215d41a584f5085e13e43ac8d2907822eec11880611c5a140482a800c813f26dc4ca813b01f238f2039c34b09f2010c0198355215a320c711406194ae3bf419081368087010c04d8bcb13ca1cd42888072808700040198bcb008601b4086824f1ff6006c3978579161a1a6c037845b0e9a097c09e80a11152229c4578bd90f3a018413982a51639018613585cd021a15e43978097020e059406982d500c2354c5248d79013e080c08786350dbe06fc3fc8dbb010502863ac875507821ae4559404380022f2c02180e911522bfc38e85110c6a02842f082d081432f2c38e863500022db4050808b12d90286050813d037d03a600d80430af200041278ffb0e5e00cc562875507821ae409a80a102c1010e00d8033179600044ee80e9008622a45ec8aff0e3a396431b898113be083c6358a8b0bc6036c0788c5c808715d41278ffb0e5e2f2c3ac833707820bc463f83810382097c02140e98002093c7fd801b034a1a6c22d825f01d21b1c37386ed00be311c86c40e984be093c23e8fdb0bce39dc1ac40a1960613e47fd8f0680370d2c34d874d06323fea000cbcb0002059c04d4001800203a400d8033012e02bc16b838d17960434026810b140a03ac46b84d706b606047f280bd06061ba4401404d8af202bc1e48097071a1cbc69480d3065a32ec45488a7115e2b1c5ec81190f3a02842318dc30099006e0198bcb000203a409c8123003605fc4c889b31baa32ec30e89671152087457f87b723921c720bfc0331796000407481230a1a006a09cc12300361cbc63b8aab1a5222a445388af100e2f6457f88190f3a144438e82350a1a0a244c889c71346089c759838d1c4a1b8c1818e43199a1f0416441238e5e15e446c84f113ba26dc4ca813b075e0e3438e88851106223c40c8aa90f3a0d943718407023a147c36a866712a103a6000834b09f213d46c2837c803726dc1d7872080032f2c39a8001013606b4039400181d2000463f91a70bce0f32000c0330562006c03680e901ee2f2c086809701321a6c069816516ca0b5448b88a703ee000424a8ffb08b61d3412f8457033a048c776809f0c7201ba04fcd8717fe043c0e2817e8003025c0698b65115e1e743f282d51152201c76e81070e5e000420185cb02721c7c8d0836705da027a00dcbcb0d360ac4397803301d20de400d8635239212cc2cd43af93ba190c4e2401b834a1c7454988830d722aa41b3875900360f043a2813486f31cbc2ba85790a7216042c188d706f223644ee8995049a269c4ef871d05aa17341ef888511062ffc3d985f503961b7a074cbcb021503764ca872f18ba269c06e82d5079e136403080e907750de6281850508a60de466e42b18696061c1a4832906960994158869b063e3ff219bcb51134d0cb61bd80d316f2200a18cc31f000e098e22681330d8d06766c28f710d15064619f81879b4a0d5a0bdc4f508c210ec3028ffc82c313e4711817b02c20ebc5f2804282f73fa45178063008504ee4f283c9136d03a62e98334806700cc746856f07ed00ce0748cf103220354019819d0896298c2b7874109f610bc8eb918f06b244ca019c19101d200cc06a8319124e112c1a58a630ae215bc0ef84fb08f610bc66e80bb030e04ec284817b06590646225819119e21d0419b85710696023407441918896098c53180e9090e064423a4487889633c43a0833701d2033c2f381910e31121647885fc88f318dc4f64477993e31aa1d9c70d0e26149a074c44b14c6098c2b785710ace11e406a83b3124a27f4015847701d23b6a23dc2eb2022097c033805f186200541ac82b088f3112c2b3810a88ef179c3638d351f6e123412c800e88eb0c640ef831903ca06ca239c0d5210d112e5ba8fe8811b0ba45f88e3f177603c4225808d0176061c282446f8c1e13f2235c5d500d10fde68885d486772fc471f831884930ba40ed824885631b1c7ed4249841a227419d824903120ac41fb43b38766248a234c2fd01361fc41838bc5204e0b540e2898b038626c2232c72f0af22a4a231c4010185021e043894e88b701a453184f902c21d3209bc42f026d005e00b8d3714fa01941ac44578b9604e4343424b8492092c337804688a31c5c2f485e71a45113609684471a6e0d4a223c3210bce) (q (ReplayFast.packedGroup 6 0x273200fc0170146031400886910d261c744428883111e2bfc42a8acf100a20746db8aa90f3a33a400f84bf08be100c3fe87d30f960e7c13c82fb05161f6c1e083d10a86188425c858115261304052897912f6307c178819b01ee0112052c01103a22f1418088130e2614a2051c0010022005c4748233131233bc38e8115110a222c441888d111e0d7c42a8805103a2b74554884d0f3a0a2c05180e3025a02940cb80270af20582071c00104fe038c85140a38022015c24f84a1093617e47b3870f0ba2173c73685270f9e028c31940e380022624119868f04d609fc78181f5078207dc10385e10d863c6c7b280e2814b0004008871d11062aa4145888f0f3a221440e880510aa23a4092812d073a17c45e283010bf202940a181470e260b641d984070a46103c1e885810fd104b600088e90f15049600088e9004e1542062cb0d0511009e0a78151060d005e0138227002e267c4cb818121160314321899102322654288812512c103160008011131a265c462899d0e3a22144418fa310aa2b3c5548a1b232a2d443ab8af10aea1ae4062878903523e4c29f898f06aa04b40bf8abf03aa17da0c0c027044e005c4cb81810c862c344c8418180020044845898d133e23144ce86130e3a22144418acf1552286c8ca8b510eae00a42ba87df0a0a036c1938323055206bc10441459516399c3664027800200444cb89771cb2220c5548885159e21543228017131a267c462899d004e422c8ca8b510eae2bc47d185750d7203143c4873b0a7e45441aa812d02fe2afc0a2845f070a0a5c06e417f8b9633cc03540c580221ae450d8aa90c261a3c34885e1080621bc35f82971d6231dc211834f0189009e008899712ee39644418aa90c8a005c4cf861321160554013828b005e107c14b83ba82c30aac286856a802f265c00b86451e4625da00bcf23002e469c71740278002004438e888315522654671888d109a2674013857908ca2b1456982ab059a0ffc6fb40178002004438e8885159e21544cb88c5133a16a40b087890e76454400b829b0289005e000899d22a200bc61b86cd001e086c1f18281002e038a0b0c71d11061a3c3618161088e40ca0bdc4e90caa1ad20b0c0111552267c309828b005e30dc00782971e220eec1e4898e828b05442fb8abf04f6153a09ec01122b904e600884e2826f004435e82a6819b004409f8ce9074e33cc19f8ad304c6033209ac355026704b4679826282570cfc27485c1212e0d52093c011131a13a44cf85a9067e06848458cf30eae1f2435c8177084e31da091c00101a6026c05a810702ca1d1a08dc33f0a09046619f8a128023000400841178c76191c0378c6b013104462fa86df0b0903ce15d81b117ed03a628689c681bb0ca406240cd8a7e0d52064c321042d03161b783550266003a059c35706aa24b487a40b18ba608944154023879e1cbc44288831056173404940218afa15fc03b81930ffa00fa00fc023003e00847b388c481430b5c1c68e47171502563ec89bb13320eec3ab829f0dc5024e5548a1b051601ce75883ba80c3195c089404d867e140a022c11107e100fe2048277080d00ce22781f10062284a00dc347001d0006062800100361a842ed8c44803700fc04d8bcb021a00cc04b80010d421acc2ed801b015e0b5c1c687310792011430e88a710320d8c12a868b0d0e0fd437383c30c1210ec1ac4045806600fc04b801b015e0e3416b8bcb0002176c350809b069601144148c7908de10d40269145021e01bc1e4873102e20f2c40786b910324022026c5db0d42198c1498849078a04ac70883550992405c194401b979600042ed86a1007e026c0868033012e0184037801b18fe034c16a892f021e198c424860903ce10ec5318868807f000c0008bcb00661aac01f804d087211b447f81e3012a0094896404d807e01340398bcb0126059c00086ab1796028440188830e3a08d40858635028a2e2c1e183c5038a337483e860a814300cc5e58001014215e43978aa90c3a34a42ed821f125a28147cb40a189e226dc122838d028a1c743318885100a1d741804093806601cc01f834b00021aac3a68c7901260d2419486c70bb61a1c12c845a81270d541ab81571a3900fe00086ab006600fc622846d11fe1c5c704824f126622940f6403f812629840198bcb000201cc00d8093007e220c55486ab0e5e15e43ac875507821ae42ed80a11dde1a1c8d08ffb07620dcc058403f8d561c74085863502f60f0c09e83cd019200fa058cd3b0d46198c461409f85b210c2049c01b009a01cc0198bcb000223644f28e7513be091438e88851106223c57f88051552286c3ce8959051643c403b87fd0bb631fc4d380dd05aa0f3c70980b31dba0b22039c0331796000472b85d90d562f0c32583c300c208d401283bf078a0a4c53180cc80c3000432586ab0786122a026c0010d5600cc5e581f2808b1aac6f18bc306961d34147845a80871ccc08d8fea8017111424084148003000c0008043008a27b40199027133e27041c68bcb012622144028303017a026c5c581cb1d66439411389e511da13e41a5873300160dfc8504045808600045e58033008a025c03680af021a1cc41e480610af21d6445488af100e1e7445c8d91021e020c574804c80c300040198045012e010c05783c90e620d2c27c80bd00c215d43ac88a9100e) (ReplayFast.packedGroup 6 0x1a446db89c1073e173442a80e3100a33a4238818303961b7c41582d505fe26c42348c37050a01ce363810880e3089c01fc0110c6e1c744418aa91116218c09b88852316173442a8acf01c6223c3ce80711de60f4c7d18287007d01c600886370b9a2cc409b813900ee0e8c3fe80ad15a500a60088017004627cc01488850e3a1be44118999073e229c09e880f012a02844d58cbd05aa01ca014c011002e266447085a9159e36dc7378cc31d5226ec34786910a7e00a42a783d702660c6409f814f0d8e0d5421180690f220d1438b8e871b4e26aa014c01713322b3c6db89bb1986201401486f90be6028404e89aa805300445678e6f11c2330c3488ce90a6a1f44014887308e2117c402839f0be236dc40e88550e3a060c441888f15fe072c554879d04f21b7c09e83d11056301c16d809f0b02004438e8a93110601c4554811f05de120429440e380221a4c39d827b0bed02a600886370e3a220c554888b10c62214022839918c101160088acf230e18dc2e68b3123161eb432e8efe8047000400b89f113f2007c11380010c6e1c744418aa91116218c442880510aa2674011804506620cfc09a80e2808b004400085cd0c6e2cc409b8819100a2674474828b0bea01dc36f87f31056006c16a82db135e03b422080a11399008e00085cd0c6e23a416c81cb1e2e3acc1808a870bf205340b7401f808a007c00b8fe316da221442a8acf100a008c1b0898a8047007c0228011002e2db44428acf1cde3f8c42a8b4b111e1e744418aa91116218c6db80a9004625ec066839f027a04e2054c98502423aa2022c01f002e3f8c462899f14ce26644bb871d110a222c44188552316218c5548a33173a01144c780a902060316008871d11062aa4169840307463182054c011133e1c74445886311062aa45988b9d12ee221442a8a3314362314050898d211605548b28b511f46049c2c18794814300041788c371cfa1b1c0078d2d07c609941c082a517e234240ab811b06b2459a022c011003e267c00b8a671fc6266438e888b10c6220c5548b31173a25dc44288551466223c3ce88c506be45443f083c9027a3e8c3ca401f8002005c4f885cd13f23f8c5b682b7110a222c441888f10aa201456e886315521e74008800113e226246778a97093e173459881370d1e26742d4801f137e01141458331067e098c1aa40458b2a21b434b839b058e2bac78480c501fa08e200fc00111d2007c1c8878a802f000c00b403b80220b5c560401f8726370200dc001002226fc87f80a0802f011400d89e514c2011422c803b00220004022801b13ca23b44f689f9002e262c11681d11cb2221442a8acf1cde0c2c7608471105e04545c2401b8002004402288ed13da27e400f80170b520cc405489cf0c861c744428855159e36dc73789c1003600ec347898b0e76120c3c440a9803e0462022c045003e02a2052c0a50dfd02a603f80a90cae042c0728261065103e63ed89a681c7000400888e9137e43fc16b838d01f23aac71e8af102d61b8c09e8407053e1ec43fa82c900aa016476e884104d901160008011003e005c309804511ba27ac4c180e3142a226c450880715fe1e7438e8125025a469c4d4412d879e075a092c9b9220635d2071c00101c60456065811281c700044f5868f066203a400d8289190a26e2022c001003e005c08a80cb01c60114089c68f0bc21b0c3438685055a19542648aaf0225038e000801f022a009400b8233131233bc4df871d110a2154402812d056e36f43888425060a038c092412d8002045401289bf0d1e04962f086c31e22108c1a780dc822b0464081c33f0662061a080c1030b8503a62f086c302f61a1a00dc6c30836111c788836700360faa054c65718d6284c2278a8b0152084c1944045808a1914144898106fe2a82022c0110e3a1e244428855159e3cb4737873b161a01141d382210a9e11c40e8850d105e2e12071c0bd19e60d3c27e40458022468c7608980803f007c022807f13ba2c340744045803e00ec00f8017008a038c38e864302022c3400889c50216150c10e82fb222e268a080c07f003d038e0008045003e2214567865700fe032c117868f0bc21b0c37f8b0d014b1324342407f8cae1c1c3618b6704c2110c817803100fd028e3ed89a2808b000400f8657008a1c7432189cd0066040412940458002220c55480a30c860112051c0010cae028c4f18b650c3a2b1423289af137e0f0435c82f1042a24a422181b88147000432b8033139a028c2ba80e5144d028e00880010e3a220c554865715262d443ac86b9135e0f048558f0b088630dc0e3902e8067195c2748ca9041e0514019401f8002005c00f89eb13da028c661889b15fe1c7431a8289014a040411540a5800227ac6618acf0149031602a81cd058e3604183840b05b6066c7dc80c2814b004415e82568147031400089eb0d86178434788dd0e3a32144428aff13722b3c03586870d0a0bec13c87db0a7e150c1e089a913ba0bc40bd8c5b22e1007e00b801f045a00044fc898b1cb22214011cacf10aa20141b0401f802e007c01180c5002216b2011c001003e005c4748233131233bc15b871d090a172c38787110ba2173c442842504de1b0c40280b9017a0e2c0a680a3022a008c75991a1135e100c178862b017e25cc78c88d7140a115458f835a814700042158045961a))) (q (ReplayFast.packedGroup 6 0x64c2ba857900e204cc1aa82170a7e0d3c190832f036e01a486c82d51d0e05e4069401f8196001404d810d012e007c03088a702e5018603680b51b6e01820b9c005021a032c00f809b012e01b40108061815e02d40838b0d00c21a3c0d8810f0cae3c8c54c80d303ee244a030c6c30bc23c4434280a509920182010c1bf016a041c16b8db71d560f2471e880f1046131c45184df02821004327401f800a026c036806f003e02d40af809b012e041c01088a9114e22bc4038bd9159e1e740a691a306160bec29a853f0a861efc06e81331a5a034c0b2837b1a16118a010c09b016a071c0df8021036205140b9810f113622840e98bd50f3a04dc2df87f50592307c76581990782059404182f11fa1008604d80b5020e1a4c34881930aea15e4038813306aa085c29f834f06420cbc754806921b2226c4508e8717aa1e741e08179026e048c01041938d221a4c34781bf038e3d3c08a80350326188435c8403043610a445084dd0f3a094210dc14d23460c2c22f40b19b6e203c219861700f1004600880b081270044049421380220f7a01bc011070900060008036841f0044674420980020d7201ac0110069081600082528097004402541ff802212f20fac00115c5013e000804e83e7004443341f180221bea0f6c01114d5079e008878883c7004475841d780223dea0e5c0111661071e008836c838300440ff41bf8022338a0dcc01121e106de0088b2c8363004464441af8002428a0d4c0110ba5062e000818a834b004456941a180220aaa0cdc00118b5065e0008ea0830f004417a41838022478a0c0c0110f2505fe00082c082fb000415f417b80222f720bbc0111f4505b6000816c82a700040a9416f800244120b5c0110545058600090fe82ab00446eb415180221b520a7c01102ed05360088e6e828b004450a41438022203209fc0111bc904d60088714824f00444154125802234a2090c01119c9047e0088b5082330004474411580221d52084c0110ead040e008852081ff00441b240fd80221d62065c001019503b600089ae816b000405a40e580022672066c00112e5030e00089f0818300044f140bf800227e205cc001139902ae0088368813f00441b1409d80020ee2045c001077901de00089ea80af004439d405580022622014c001137d007e00080110b9a025c05a8107015e0b5c6db839510be229c59881371d6e17d403b86210f7a1fcc00f80290e7605f40b9889b112a38043da88171f66050c358402980220e5416b8693004e0c2c2a688950f262cb440b814315f9007e0008011016a025c0578395020e007c013873b02fa05cc44d80bf03a6205415940278d2618ba00fc011072a0b5c2a680c10f2500160018004802f0cc41ab40058002004400289eb214e007c2d489ed002e279c4cb88dd004e208c44288a70e3a43c409e91c9049a00a4169883b0a2a015405089a9079e244c30b875680ab00044f588dd1372440c16b84df01fe411a014c0110b520cc419f87c906aa04cc88140278002001400f89ed002e279c4cb89eb11ba2b3c4028db705f6330c4dc84a1004e472405089a914ea02740a782f2804f000400289eb132e36dc4dc8acf05f627b466184a10a7e201400f90a711ba03343f1827d1b660c1a00fc001002200144f589ed002e279c4cb89dd214e007c2a18ea915a62b3c7f180292391007e000800513d6429c00b899713ba27b44f380271fc6472400f8029800200444ee89eb114e08ac57489a9229e340200fc001002227ac5678db705f626e429f8845003d009e000801113d627b4569853f076a21144dc801f805226a2002c0030002004400f8017000a27c44ef899913e60e7c0138fe30df2015444288a701162ba44d58cbd1bae2d4202ac001002227c41cf8acf1b6e0bec4dd853f0a86211401489aa804f000400889f1073e277c5698121108a26143db89aa800b000400f80170c6e1c744428855159e2d2c00289f9133e27946db830b012a0bec4e0853f0a8604cc0038355064243641948001110a27e46db89c1073e34b413289b107120f0442c40058002004431b871d11062aa44458863110a2b3c42a85cd000a26744ca80e319c6460c09c40058002009c4f18005002218dc38e88831552222c43181370b9a2cc467185bf0fea1884416888f0f3a221442a805500ae0e740cb8c1f0d2e2fca002c0110c6e1c744418aa91116218c09b85cd1662338c31087bb111e1e74442880510aa00141cd81d31fc23c2405c82db17be2baa002c0110c6e1c744418aa91116218c09b85cd1662338c31087bb110a2014288809f000a030c78b409f800200444b986370e3a220c554888b10c604dc2e68b310c421eec2fa8a1b111a221404f87130d6209bc07283cf0eae02ac5ca40e5800226bc71c80ec813f0044000845f10aa20ac16a82db013e26bc1598283140a126c21f8414804f039400886370e3a221440283a715a600fc0e8802681cb18dc38e8885159e173442a80e311062aa4445886315fe04e41e98278815b339c10281b6812b0044348854b0f1101c61a8869d063100a606e81331a59007e001801e8047004444b401f8022008c00f85a9002e00a431b85cd0e3a221442a8acf100a2d2c0718071133e36dc50a82fb13821a4429f80950266153c1eb835519be1b1c1a289b10212003a04ac0110c6e1c744428acf142a) (q (ReplayFast.packedGroup 6 0x20640d48aa9171600ec0bf83db12b206ac08e87e88073006c00f8009000a17ac02b88c513320f2401c89910c7a010a02bc01b0022002400285eb007230dc6db88231556015c47089ab04f2201c09640579b6e221402b871c803700440048029131e233401c80a70e3a2bfc61b8aab04f1004600f8009000a004405a8107012e026c05782d71b6e0e5441188a7013a0f2471e828b1d56137c3d39047080a09d405e81c5028e0b0c3d884030d32407c14a854704aa1ffa008c01f0122004405f80e5018602e431e80290e3a2214441880510322aa41ed895900360a2c3f640118122004429f80b31332263c4c8863d18ad02ce04880110a7e00240029151034a18d40538a89038a3a7a058c56914fd029e4dd863d1365015e31e80568023024400f80050bd60044462899f01ca26644c789910c7a0f24021c71d18ae221444781770a8e2b3c3ce86ad1f250046048801113e602fc4e089cf1b6e18f472440118122007c0538119018600a40b080b905ae18f438e888511062064554817d008625641ed8e3d0a3e047400885f4814f02448a8801f0012001427c80bd014231dc55583030302200c55c8aa9102e049428d85191eee04d44dd88cd056a2682050c4f5087637cc27c83ed0b1e13ac1ac86990d8e1a2480091128123002401cc3770009007e004801f000a17643258039067e024408d833110220d52048cc3707c100e637e8039023501364dd8d9712f5007e004801f0009008631f863d12f9007e1988377009a13e419f8091003e0d5c0108211125a0784080850881230cc4026833f0165022676190dd0cc60f12010cb3502b63c8200fc331067e437405940098042043404d8097020e02d40028009003e02bc3d080d302ca0b543d381c51b8900860048005004a00140048e570196008404489e511b203044ca80090c2600142f589b7027636dc13c8823114e201c07e812d021615d447540898012001472b8a61000a002472b8091000a002472b8bc30142032c32585d916c2022406c80a7036a1ae460c868f07ce1c22053c5430af2032c32585d9014e008672b8020814f454485c8c150d722c8a052c6c3055902860508009000a2f0c2ec8293069e192c5b0895d0652107400740a1800a0024012cb7b114a3712011c1af02d900260028009016a041c04b809b00de008c0878025015e023c62a80d2811f08044894023821a026c00f80af0196023a010c6630d3241441e1843b0141007e05a8db7114e0082004c0050012007c4f980bf13ca267c4c590e5073e365c31f81a50a9a150c2a580bf110a2b3c0a289f3131618fc47685eb014e26c41d287e2803f00240128023000a007c4ef8995018223644c08d9715fe315407c401f801200940118005014a1c7400f86350a2210e4035895f1b2e25ba052c0cb11062aa405240a785e231fc88f85dd037a00341d640a5885a1ae408a81090aea15e41e08133019207f2011c0050bd6263c0149151119a26ec4db897b0c7e365c0d288850a9a152c40280230fc6176c5df8d8080b30d3c034401f8e3a1434110863f1391002606580050012058c00280cb0012007c04880c0803f00140658009003e016411a808f811e002421d84350143436433185db0d32029414983c50d8e04a48f48832803f00140658009003e315411a40098cc610e46fa820b166a00246fc80690612090c70340918a1a02e2047c66320a101f63318b3505260f14048406b811e364a02ccdb7110a1c74122850d139e272402bc0b11345007e16b8395003e042c1f980eb079a14fc6a580bd0301007e7048df5017a14fc0c04005800601ac02b8635000a026c00f809700da02d4083815f00b202bc03e8f23021e191c04c85e10d862a648d08219029501f604d807d01a501ae002806f00ae026c04b806d016a041c03580d305aa059448987a70c2e17cc0848b59028901ae00f800500ae01b4037863b012e026c087806b00c202ba035c0b5020e0e5402c4057800a026c04b806d00ae01ac0698123021e195c03ec107016a2414489406b80ae001408380b500da025c04d815f00b202bc00f82f100fa043c0d8868f0bc21b0c34291a100d603a46c28fab09fe02f40cd8bc507820c9203ecf2300ad01ce2f3835880af00140378107016a01b404b809b02be0164057801f00ae028463f82a5033d018661b86c700e600c4859800f0a06134453e404d86620cfc02688d706ae04ac4964057813602d408380d302ca048c16a821312261e4417b87a70406029c0e9806109da1b7c31587f905923b2c4118acf00ae083c348840280c30cc44fd405985ae36dc1e48823114e06ec76581090f4e04f43d8829f03a2074c22e40358b0606ea00fc003000a01b404d80cb003e00d404d80970c2618d405a81070bc22a6408b81f700fa244c0694035816a057c0868097020e01bc31d80351152229c4578807159e1e740a691a30616015c10d85350be61fdc3df8301060e307c16d8bde806b043403781c70c7618e42e68635016a057c04b8061012e043401080af021e00d42ba857900e204cc1aa8217069e0c84679806921b23a1c16783c10e021ae40844035812e02d40a288a10f3a227c426889b102a043401080af013206fc087815f023e03f40d0803501a60f043fa82f115d2020c0fa8199183e01640e981ff0bf605d42d94061804202bc05a81070be6) (ReplayFast.packedGroup 6 0x240078fe3002e030c01480bf00ee015400d80ed02de35da00dc055005201ac01e8005019a030c2e680bf023218b438e88851116220c4318aa9026e072c00d85f51c7a3aac2ba86b90a061414679843f0c3e07ec36f812705ca0fbc20680f1007217a46e782f8802f003c7f1871d1106286c0228d55008a003c7f1871d110a21545a5888314362aa440c8acf0012049400b8043009626ac67e838f0a36252200bc00503061ae409285750c5a0cc427a8017082236148a3830d07f6013c0ef8148808b00140078fe30e3a221442a8b4b159e00243168c3700d600f402289f3138227b44c589750b9a28cc62b8f930a7e15242a3868f0d8e13e427a8471084a2a5c0e486df024e0b940e7840d019e144c4e782f9086e39f412e83590d110116004803d001e3f8c38e888510aa2d2c447879d11062aa45678043071e01f462b40439fc6221442a8b4b11062aa44458863137625ec4dc918b173a28cc062403d8662010c27c400f8012003c06180bf00ee173431b8029023216a438e88851116220c4318aa914360f6c0e5803d01da0b744a68079029e049c1018110807b001403b86370e3a222c43185cd11062aa40e5802907b6223c3ce862d0076089c8a4838b02c2022c09e840504d6246a01dc00503ca076c7d5846a801f00140078009007a0114316803b0c6a1be417c84e904d6311c79a82b91556020423c89f2810302044f389a9010a226c44a8bd9155201e430b8182810b237456f8f930a92151c3f14081871e18dc4d5896f05ba020440788231f4235c2040c38f159e206456f8f9301fe17b428e81268077003c01e80450e3a22144418855159e206450d8b4b007627cc4d889ed05ba17340d480e314f2080c1c7802515bd00ee38e888510aa2d2c4418a1b1552003c01e80450076012e00d80a912b226a469c82dd07b201e402581a90d9500ee75c89aa801f0014004803d008a18b461b8341007618d437c82f909d239f40f28c47001e437c0ec80ce807700ec113871d110a220c42a8acf10322d2c04089f313da1734071838f15be14fc2a4854709ea10942fc81d505c607b40d5851d01550206447879d11062aa44428acf071e2b7c03ecf930792101420385490a8e09fc22f8150807b089c01e40458012001419884f51ed20cfc00b812b1b09010e19f8c37215a0d52004c043010201f45b68fe311062aa40048045134227045b289b680133f8c5b6888510aa2d2c4418a1b1116218c5678085001227cc4d889e504e2262c15085cd05ba02545f68a3317c228b422f84c507a900267f18b6d110a21545a5888314362aa444588630012279c4c184c31351002656791870012277c4d58241012a2fb475b82dd03c615f41574009959e461c00489810986269a042cfe316da221442a8b4b11062aa44458863137626844e0897b136e26e45198121038e1eb42a683a3034902060618029017e01dc06080ed02de18dc38e888511062aa450d81091d6e1444025407d844e00f403e80050df20344490863713e60e3c4ef896f076a388203ec005071e010c555871d18ae2214441888f02ee14fc42a8acf15521e745a58f93080a101c13f84a108be05440c240458e3a220c554804513da27742dc89a8808b1c7444288551696220c50d8aa91116218c0228397073201f44f989b113ca173416e8095015a049c23884bf0dbe21cc040407d8152277c2bc82408087010c060805700d61444066404380ae3f8c035912d0086042a035c00501e63d42022c71d034a221444588830a8615244318aa913be23644f2804513b9015e002834105d22fc438c8e2d1c7e1144078836b0176055c0454043800a0e3c0d2853f09f213d42178e3e807b26ec46689c1007e26e201dc2fd000900d6734803d0656295a012c5470a92100c3a587eb02d5008e19f833d0822105a00dc3dd006900461eb8413001d00265678bed1d6e04e2002c003000a004400d8008803f0f94789401b8c96106472b8707003602142c98c37083e141402380e11cce0774012401b8c9610642ec800f12ba0092008c009000a004400d80970136176c0378107016a31fc069808f13f6043c2b285690525006e004800500ae164c00d89f3017e267c1cf8377139e18f438e81a5110a14fc40283ed00f9006e0488057002200240028c37003603944cc8991211618f438e888315522dfc35c85db0d320d9c8d0806a8037002402b8c37000a024400d88e1018632f44d5827905aa1e445ec8aff0f4e0c8c05e871d038a036c27c863520fa02c200dc00900ae30dc0028091003e17ac00d802100461c744428aff159e2014107839f05f605140fc853f0a8e1f6c27c87e312f202f40e683068037002402b8c3701220014021801b007501f627c80bd032d015e0088009000a1a64363805706ce01ae80f867b05da47a202bc5db0d8e468200dc01b0a2623444d183cf073e028c57f89fb12261c7429f861714bd006e1cf8967117a258c31e801b13f5010e331808900d615942b4843500f900ee06680398a2602e200dc53f0349004600f80090022006c05a8107012e026c03780af05ae36dc1ca880f1046229c75583c90f4e1af4202827505a61fd41648c3702e1006e0048005003627cc05f899f138236dc442871d0c7a0ddc4e7401b802205a400f801b0072046407280c302c20b5c04880b90c7a1c744428883100a)))) (q (q (ReplayFast.packedGroup 6 0x19404381a50716144401d89e4810f0194347853f0a86279417c80db22f213d2020c00712ea01a4047901f035900fe447879d11062aa401f89a9079e2d940bb827f13ba1f8c0598f388077407c01d80890012019c02080e4810b019c008808518fe0a942f380e30672036412d402b8012001c0338087014e01c4099809500d20e0c047834f034d0006015800081d3019c02440e781aa0022003c003000d00161658004811b023400240e586760012071c4510009038618a8004818f031c00240198032001206fc1050009036e2ea800481b338fc00240d79656001206acc99000903464918004819f06cc00240cd85720012064c9270009031623f80048183189c00240bd8cea001205cc0cf000902de79a8004816718b400240b18a5e0012056c247000902ae35280048153424c00240a7906a0012051ce33000902868628004813b0524002409793fa001204acf5b0009024e688800481232bbc002408f81ae0012045c0d500090226189800480cf0bac00240638752001202fc3ab00090146188800480830c3c002403183d6001200ac1e9000900461a08004800f0024003802b002200540b34017800a032c17585db02663abc02881a306521a0410b4015800a004400482eb000e005400b802100620014003800905d6005400880170042176431a804f0d3201ea018c0050bb2192c84880d5203d005e0048007002e00ae00280d513fa084421d915a802f005c00380018002001200bc009000e1c744418aa9002e00ac08486b90bb64684011402b80120f0400282eb02663a1c0114017800e0044065800500120bac00a80d513fa3da41d0834f16690056002834d03d2222400b40118082001e0028011002a001c00480d51ed200141758fab07521a9466a825f11223cfc0d18019084221e200fc00506623da200ac011000e0224492801f000a0d0c0738bf701d60aec00a401f800a0d0c00482eb0522360c07582bb003e00c4284892d087a29f200ac2191bba34ba008c0050056004400380d5000a002417584f91f5615a42b283a904be0e0479f805f070e30c443c801506b100ae003802b0011013623381c1018900ae0028f51124e0a3c1d5804c80230014003800902660044199833d1eb6097c2974011800a0bac0998010800f001c044808b000a035400484f913fa12c410490c50056018c47a4007800a002404580d500ce13d46c28133000d019e002834f06a201a40998066811702240458009000a035427c89fd086e3d6c10490c500c6056451781ee8117002400280d51ed213ec1a78351085e01a486281df06a6019a044c00500120bac0244087800a0bac41a8133067a00460038011063e22aa042c00503b6070a040c29d000900a6002823720623f7c0148f571a0901fe00282bb06e101f600282e9057230dc316803b0626022c167824b041a1e6a028c6850d0e0ab418f832f218641e2024c0b70009011e10b835702b234d2004c003001100a60028341042a3f7c10e8281008e09240784009801200940288029017e01dc02480b90c861c744418aa9001201f475c802f01d901f605f8e3d018215e40094033800a19542748ca91e6a11dc019837f01ea06ca03dc0cb0b2e03ba03cc0cb01dd014e6ec809e80a3014400480258c96013c5bd89351071006e2a485470806006c0124051800a00243618051009201e4144807b0c5a33cc029407b8e3a22145678009009201e4361807b0d1e014a03cc00500061b0c2f0865700fe2d8454c84431252032c80a8f35019e08fc11d8316805f001436185e1005e18b461b8cf307d2114c874801880a700142f08be90d0e3f0c508828080a30024009c0050d8617840098fc3050224a41908657142229ea027c0050bb24242026c0051f5611cc0344049961a0022022cf690009010600280d51c1100f606880048013000c004401d85ba353c19180df0669005e83a80048013001400b800900722d0c0a94017800a00f4004801713e62704027800511da17ac486898b0c7e365c62b88851116150c2a38549159e2b744f28f93121e0ddc4ba89cf00821f8c163827d0471005e01e800900922aac00b89bb1356011416e8377139200145a18093130a220c728401780922aac004804d000a17ac2ed869916863114010871d002e222c46488d111822b7400e404d800a01244d088cd155600f400485db0d322d0c622804d12f600844d988831c2628743c38aa90e221c4c16f82e1030e1af41458440809300f4004804913760114002890d06ee008462b853f186e0282024c00500121a642ed803d0bd63114134871d110a220c5678aa912b20a2c0dc859510da01e40248f9300a2014c34a4079800a1a642ed8c451366243c4aa404f93622aac16e8e131686262a025c3c71ef9010e5a18004807b0014004803d008501261e4801680870014004804313e627044f2804913622aac16e85111c2625d418d898a809300144e0890d131618fc62b80050a7e0612021c009008618d48dc800504d20112021c0431556032c004871d11062aa42248108808b26ec3ec89df071e0ed40aa8d948087002401cc5db007100f61fe83311ed200f2010c021139219244c2403d867e00f41988df309f2140c043804880733204002401b85ca18aa00bc71d18ae22144478017159e1e747c9827f09421f8a00bc3c902ed003e18680048013) (q (ReplayFast.packedGroup 5 0x1b404d80f700fe0024003806f021e07041e4838f01a605c442b880f17b21aec40c8825120e2522008c007001a002402080af006e00fc041809b07920e3c037806d0b9a02cc679801101a6063c02380990c72084c00e81f10b06160431080270a9206540eb401d800e0034037806d0c72034c04d80af07921734092818d028622a427784ed17b20072023c007001a00240c780d3013602bc1e4838f09d219bc17c826b059e1c0c35c818b030605ec4538203103206a400d4011802201f2020c037007e00ae198802a807f022c0668045203e02dc27d8d8f01a100de003800d001202bc04d83c9071e01bc03685cd021a00dc087863b08ce070401f80831c3635ec0cc88251046075c40a8acf157e1df201fc007015e001c004810f00d601140b8853f13fd00de003809b021a01b401e8057000e00240068083015e0f24069818f198e3eec710882510421284349854d17b22aa422f8a49006d00f60038009015e026c08682e7000e002401e80af0136011404b853f01be36140c58d950e2e1ae42ba804680432f5c08a400d800e041a004c0b5000f039c01f800d0c6a001c00480670bb602f402f808f01c2030471d8020807f000c00686f91fc6002405380851c56003431a800900ce016c01f809500d2056448888f9012210bc1fc818901f500fe21b84e509f6311c05c400d8012019c5a2800c8047176432580430d32008c06580a4802f1a642ed8eaf008604cc011801701ba0ca410b84a701290056059867a800b0054331800509762cd404780a0806302cc0628081006219ea011c02300c6019c09988ef00450036004806714ae00fc0068003000e030c38e88831552013402a8205017e01dc059804101da06bc08f8201143a15d46698c12809b013400480a71f56000c05f8061035e13d4059810919e61ae41b3800e809b001c102403f80760022006c0e700060032015c12b03210036004802b00ce00ec00680b319e60104111803f0a7e13e427a800f0bd2081c1338eaf00a23cfa020c009000e00660338e2d011a2fc400c400d801200ec0158b6d110a21545a5800d007e150c2a389df13ba260402689e4807f00ac00381310012019c0f981a50d1e0e2c071917b1e7e1cfc04e400d8196002401d800700ce38b41528bf1001a02ec094812f19e60234363805d0dfe1414266835a8077019c0388133012a23e405880dd04be0162007c0db001e01a412f819c805700ac00480670e32179c06c8c1d03cd00ae001871d110a21545a5888315520024053802b0d1e021401d89ab13e60f3c5b28b7f13be1ae47d5836705da035a01dc009010a1c740538227000e019c01f89750082) (ReplayFast.packedGroup 4 0x36033808b008a3eac2b280630156468412f80a30192009a005c00700da026c037801d021e0044006801b0016019c059801901a6215c35c8d37001e033c05c85e723410076006800b014e003e7d580b309ea33cc03484a51282003a006c0070012003400d808300da026c037810d033200740878467038200442a185790056034c0b2892f16ca075c38988a7115a0e8c40e884d092e040a015c0110016006c03382a517e2024c05c80bb02520234085401d800e0024006801b010604340cc800b00da026c11380110a8615e404280d302ca2d9462c81d7115a22bc3498691074621343ce845f1a5610243fb88370a1e01d200dc00b00360074003810f00ce01b404d806f003e022c022806b203e159406980630156028442b873f0d722cfc0d180278d1230c4039401d8036002c03380cc8037002c03380110116011404b8049096202541048e370141004601d800b800e00740378011021e00dc0038009001a020c036809b038218ec05783c9071e1734015800b0316365456f81d70d7615d42c1889b114206542818621102a2f543ce8027087e10142fb82290c3d002e00680090382119c1e4838f0b9a14fc2a4854709ea100c238842505a622a445388ad115e205440c879d152e012c0e482c50dbe002c00d401d800e004401b85a9015e))) (q (ReplayFast.packedGroup 3 0x2bc00280830002002c069902d0025002e0148000800b000c002800b003e0004361800c800b001c04d80af000a034c0c780090792011470b813e800b001406380008017002c007c0d50001002e0048007000a002c069809b015e032c000811302ba3e4a005c007001202bc0658005013603dc000831d0282044c6cd4005807e03a401e40018006001c037800f0016001408785db0d32311404c86410022026c0008c5501a6088c09880a90062043400b8579125e1ae43888020802f032c21640118016005c007c009000e026c05783c9071e002c03785db0d32010c01c810f01a6063c0b8820102f6203c35c881900a5) (q (ReplayFast.packedGroup 2 0x36000800500460092005c0050002192c0278bc31cae00d434c8078800b000c0078007013602bc002800b031e001c00480d307920e3c0008033027e2b3c40c8f9315be027c34786c30a7e0954016400b80020014501802e800b001c00480af013600140418001021a002c06581131f75002e0048007021a) (ReplayFast.packedGroup 1 0xa0004325804f002a000c0038009021a0014000864b009e395c2ec809b0016034c0068b65114e408c34780ad00f5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453479 : (runProg 6 (evenMask 217) (s2453479,get4 s2453479 0) p2453479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h58 h59 h64 h96 h106 h107 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have good : Claims4 f s2453479 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3560,(R u1 Z6 1),(R u1 Z6 1)⟩,Z907,(R u32 Z1601 32),Z2573⟩,⟨⟨(R u71 Z309 71),Z3854,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),Z1863,(R u117 Z2742 117)⟩,⟨⟨(R Z548 u28 28),Z3948,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1291 u28 28) u58 58),(R u107 Z2214 107),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z721 71),Z4040,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),Z2396,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3614,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z948,(R u65 Z1685 65),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3879,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u6 Z1925 6),(R u117 Z2784 117)⟩,⟨⟨(R Z602 u5 5),Z3974,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u28 28) u59 59),Z2297,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z778,Z4063,Z778,Z778⟩,(R u32 Z1496 32),Z2424,Z3372⟩⟩,⟨⟨⟨Z161,Z3742,Z161,Z161⟩,Z987,Z1749,Z2657⟩,⟨⟨Z433,Z3905,Z433,Z433⟩,Z1158,(R u7 Z1974 7),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1403,Z2331,Z3198⟩,⟨⟨(R u65 Z837 65),Z4089,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,(R Z2483 u108 108),Z3418⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3787,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1041,Z1826,(R u120 Z2685 120)⟩,⟨⟨(R Z496 u43 43),Z3927,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1232 57),(R u120 Z2043 120),Z2850⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1449,Z2363,Z3246⟩,⟨⟨Z878,Z4144,Z878,Z878⟩,Z1553,(R u121 (R u117 Z2525 117) 121),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,Z921,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3861,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u117 Z1886 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z564,Z3952,Z564,Z564⟩,Z1297,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z729 71),Z4046,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),Z2410,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3619,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z952,Z1699,(R Z2641 u123 123)⟩,⟨⟨(R u1 Z379 1),Z3883,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u70 Z1941 70),(R u117 Z2788 117)⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,(R Z1348 u59 59),Z2302,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z795 1),Z4070,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2435,Z3378⟩⟩,⟨⟨⟨Z190,Z3757,Z190,Z190⟩,Z998,Z1775,Z2667⟩,⟨⟨(R u106 Z451 106),Z3909,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1186 u56 56),(R u71 Z1988 71),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u6 Z647 6),Z4000,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2339,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z849,Z4107,Z849,Z849⟩,(R u32 Z1538 32),(R Z2487 u108 108),Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3811,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1051 u69 69),Z1832,Z2689⟩,⟨⟨(R u107 Z507 107),Z3935,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1246 121),(R u120 Z2054 120),(R u120 Z2891 120)⟩,⟨⟨Z686,Z4023,Z686,Z686⟩,Z1453,(R u106 Z2368 106),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,Z1575,(R u121 (R u117 Z2532 117) 121),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,Z929,(R u1 Z1649 1),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3866,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R u117 Z1895 117),Z2770⟩,⟨⟨(R Z577 u108 108),Z3962,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1312,(R u44 Z2242 44),(R u57 Z2927 57)⟩,⟨⟨(R u32 Z745 32),Z4051,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,(R u107 Z2414 107),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z972 u28 28),Z1722,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R u120 Z2793 120)⟩,⟨⟨Z619,Z3982,Z619,Z619⟩,Z1356,Z2317,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z821 65),Z4076,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1517,(R u44 Z2448 44),Z3385⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3771,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1002,(R u107 Z1783 107),Z2677⟩,⟨⟨Z459,Z3915,Z459,Z459⟩,(R Z1210 u96 96),(R u71 Z1997 71),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z653 6),Z4004,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R Z2355 u42 42),Z3225⟩,⟨⟨Z860,Z4132,Z860,Z860⟩,(R u32 Z1543 32),(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3823,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1065 6),(R Z1846 u108 108),Z2693⟩,⟨⟨(R u107 Z516 107),Z3940,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u121 Z1255 121),(R (R Z2086 u42 42) u43 43),(R u120 Z2897 120)⟩,⟨⟨(R u7 Z695 7),Z4029,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R u106 Z2374 106),Z3291⟩,⟨⟨Z895,Z4156,Z895,Z895⟩,(R Z1581 u96 96),Z2548,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3591,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z939,(R u65 Z1673 65),Z2607⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1912 6),(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z590,Z3966,Z590,Z590⟩,(R Z1320 u122 122),Z2277,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u32 Z758 32),Z4057,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1491,(R u107 Z2419 107),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3703,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z977 u28 28),(R u106 Z1733 106),Z2650⟩,⟨⟨(R u65 Z411 65),Z3901,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1958,Z2806⟩,⟨⟨(R Z628 u69 69),Z3986,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1371 u123 123),(R Z2326 u125 125),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u96 96),Z2471,Z3412⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3780,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u117 Z1034 117),Z1799,Z2681⟩,⟨⟨Z468,Z3923,Z468,Z468⟩,(R u57 Z1225 57),(R u71 Z2003 71),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z668 70),Z4012,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1424 u96 96),Z2359,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z872,Z4138,Z872,Z872⟩,Z1547,(R u121 Z2516 121),Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3833,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),(R Z1851 u108 108),(R u117 Z2733 117)⟩,⟨⟨Z528,Z3944,Z528,Z528⟩,(R u121 Z1261 121),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R u120 Z2902 120)⟩,⟨⟨(R u7 Z706 7),Z4033,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1465,Z2385,Z3296⟩,⟨⟨Z900,Z4167,Z900,Z900⟩,(R Z1585 u96 96),(R Z2565 u58 58),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R u1 Z10 1),(R u1 Z10 1)⟩,Z913,(R u32 (R Z1608 u28 28) 32),Z2577⟩,⟨⟨(R u71 Z310 71),Z3858,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),(R u117 Z1881 117),(R u117 Z2745 117)⟩,⟨⟨Z554,Z3949,Z554,Z554⟩,(R (R Z1292 u28 28) u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z723 71),Z4041,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),Z2398,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3615,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z949,(R Z1687 u105 105),Z2623⟩,⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1935 70),(R u117 Z2785 117)⟩,⟨⟨Z607,Z3975,Z607,Z607⟩,(R (R Z1345 u28 28) u59 59),Z2299,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z786 u96 96),Z4065,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1497 32),(R u107 Z2425 107),Z3373⟩⟩,⟨⟨⟨Z187,Z3746,Z187,Z187⟩,Z989,Z1752,Z2661⟩,⟨⟨(R Z443 u42 42),Z3906,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1163,(R u7 Z1976 7),(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u6 Z638 6),Z3997,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1404,Z2332,Z3199⟩,⟨⟨Z840,Z4104,Z840,Z840⟩,(R u32 Z1535 32),(R Z2484 u108 108),Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1043 117),Z1828,(R u120 Z2686 120)⟩,⟨⟨Z503,Z3928,Z503,Z503⟩,(R u57 Z1234 57),(R u120 Z2045 120),(R u120 Z2886 120)⟩,⟨⟨(R u70 Z677 70),Z4017,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1450,Z2365,Z3247⟩,⟨⟨Z880,Z4145,Z880,Z880⟩,Z1571,(R u121 Z2528 121),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2589 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3862,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1889,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z574,Z3955,Z574,Z574⟩,Z1303,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z730 71),Z4047,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2411,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3620,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z955,Z1705,(R Z2642 u123 123)⟩,⟨⟨(R u1 Z383 1),Z3884,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u70 Z1944 70),(R u120 Z2790 120)⟩,⟨⟨Z613,Z3979,Z613,Z613⟩,Z1349,Z2304,(R u57 Z3111 57)⟩,⟨⟨(R u1 Z798 1),Z4071,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u44 Z2436 44),Z3380⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3759,(R u6 Z255 6),(R u6 Z255 6)⟩,Z999,(R u107 Z1777 107),(R u120 Z2674 120)⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,(R u120 Z1193 120),(R u71 Z1991 71),(R u120 Z2837 120)⟩,⟨⟨(R u6 Z648 6),Z4001,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,Z2343,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z854,Z4110,Z854,Z854⟩,(R u32 Z1539 32),Z2488,Z3441⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3816,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1057,Z1835,(R u120 Z2690 120)⟩,⟨⟨(R u107 Z510 107),Z3936,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1249 121),Z2059,(R u120 Z2892 120)⟩,⟨⟨(R u7 Z688 7),Z4024,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1454,Z2369,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z889,Z4151,Z889,Z889⟩,Z1576,Z2541,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,Z931,(R u1 Z1650 1),Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3868,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2771⟩,⟨⟨(R Z578 u108 108),Z3963,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1317 u122 122),(R u44 Z2243 44),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z749 32),Z4054,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1487,(R u107 Z2415 107),Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z973 u28 28),(R u106 Z1724 106),(R Z2646 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3896,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,Z1362,(R (R Z2323 u105 105) u125 125),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,(R Z2459 u64 64),Z3386⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3775,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1003,(R u107 Z1786 107),(R u120 Z2678 120)⟩,⟨⟨(R u106 Z460 106),Z3916,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1216,(R u71 Z1999 71),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z661 70),Z4009,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u106 Z2356 106),Z3231⟩,⟨⟨Z863,Z4133,Z863,Z863⟩,(R u32 Z1544 32),(R u57 Z2502 57),Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3824,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1067 6),(R Z1847 u108 108),Z2697⟩,⟨⟨(R u107 Z519 107),Z3941,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1257 121),(R u106 Z2161 106),(R u120 Z2899 120)⟩,⟨⟨(R u7 Z697 7),Z4030,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1459,Z2379,(R u120 Z3292 120)⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,(R Z1582 u96 96),Z2554,Z3524⟩⟩⟩,⟨⟨⟨⟨Z35,Z3593,Z35,Z35⟩,Z942,(R u65 Z1676 65),(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z596,Z3967,Z596,Z596⟩,(R Z1321 u122 122),Z2280,Z3052⟩,⟨⟨Z761,Z4060,Z761,Z761⟩,(R u32 Z1492 32),(R u107 Z2420 107),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z978,(R u106 Z1736 106),Z2651⟩,⟨⟨(R Z417 u105 105),Z3902,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1153 71),(R u7 Z1962 7),Z2823⟩,⟨⟨(R Z630 u69 69),Z3987,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1372 u123 123),(R (R Z2327 u105 105) u125 125),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4084,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1530 u96 96),Z2475,Z3413⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3783,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1035,(R u44 Z1801 44),Z2682⟩,⟨⟨Z474,Z3924,Z474,Z474⟩,(R u57 Z1226 57),(R u71 Z2004 71),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z670 70),Z4013,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u96 96),(R u106 Z2360 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4139,Z873,Z873⟩,Z1549,(R u121 (R u117 Z2519 117) 121),Z3498⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3835,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),Z1852,(R u117 Z2736 117)⟩,⟨⟨(R u44 Z534 44),Z3945,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1263,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z714 71),Z4034,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,Z2386,(R u120 Z3298 120)⟩,⟨Z902,Z1586,(R Z2566 u58 58),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,Z916,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2579⟩,⟨⟨(R u71 Z311 71),Z3859,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1883,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z556,Z3950,Z556,Z556⟩,(R (R Z1293 u28 28) u58 58),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z726 71),Z4042,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R Z2404 u43 43),(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3616,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z950,Z1693,Z2626⟩,⟨⟨(R u1 Z376 1),Z3881,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u70 Z1938 70),(R u117 Z2786 117)⟩,⟨⟨Z609,Z3976,Z609,Z609⟩,(R (R Z1346 u28 28) u59 59),Z2300,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z789 u96 96),Z4068,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1499,(R u107 Z2427 107),Z3375⟩⟩,⟨⟨⟨Z188,Z3749,Z188,Z188⟩,Z991,Z1758,Z2662⟩,⟨⟨Z448,Z3907,Z448,Z448⟩,(R u32 Z1168 32),(R u7 Z1977 7),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u6 Z642 6),Z3998,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,Z2333,Z3200⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,(R u32 Z1536 32),Z2485,Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3792,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1045 117),Z1829,Z2687⟩,⟨⟨(R u107 Z504 107),Z3933,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1235 57),(R u120 Z2049 120),(R u120 Z2887 120)⟩,⟨⟨(R u70 Z679 70),Z4018,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1451,(R u106 Z2366 106),Z3257⟩,⟨⟨Z882,Z4146,Z882,Z882⟩,Z1572,(R u121 Z2529 121),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,Z926,Z1640,(R Z2591 u122 122)⟩,⟨⟨Z315,Z3863,Z315,Z315⟩,(R u70 Z1099 70),(R u117 Z1890 117),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z575 u108 108),Z3956,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1307,(R u44 Z2240 44),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z732 71),Z4048,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2412,Z3320⟩⟩,⟨⟨⟨Z88,Z3629,Z88,Z88⟩,Z958,(R Z1715 u42 42),Z2643⟩,⟨⟨(R u1 Z386 1),Z3885,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),(R u70 Z1946 70),(R u120 Z2791 120)⟩,⟨⟨Z616,Z3980,Z616,Z616⟩,Z1350,Z2306,(R u57 Z3112 57)⟩,⟨⟨(R u1 Z804 1),Z4074,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2439,Z3382⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3762,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1000,Z1778,Z2675⟩,⟨⟨(R u106 Z454 106),Z3911,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u120 Z1196 120),(R u71 Z1993 71),(R u120 Z2838 120)⟩,⟨⟨(R u6 Z650 6),Z4002,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2345,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z856,Z4111,Z856,Z856⟩,(R u32 Z1540 32),(R u57 Z2490 57),Z3443⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3817,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1060 6),Z1837,(R u120 Z2691 120)⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,(R u121 Z1251 121),(R u57 Z2081 57),(R u120 Z2893 120)⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1455,Z2371,(R Z3262 u123 123)⟩,⟨⟨Z892,Z4152,Z892,Z892⟩,Z1578,Z2542,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,Z933,Z1661,Z2595⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1905,(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R Z579 u108 108),Z3964,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1318 u122 122),(R u44 (R (R Z2245 u42 42) u43 43) 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u32 Z751 32),Z4055,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,Z2416,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z975 u28 28),(R u106 Z1727 106),Z2647⟩,⟨⟨(R u65 Z405 65),Z3897,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u70 Z1951 70),Z2796⟩,⟨⟨Z625,Z3984,Z625,Z625⟩,Z1365,(R Z2324 u105 105),Z3158⟩,⟨⟨(R u65 Z826 65),Z4081,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2464,Z3388⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3776,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1004,(R u107 Z1789 107),(R u120 Z2679 120)⟩,⟨⟨(R u106 Z463 106),Z3921,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u57 Z1220 57),(R u71 Z2000 71),(R u117 Z2843 117)⟩,⟨⟨(R u70 Z664 70),Z4010,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u96 96),Z2357,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z866,Z4134,Z866,Z866⟩,Z1545,(R u57 Z2503 57),Z3472⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3825,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1069 6),(R Z1849 u108 108),(R u117 Z2729 117)⟩,⟨⟨Z521,Z3942,Z521,Z521⟩,(R u121 Z1258 121),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u120 Z2900 120)⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,Z2382,Z3293⟩,⟨⟨Z897,Z4165,Z897,Z897⟩,(R Z1583 u96 96),(R Z2562 u58 58),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3596,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z945,(R u65 Z1679 65),(R Z2616 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3877,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1923 6),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z599,Z3968,Z599,Z599⟩,Z1322,Z2283,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z769,Z4061,Z769,Z769⟩,(R u32 Z1493 32),(R u107 Z2421 107),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z980,Z1742,Z2655⟩,⟨⟨Z421,Z3903,Z421,Z421⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2824⟩,⟨⟨(R Z631 u69 69),Z3988,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1373 u123 123),(R (R Z2328 u105 105) u125 125),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4087,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1531 u96 96),Z2477,Z3415⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3784,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u117 Z1037 117),Z1803,Z2683⟩,⟨⟨Z477,Z3925,Z477,Z477⟩,(R u57 Z1229 57),Z2011,(R u117 Z2847 117)⟩,⟨⟨(R u70 Z673 70),Z4014,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1427 u96 96),(R u106 Z2361 106),(R Z3237 u59 59)⟩,⟨⟨Z875,Z4140,Z875,Z875⟩,Z1550,(R u121 Z2522 121),Z3501⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3837,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),Z1854,(R u117 Z2738 117)⟩,⟨⟨Z538,Z3946,Z538,Z538⟩,Z1269,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u120 Z2905 120)⟩,⟨⟨(R u71 Z717 71),Z4036,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2390,(R u120 Z3301 120)⟩,⟨Z903,(R u32 Z1589 32),(R Z2567 u58 58),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,Z919,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2583⟩,⟨⟨(R u71 Z312 71),Z3860,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R u117 Z1884 117),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z561,Z3951,Z561,Z561⟩,(R (R Z1295 u28 28) u58 58),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2910 120)⟩,⟨⟨(R u71 Z727 71),Z4045,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),(R u107 Z2409 107),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z951,Z1696,Z2639⟩,⟨⟨(R u1 Z377 1),Z3882,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u70 Z1940 70),(R u117 Z2787 117)⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R (R Z1347 u28 28) u59 59),Z2301,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z790 u96 96),Z4069,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1500,Z2432,Z3376⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,Z997,(R u107 Z1774 107),Z2663⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R u32 Z1174 32),(R u7 Z1978 7),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u6 Z644 6),Z3999,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2337,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z847,Z4106,Z847,Z847⟩,(R u32 Z1537 32),(R Z2486 u108 108),Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3810,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u117 Z1048 117),Z1831,Z2688⟩,⟨⟨Z506,Z3934,Z506,Z506⟩,Z1237,(R u120 Z2051 120),(R u120 Z2890 120)⟩,⟨⟨Z682,Z4020,Z682,Z682⟩,Z1452,(R u106 Z2367 106),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z884,Z4147,Z884,Z884⟩,Z1573,(R u121 (R u117 Z2531 117) 121),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R u1 Z1647 1),(R Z2592 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3864,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u117 Z1892 117),Z2753⟩,⟨⟨(R Z576 u108 108),Z3961,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1309,(R u44 Z2241 44),(R u57 Z2926 57)⟩,⟨⟨Z739,Z4049,Z739,Z739⟩,(R u32 Z1485 32),(R u107 Z2413 107),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z964,(R u106 Z1721 106),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R u120 Z2792 120)⟩,⟨⟨Z618,Z3981,Z618,Z618⟩,Z1351,Z2311,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z806 1),Z4075,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R u44 Z2442 44),Z3384⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3763,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1001,(R u107 Z1780 107),Z2676⟩,⟨⟨(R u106 Z457 106),Z3912,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u120 Z1202 120),(R u71 Z1994 71),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z651 6),Z4003,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R Z2351 u42 42),Z3211⟩,⟨⟨Z858,Z4112,Z858,Z858⟩,(R u32 Z1541 32),(R u57 Z2496 57),Z3445⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3818,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1063 6),Z1838,(R u120 Z2692 120)⟩,⟨⟨(R u107 Z513 107),Z3938,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1252 121),(R u57 Z2083 57),(R u120 Z2896 120)⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,(R u106 Z2372 106),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z894,Z4155,Z894,Z894⟩,Z1579,Z2545,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,Z937,(R u65 Z1670 65),Z2601⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1909 6),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z580,Z3965,Z580,Z580⟩,(R Z1319 u122 122),Z2276,(R u121 Z2943 121)⟩,⟨⟨(R u32 Z755 32),Z4056,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1490,Z2418,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z976 u28 28),(R u106 Z1730 106),Z2649⟩,⟨⟨(R u65 Z408 65),Z3900,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1952,Z2797⟩,⟨⟨(R Z627 u69 69),Z3985,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1370 u123 123),(R (R Z2325 u105 105) u125 125),Z3167⟩,⟨⟨(R u65 Z828 65),Z4082,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1528 u96 96),Z2469,Z3390⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3778,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R Z1027 u5 5) u53 53),Z1795,(R u120 Z2680 120)⟩,⟨⟨(R u106 Z466 106),Z3922,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u57 Z1223 57),(R u71 Z2002 71),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z667 70),Z4011,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u96 96),Z2358,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z868,Z4137,Z868,Z868⟩,Z1546,(R Z2511 u53 53),Z3488⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3830,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1071 6),(R Z1850 u108 108),(R u117 Z2730 117)⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,(R u121 Z1260 121),(R (R u106 (R Z2165 u105 105) 106) u108 108),(R u120 Z2901 120)⟩,⟨⟨(R u7 Z704 7),Z4032,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2384,(R u120 Z3295 120)⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,(R Z1584 u96 96),(R Z2563 u58 58),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3613,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z947,(R u65 Z1682 65),(R Z2618 u59 59)⟩,⟨⟨Z368,Z3878,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1924 6),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R Z601 u5 5),Z3973,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1336,Z2289,Z3096⟩,⟨⟨Z772,Z4062,Z772,Z772⟩,(R u32 Z1494 32),Z2422,Z3341⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,Z982,Z1746,Z2656⟩,⟨⟨Z424,Z3904,Z424,Z424⟩,(R u71 Z1156 71),(R u7 Z1968 7),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,(R Z1374 u123 123),Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4088,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1533 u96 96),(R Z2482 u108 108),Z3417⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3786,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u117 Z1039 117),Z1822,(R u120 Z2684 120)⟩,⟨⟨Z480,Z3926,Z480,Z480⟩,(R u57 Z1231 57),(R Z2034 u56 56),Z2849⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u106 Z2362 106),Z3245⟩,⟨⟨Z876,Z4141,Z876,Z876⟩,Z1552,(R u121 Z2523 121),Z3505⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3841,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),Z1857,(R u117 Z2739 117)⟩,⟨⟨(R u44 Z540 44),Z3947,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1277,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z720 71),Z4039,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1471,Z2392,Z3302⟩,⟨Z905,(R u32 Z1590 32),Z2570,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453479 ok2453479)
