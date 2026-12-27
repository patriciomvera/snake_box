import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 123159664394326) (lf 548899) (lf 548899)) (lf 8560118009301034107016) (lf 14027432139) (lf 2039929)) (node (lf 927837191354318982) (lf 105015777091735) (lf 8120967257) (lf 3277079)) (node (lf 7969822186296669536392) (lf 9298023808194401697948) (lf 122610245099727) (lf 1474567)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 16712016101) (lf 119856968712216))) (node (node (node (lf 565253) (lf 128657893703776) (lf 565253) (lf 565253)) (lf 499757) (lf 14966989007) (lf 140754468700348)) (node (lf 84672462880915) (lf 66524279021593) (lf 1794139) (lf 3195229)) (node (lf 1286173) (lf 106115691372703) (lf 436900847076114464) (lf 15436144742)) (node (lf 99517413499043) (lf 127007486173379) (lf 7181475885) (lf 12886376512))) (node (node (node (lf 110512261243017) (lf 138555109113976) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 14027432137) (lf 141304359002337)) (node (lf 47832447000599) (lf 279256166205571098) (lf 6510321741) (lf 1187973)) (node (lf 1302559) (lf 1581121) (lf 1876069) (lf 12215001142)) (node (lf 127004935774371) (lf 119311039013063) (lf 16040911055) (lf 125356540198966))) (node (node (lf 1679517) (lf 12953460911) (lf 122060287959190) (lf 3227913)) (node (lf 7896026205551422750854) (lf 106115557187765) (lf 53332690001951) (lf 15301910628)) (node (lf 8191210140627843104918) (lf 9445602263833815416992) (lf 127558852591782) (lf 15436226662)) (node (lf 26940786647049) (lf 120410416455883) (lf 17248886961) (lf 117660629778496)))) (node (node (node (node (lf 1597573) (lf 136353804124246) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 14832771277) (lf 1024059)) (node (lf 401425) (lf 101167352037526) (lf 66526963769417) (lf 3195173)) (node (lf 102815008792731) (lf 35738356244535) (lf 140202699612319) (lf 12483354682)) (node (lf 8265006124671624741008) (lf 1630279) (lf 15638012073) (lf 138548666662936))) (node (node (node (lf 1613957) (lf 126459138850916) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 16040714443) (lf 8523604031)) (node (lf 1946361877) (lf 136901614297269) (lf 122610245001371) (lf 3342701)) (node (lf 6241361941) (lf 105015911309487) (lf 141302345490641) (lf 16644104312)) (node (lf 8412526037914533249156) (lf 8486430125394151096454) (lf 1957999) (lf 15033860192))) (node (node (lf 237585) (lf 16040452267) (lf 6174736452) (lf 141304358772929)) (node (lf 84023517546408279781031942) (lf 105015911211163) (lf 105181121531399715726917660) (lf 1474565)) (node (lf 6375596055) (lf 292766964886405152) (lf 15638241445) (lf 12886089792)) (node (lf 100617059360931) (lf 119311039013061) (lf 140203773485287) (lf 139650191573046))) (node (node (lf 385041) (lf 12953460905) (lf 1777753) (lf 3260685)) (node (lf 18143619751945) (lf 103916399665325) (lf 69825364418639) (lf 15704563818)) (node (lf 53330676293663) (lf 13624713411) (lf 57731273498665) (lf 16644186232)) (node (lf 3837174995301750308872) (lf 120410416439491) (lf 140753462165680) (lf 128655746220096)))) (node (node (node (node (lf 1335443) (lf 125358956118106) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 5436465223) (lf 876635)) (node (lf 1450129) (lf 35737953558569) (lf 123709622509721) (lf 3350935)) (node (lf 120409073885339) (lf 69823350956079) (lf 9371954918370892693662) (lf 14362001415)) (node (lf 11476983971) (lf 98530627489893313900199942) (lf 131407411765419) (lf 102265856147496))) (node (node (node (lf 319495) (lf 139653278580836) (lf 319495) (lf 319495)) (lf 3288719399) (lf 8781650092566125297862) (lf 140203773386943)) (node (lf 99516339626131) (lf 106115288703145) (lf 120960977551514) (lf 3252619)) (node (lf 12684861595) (lf 140200551866527) (lf 141302345474257) (lf 17046757502)) (node (lf 30239321546787) (lf 44535120453701) (lf 69826438291503) (lf 16644472952))) (node (node (lf 630829) (lf 8781505959783715651750) (lf 1761367) (lf 9482770506747171569856)) (node (lf 100615985504407) (lf 103366643761306) (lf 139103053766861) (lf 12483338298)) (node (lf 12819112095) (lf 141300197728441) (lf 61029808136231) (lf 14362484822)) (node (lf 8486285992611741450374) (lf 128107668971721) (lf 140203773485231) (lf 119859250413626))) (node (node (lf 1433745) (lf 12685058197) (lf 5973401625) (lf 3244303)) (node (lf 3246879176145877778440) (lf 139100906021021) (lf 123710025195727) (lf 16912523388)) (node (lf 87045020344130017658339344) (lf 5167947843) (lf 66527500738633) (lf 17046839422)) (node (lf 101716705222823) (lf 981897982156300482) (lf 140753059315888) (lf 119860189937736)))) (node (node (node (node (lf 1089541) (lf 138553095848026) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 7449731143) (lf 1024093)) (node (lf 1812127763) (lf 66524279136281) (lf 1117015867454570696) (lf 3342667)) (node (lf 120409073868947) (lf 106115691405487) (lf 53332690051105) (lf 15033491552)) (node (lf 55528357437477) (lf 118211393167559) (lf 15772237994) (lf 138549740404776))) (node (node (node (lf 1368199) (lf 139653412798566) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 12396644407632502292496) (lf 1153061708313116862)) (node (lf 1237015) (lf 9150449853405433594024) (lf 68725987057755) (lf 1089543)) (node (lf 14832378013) (lf 9371810785588751548590) (lf 9445746397716005191840) (lf 11275477032)) (node (lf 56628540137507) (lf 3837319128084159971336) (lf 17114718443) (lf 105565330604086))) (node (node (lf 1679505) (lf 11215841098488869093392) (lf 48384350666774) (lf 3219847)) (node (lf 118209782145171) (lf 68723839311931) (lf 1826911) (lf 14630469637)) (node (lf 14966579355) (lf 9445602264933595545776) (lf 131407143297191) (lf 15033573472)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 16040927441) (lf 128655343566906))) (node (node (lf 1695879) (lf 34088619008038) (lf 66526426882121) (lf 3195157)) (node (lf 119307817394327) (lf 139101174472877) (lf 140202833862871) (lf 1105937)) (node (lf 123705863954585) (lf 112713432342723) (lf 16712016103) (lf 102264782405656)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 2072805) (lf 136352864600136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125358687682646) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 13758980293) (lf 1040509)) (node (lf 1187857) (lf 105015642742935) (lf 6510288921) (lf 3195163)) (node (lf 7969822190145161576584) (lf 9298023808194401632412) (lf 140202699612375) (lf 1474695)) (node (lf 123708011454617) (lf 1026930679425286276) (lf 15638241481) (lf 123155503644696))) (node (node (node (lf 1122437) (lf 136354475212896) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 16040730831) (lf 2089087)) (node (lf 1220629) (lf 106115288719541) (lf 122610379350219) (lf 3342685)) (node (lf 2214830101) (lf 140200686117047) (lf 436900846807679008) (lf 15704342535)) (node (lf 99517413531813) (lf 127008023044291) (lf 8389435469) (lf 13423247432))) (node (node (node (lf 6198790635083801870468) (lf 139654620758136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 15101206733) (lf 17249067257)) (node (lf 47832446984211) (lf 105016045559979) (lf 8389402717) (lf 10200743941)) (node (lf 2214846487) (lf 292768064666533936) (lf 6778560549) (lf 12482723857)) (node (lf 100617059377319) (lf 128107132035271) (lf 16040911023) (lf 128655075131446))) (node (node (lf 1679533) (lf 106114751766697) (lf 118761685827734) (lf 3178765)) (node (lf 18143619768341) (lf 106115557187757) (lf 69825498701903) (lf 15435874309)) (node (lf 1318945) (lf 4765294659) (lf 130857387475110) (lf 15704342545)) (node (lf 3837174995301750325284) (lf 129206509478091) (lf 15638077617) (lf 119859653066816)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 14832738501) (lf 1040491)) (node (lf 663569) (lf 855785096552431766) (lf 66526963769369) (lf 3211569)) (node (lf 120407194837147) (lf 69823350956091) (lf 140202699579599) (lf 12886007872)) (node (lf 8265006124671490523280) (lf 56630687899719) (lf 9150634525732254580904) (lf 139648178307096))) (node (node (node (lf 1105927) (lf 128658162139236) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 14966972615) (lf 69826438225983)) (node (lf 10182728842672787832836) (lf 106115288719529) (lf 122060556427466) (lf 3162479)) (node (lf 6241624093) (lf 105015911309471) (lf 123710025113761) (lf 16912449543)) (node (lf 8412526040113556504708) (lf 8486466157489772093574) (lf 69826438324327) (lf 15302295652))) (node (node (lf 368657) (lf 12819226791) (lf 6174736404) (lf 17249050849)) (node (lf 87421443301523) (lf 104466222637226) (lf 123709890977997) (lf 1474693)) (node (lf 6375858207) (lf 106115691421873) (lf 128108474179749) (lf 13422362641)) (node (lf 127005338427555) (lf 128107132035269) (lf 131407411994831) (lf 105565599039546))) (node (node (lf 647185) (lf 7084346957107568115856) (lf 6510288983) (lf 3326221)) (node (lf 48930482233365) (lf 103916399665309) (lf 69825364418591) (lf 16643981317)) (node (lf 35736342732825) (lf 13624729795) (lf 66527500755017) (lf 16912449553)) (node (lf 97318121824421) (lf 129206509461699) (lf 130857454665904) (lf 138551351017536)))) (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 6376005711) (lf 876603)) (node (lf 1712273) (lf 35737953558553) (lf 119311441666201) (lf 3227975)) (node (lf 102815008776339) (lf 69823350956063) (lf 9371950412022486253726) (lf 14362402902)) (node (lf 93469629776035) (lf 113812943986883) (lf 15973834954) (lf 117659019165736))) (node (node (node (lf 581639) (lf 128658296356966) (lf 581639) (lf 581639)) (lf 4228259887) (lf 1712209) (lf 140754603065566)) (node (lf 99516339658901) (lf 106115288703129) (lf 122060489179290) (lf 3187075)) (node (lf 14832345243) (lf 140200551833775) (lf 141302345441441) (lf 10200743953)) (node (lf 56627600613411) (lf 48933166964805) (lf 13503516619794991923246) (lf 16912908412))) (node (node (lf 9887797121271134814212) (lf 1450033) (lf 52232641372183) (lf 3162371)) (node (lf 118208171548823) (lf 104466155389082) (lf 139103053766813) (lf 12885991488)) (node (lf 14966595743) (lf 106115557105825) (lf 60480119693382) (lf 14630469649)) (node (lf 8486322024707362447494) (lf 8560262142083443769540) (lf 140203773452495) (lf 123157785346106))) (node (node (lf 1695889) (lf 12148056213) (lf 53332287348809) (lf 3260687)) (node (lf 3246879176145877762056) (lf 106115557138605) (lf 140202833862875) (lf 17046683653)) (node (lf 106113677910173) (lf 6778560579) (lf 66527500738601) (lf 92369177608216)) (node (lf 97318121824393) (lf 1053955576194228418) (lf 2072825) (lf 123158724870216)))) (node (node (node (node (lf 73733) (lf 139652607492186) (lf 73733) (lf 73733)) (lf 3288703019) (lf 7449862223) (lf 1024061)) (node (lf 10134659219) (lf 35737953443865) (lf 1117015867454570648) (lf 3178833)) (node (lf 837756402579759250) (lf 106115691405471) (lf 53332555735073) (lf 15301640199)) (node (lf 10773096719422698307588) (lf 127007486189767) (lf 130857655943338) (lf 139649252048936))) (node (node (node (lf 1630343) (lf 136355146301546) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 114912858317001) (lf 1153061708313116862)) (node (lf 30238247673875) (lf 9150449853405433495704) (lf 6241869901) (lf 1106053)) (node (lf 12684861589) (lf 9371810785588751548574) (lf 9445746397716005126304) (lf 1474577)) (node (lf 56628540203047) (lf 3837319128084159954952) (lf 16040943823) (lf 117659958689846))) (node (node (lf 1286277) (lf 11879702701) (lf 119311441649815) (lf 3227907)) (node (lf 118209782210711) (lf 68723839311917) (lf 53332690034775) (lf 14630821978)) (node (lf 12819095703) (lf 9445602264933595545760) (lf 130857454854342) (lf 15301640209)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 16040927409) (lf 136351925076026))) (node (node (lf 1433759) (lf 34088619008022) (lf 48934106505241) (lf 3227925)) (node (lf 119309428007063) (lf 139101174472861) (lf 123710025162911) (lf 1187975)) (node (lf 123708011454623) (lf 125907571876035) (lf 15638257865) (lf 105563317338136)) (node (lf 8560081976655523119240) (lf 663629) (lf 2072757) (lf 138551887888456))))) (node (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 129204361732267) (lf 14832738507) (lf 1024107)) (node (lf 139273) (lf 104465954168998) (lf 8120901705) (lf 3277083)) (node (lf 7969822190145161560200) (lf 9298023808193998979228) (lf 122610245099679) (lf 12214919222)) (node (lf 7084274890716363292816) (lf 1026932878448541828) (lf 15638241449) (lf 128653061865496))) (node (node (node (lf 1220741) (lf 138553498501216) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 13893198023) (lf 8523735135)) (node (lf 1677893651) (lf 101717107974313) (lf 122610379350171) (lf 3318163)) (node (lf 6241394717) (lf 140200686117039) (lf 436899747296051232) (lf 15704580202)) (node (lf 125905692598437) (lf 127008023109831) (lf 8389435437) (lf 14362771542))) (node (node (node (lf 7379382255801213173892) (lf 139654889193596) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 15101206729) (lf 17249067233)) (node (lf 47832447049751) (lf 105016045559963) (lf 6510321693) (lf 10201636888)) (node (lf 2080595991) (lf 292768064666533920) (lf 57181383196708) (lf 12483436602)) (node (lf 127005338443943) (lf 128107668906183) (lf 17114718415) (lf 136351656640566))) (node (node (lf 918828892453732484) (lf 11879686313) (lf 999917878962077846) (lf 3195149)) (node (lf 13745439023113) (lf 106115557187741) (lf 69825498701855) (lf 15436128358)) (node (lf 35736342749209) (lf 40686628405315) (lf 1908841) (lf 15704662122)) (node (lf 3837174991453258285064) (lf 129206375243971) (lf 17248690353) (lf 123158187999296)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 990906280989769924) (lf 1040475)) (node (lf 1187977) (lf 104465886920854) (lf 66526426767385) (lf 3309873)) (node (lf 102814874558611) (lf 35738356211759) (lf 140202699579551) (lf 13422362631)) (node (lf 11208532131) (lf 56630687883331) (lf 1925227) (lf 12080971816))) (node (node (node (lf 73735) (lf 136354743648356) (lf 73735) (lf 73735)) (lf 846773498580123812) (lf 16040714439) (lf 69826371108926)) (node (lf 86321931657363) (lf 106115288719513) (lf 999920078253801626) (lf 3285391)) (node (lf 10805813403) (lf 140200551866551) (lf 141302345490593) (lf 16912539772)) (node (lf 8412526040113757855876) (lf 8486466157489704943750) (lf 61030076833839) (lf 15436513382))) (node (node (lf 630801) (lf 16040452263) (lf 5906137108) (lf 17249050817)) (node (lf 100615582834835) (lf 104466222637210) (lf 139103322218715) (lf 12214902838)) (node (lf 10805829787) (lf 106115691421857) (lf 127558718357668) (lf 13422960712)) (node (lf 127005875364007) (lf 128107668906181) (lf 131407411994799) (lf 109963645616186))) (node (node (lf 9961593105864873607174) (lf 12685090997) (lf 5973401673) (lf 3162383)) (node (lf 3246879176145877778452) (lf 139100906021045) (lf 105785658228184424664121374) (lf 16644087928)) (node (lf 53330676293661) (lf 111063963566275) (lf 66527500754985) (lf 16912621692)) (node (lf 101716168335525) (lf 129207314800843) (lf 140753461969072) (lf 139650862661696)))) (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 7449747535) (lf 745531)) (node (lf 1204243) (lf 66524816023607) (lf 123709622395033) (lf 3260743)) (node (lf 120407194820755) (lf 69823216705591) (lf 1843297) (lf 14630469639)) (node (lf 1351717) (lf 118210990497987) (lf 15973834922) (lf 119858042454056))) (node (node (node (lf 1122439) (lf 136354877866086) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 53331750395977) (lf 140754603065534)) (node (lf 810733704834072708) (lf 101716973658265) (lf 1810525) (lf 3219847)) (node (lf 10805813397) (lf 140200551833759) (lf 9445746397716005191888) (lf 10201735192)) (node (lf 56628003282983) (lf 3837319128084159971396) (lf 13503584176538449985582) (lf 17047126142))) (node (node (lf 1286289) (lf 35737416622121) (lf 51682952798278) (lf 3187075)) (node (lf 118209782161559) (lf 1548349) (lf 1135028616763637916) (lf 13422862408)) (node (lf 10671579287) (lf 141300197728417) (lf 60480119693350) (lf 14630920282)) (node (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 140203773452463) (lf 125356808634426))) (node (node (lf 1302663) (lf 846777897163456660) (lf 66526963769431) (lf 3293455)) (node (lf 88520954929301) (lf 106115557138589) (lf 123710025195679) (lf 17046741118)) (node (lf 123705863954589) (lf 6778593349) (lf 15638257893) (lf 12080840728)) (node (lf 128105521160359) (lf 1679437) (lf 2040037) (lf 125357748158536)))) (node (node (node (node (lf 172037) (lf 125359358771296) (lf 172037) (lf 172037)) (lf 401453) (lf 14027448523) (lf 17249050845)) (node (lf 10403094675) (lf 66524816023593) (lf 1117012018962432152) (lf 3211601)) (node (lf 981871590655615122) (lf 140200686117051) (lf 436900847076180048) (lf 15301927012)) (node (lf 95119098552483) (lf 127008023060679) (lf 8389484645) (lf 12215287862))) (node (node (node (lf 40134926082057) (lf 138554169589866) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 14027448521) (lf 140203706269886)) (node (lf 47830433718291) (lf 9150449853405299277976) (lf 8389369947) (lf 1187845)) (node (lf 14832345237) (lf 9371810785588751483038) (lf 9445746397715736690848) (lf 1474705)) (node (lf 96218610196643) (lf 119310502125765) (lf 16040943791) (lf 119858981978166))) (node (node (lf 1417349) (lf 106114751783081) (lf 122609976533143) (lf 3350935)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 53332690001999) (lf 15033475168)) (node (lf 14966579351) (lf 9445602264933595480224) (lf 130857454854310) (lf 15302008932)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 17248936145) (lf 138550948364346))) (node (node (lf 1695903) (lf 30790016876566) (lf 66526426882073) (lf 3277077)) (node (lf 6789122479188201341064) (lf 7084401006900703232156) (lf 140202833862863) (lf 10201653272)) (node (lf 106113677893785) (lf 125907840344261) (lf 15638257833) (lf 109961363914776)) (node (lf 8560118005452542083208) (lf 6241755205) (lf 1876149) (lf 139651399532616))))) (node (node (node (node (node (lf 1335429) (lf 128657222615126) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 14027432133) (lf 1024091)) (node (lf 270353) (lf 104465954168982) (lf 8120901657) (lf 3211553)) (node (lf 10404368998033204142098) (lf 1564735) (lf 140202699612367) (lf 12482723847)) (node (lf 8265006124671624773776) (lf 1026932878649892996) (lf 16712016073) (lf 136349643374616))) (node (node (node (lf 1351813) (lf 139653010145376) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 14966972619) (lf 8523735103)) (node (lf 1946329107) (lf 101717107974297) (lf 121510733373595) (lf 3342687)) (node (lf 4093878293) (lf 140200686117023) (lf 123710025179297) (lf 16643981319)) (node (lf 8412490009117514285188) (lf 7896134315035445444742) (lf 1639378441197944876) (lf 14631207002))) (node (node (lf 7379454313395251101828) (lf 12819226795) (lf 8265082710607389065360) (lf 17249067201)) (node (lf 84023517438318590189256710) (lf 103916399583387) (lf 8389369885) (lf 11275378728)) (node (lf 4228112407) (lf 292768064398032928) (lf 15638241477) (lf 12885426193)) (node (lf 127005875314855) (lf 119310502125705) (lf 17114718383) (lf 138550679928886))) (node (node (lf 253969) (lf 12953460909) (lf 122060220711062) (lf 3244301)) (node (lf 48930482233367) (lf 139101174472891) (lf 52232909938719) (lf 15704342533)) (node (lf 53328528793625) (lf 13356277955) (lf 66527500755045) (lf 16643981329)) (node (lf 3837174995301750325256) (lf 129207314784459) (lf 140753462165712) (lf 125357211287616)))) (node (node (node (node (lf 1597575) (lf 123159932829786) (lf 1597575) (lf 1597575)) (lf 129204361715875) (lf 1695823) (lf 1040443)) (node (lf 1319057) (lf 1515577) (lf 123709622509769) (lf 3277117)) (node (lf 120407060603027) (lf 69823350956087) (lf 8265145767599913156766) (lf 13422878792)) (node (lf 11476967587) (lf 56630687948871) (lf 7449960523) (lf 100066832859176))) (node (node (node (lf 188423) (lf 138553766936676) (lf 188423) (lf 188423)) (lf 1433647) (lf 16040845519) (lf 141304358756543)) (node (lf 99516071190675) (lf 101717107875993) (lf 122060556427418) (lf 3342703)) (node (lf 10537361557) (lf 140200551866543) (lf 141302345474265) (lf 17046683655)) (node (lf 1368103) (lf 1646665) (lf 69826438291535) (lf 15704948842))) (node (node (lf 368669) (lf 16040583343) (lf 6174572564) (lf 17248821441)) (node (lf 118207768879251) (lf 855787295844155546) (lf 123709890977949) (lf 12482723845)) (node (lf 10805829783) (lf 141300197744801) (lf 1892455) (lf 14362001425)) (node (lf 6715398561535624495238) (lf 128106595131529) (lf 140203773485263) (lf 117660227125306))) (node (node (lf 1302673) (lf 103915996881045) (lf 8120901719) (lf 3211535)) (node (lf 3246879172297385738248) (lf 139100906021037) (lf 123710025195735) (lf 16912449541)) (node (lf 53330676293657) (lf 1613893) (lf 57731273269289) (lf 17046683665)) (node (lf 128104447402149) (lf 129207314768067) (lf 1153052362061512880) (lf 117661166649416)))) (node (node (node (node (lf 873787397950718084) (lf 136354072559706) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 6375989319) (lf 2072701)) (node (lf 1543675923) (lf 66524279136297) (lf 136903761928345) (lf 3195211)) (node (lf 120409073901723) (lf 106115691405495) (lf 53332690051153) (lf 14630838362)) (node (lf 55528088969251) (lf 127007083520195) (lf 130857655943338) (lf 128654135607336))) (node (node (node (lf 1237127) (lf 138553901154406) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 12396576851988690042896) (lf 140754602934462)) (node (lf 810733705035423876) (lf 106115288604825) (lf 6510321755) (lf 1105925)) (node (lf 12684894365) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 11274616849)) (node (lf 56628540153895) (lf 3837319124235667931144) (lf 16040943847) (lf 102266795671606))) (node (node (lf 1417361) (lf 35737416605737) (lf 51682952798230) (lf 3195139)) (node (lf 118208171532435) (lf 35738222026797) (lf 1135030266232406172) (lf 14362386518)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 57181517430822) (lf 15033171985)) (node (lf 1384489) (lf 8560226109437932765320) (lf 17248936169) (lf 126456320278586))) (node (node (lf 1433735) (lf 1499191) (lf 53332287348761) (lf 3326223)) (node (lf 119307280507029) (lf 139101174472885) (lf 123710025162959) (lf 1187847)) (node (lf 106113677910169) (lf 6778626117) (lf 128108608659625) (lf 100065759117336)) (node (lf 128104447385737) (lf 630859) (lf 2039989) (lf 128656283091016)))) (node (node (node (node (lf 303109) (lf 126458870415456) (lf 303109) (lf 303109)) (lf 368677) (lf 14027448519) (lf 17249050813)) (node (lf 10403111059) (lf 66524816023577) (lf 1117015867454455960) (lf 3342673)) (node (lf 981886983952629915) (lf 106115691372719) (lf 436900847076180000) (lf 15435874311)) (node (lf 99517145063587) (lf 118211393151171) (lf 7181475917) (lf 12483723322))) (node (node (node (lf 79791760533807327459983364) (lf 139653681234026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702695) (lf 15101206735) (lf 17249067261)) (node (lf 47830836387863) (lf 1531963) (lf 6241869853) (lf 1089553)) (node (lf 14832607389) (lf 9371810785588483047582) (lf 9445746396616225063072) (lf 12214255633)) (node (lf 100616656707747) (lf 128106595147973) (lf 17114718439) (lf 123157516910646))) (node (node (lf 1417373) (lf 11879702697) (lf 122060287959238) (lf 3178761)) (node (lf 7895918115861830975622) (lf 11658900734477227884572) (lf 69825498701911) (lf 15301640197)) (node (lf 14966841503) (lf 9445602264933327044768) (lf 1071984270166769830) (lf 15435874321)) (node (lf 57727649128487) (lf 12175328519692063703115) (lf 17248886993) (lf 139650460008506))) (node (node (lf 1695919) (lf 279253966913847318) (lf 6510288969) (lf 3211543)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 140202833862815) (lf 11275395112)) (node (lf 123705863938201) (lf 918844288368394372) (lf 128108608430249) (lf 117657945423896)) (node (lf 8560118009301034123400) (lf 761933) (lf 138555109966004) (lf 119861129461846))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2449048e78c061dc202cc05912221dc202cc0590c7e240447348e98172119a02cc76d00b2144c32286330b7223a202cc05500b2135a491c3750769248647d8592923f0adc1ab48998c7e226248ec093012216742f585b70ec9246e322877090db09ec43682788ce319c403649198716116226ac8ef00aa016426a48c98126024446449178c9a17b247cc013023223e247fc8ff0ec9242e245890a922b175c2c9488f911e01b2289c5130e79244e06a82ad0205144e2fd8512921f035408145138a26016402a84d709de1352289c07300de243c3b885110a261334488c6030ed9243e02c805511de135c27984d4921b028c225490b82de147a484c5f70e79241e2378456920b02e422b49038182115a480c093012223fe2dc85ec91fb0dd422448fb8b52154a0b3c1670a4523e61f984b291ef16ac2aa48f585460d82479c1b70aad23c62d485ea8caf1ad432b46658cca01b2473c8e711df17ec39e48ed8ec216fc2f646638cc6014a32ac093012217c2329c6550ca523ae1c5845491cf1d94473876c91d31d94473c59d0ebb1d742fe873c86030da4201838485ff0c0402f82fe85f70aac0e381fe85f30bec17c48e58b86072c2ae48d1874a2342471c40b0709238623083c108cd21ce269887291bf0c9431dc5c70c752376191863691b70adc0c1810291b315ec2ae48d7833e23560de81fc91a706fc14448d18b82156a176c5b905d9233e1c58552919b1334310489d8562227233bc6a70cbb01b432e86768dd71bac44648cb823212ca445c11905a51bae44586ea919315942f848c78646227a462c317050d230e0e3855c91830cb416648bf8ba618ca45ec39d0ab522ee0e388969173092c04048b789de118245ac4450b1217c2375c4870dd522ce12482d29163057c19f824705a122be0af833e915b13e431b46838d6a1a0a1a8c28706a20b32455c26906bd22a628088a787da12ca452c5bf0c69228e0e3828891430c74430489f85460a1a44ec26906c1226e1f784b2913316fc31942f985f2019244bc2a505110086010801f0a892256281846691270e3c22a841b0aa522461c48454911f19c4349c6b10d252236010801d0899222e2fb86c891130dd42a2487b885a21ea43ec2130b3521ee127808085db190c31942c385862084302860b104a209c176888705862084308880f0c16209c38c875910f60cbc1768605104a21be31f86348c3f06dc2aa42ed85862084305882705da18c438c87590c22203c43d824910de0b2a176c2ed0586208430588270c22203c3ac87190c3e220443e461f85da0b0c4108611101e187c440c429095521be161886f1041187e16188210c16209c30288250c6e187c16188210c22203c3ac871905960b34124811701010b3e10182ce90fb0cc4197808085db0b0c4108605104a184440784d10eb21b74269806505de1c6443e82cb059a080c08b82ec90fb0b0c4108611101e1d6430588270e320cc4197808110f61814412860b104e21c62e2888690db0314061885690b70b2425942ed90b60202161c2ed0586209a337c3310a1a18f2176c87d104a19bc43682110426082c3ac87190dba1834438880f07de0fb41f380170102019408c84d311090b0e43e882505da0b0c43e882510da19bc2c882110eb21c6444083310102109c443c63f0c652206436866f04161d6436e840500ca04cc166487d8cde21b4108821304161d6438c86dd0c06181c413880f07de0fb41f38017010201944408119066204fc16642c391022094436866f0422084c3ac87190dba0b0c43e863f104e183440783ef07da005c0408119110b0b34441c15f095d2206337886d0422084c3ac87190dba180c3038827101e0fbc43d801710ff046425742c390da19bc2c8821110fe209431082c310e218d4413487f8eb21c643018607104e203c43d863290fb21b4337859104221d6438c82c310e2209c30f863d104a21ec303880e90ef030413d4875836e09e2337c86d0422082c3ac87190dba19bc43a88270c061834412880f022e044404080650b26134421784aa90eb16e42c9466f8e321d6443b88750966203c3068827059a0cc4337859290eb21dc4368211041621d4407860d104e164c31882cc90eb1d6438c86dd096221ec4138603104a21d4269806490ef21b410887590e320b1c43b882705da2094303880f096621ee2848507010121e631f85b90c6921de43682c704161d6436e86030c1a209440782f100ca21d626884b090e71344032486d8e321d64439882710da19bc2ca486d90e6209c436833105a521ce436859905a221c6301882505e221c2436c7590e3221cc098886d022e1654337882710e21662436c86d10e70b2c2ca81570eb21c64127808108521662436c80f0c0e21b2438c7590dba180c3068825101e0bbc1f380648cdf17442e780808ccb19bc32cc0530cb21992437c60510db2094176c2ed0f51194e329800290d70fbc2cc48698006014c32986b30cc5219e33686b30d3521961f688638a0e12aa430c2e10599217e1c9885d87d20db242dc60b0c22209c407850710b610a425984ab0592187431b485b8c6618f430e8859859212ba42bc1b903762156001806d0cae1ad433748538cde01b2428c3690b25213e427880109121fba427c47508f21fca426c79d10970a543d04847908e2126240846f1001211e404846b1045) (ReplayFast.packedGroup 6 0x174c31e423784f608dc13e49ed801a003c01b448d8b6e157223dc48d08f620224f5c08b010a0eec3a549e984ce17b2466c64b1199279e05c890693cb11bc22a453f877e0d9c1c044fb89f613dc4d34059811e024c02c853a8a27279404780930a2614fa489c1830922244a4f2c08f012614f24f1c033005e11624f0c0530d3d277e24889a093bb05bc1a349db892626824ecc1b30aa9275e1b4840307010ed61c583b4818f05b4094851e812f025c06349d193a212aa4eac2270b29274e01e83b693a3056425849cf87fe14724e6c08b010e14924e5c5a50cb11cf62008446828b0b640b78344820f1cf4005800f001a1ada04cc1450132041a4e4c14b09ba214a4e3c5690a89271600686a49387003437449c1812e115a4dfc41908a90dc6336837110a526f630787b493770ddc3324657890219b442986a9089611241bb83730cc6029c32b49b986ea0eda4dbc57b117926d605480a506e3198c1b88656936719b442986710006198c35483709363064410a49af8036079211ac2350472078a4d6c5f90eb50dc61b88448935708242ca49a982d20d124d3c00f001600e24d2c4271255268e2db855a8d5313142608658886b130421a45a78b4e014c35443b38ebe1c7c33243b187660ec428e49a181aa11824cfc1b50366215221ac4350a39267606a8286933710cc28e49998cf6199a4cbc3ff0cc5265604580870a451d563aa800f0016003434b499389820ddc22449918f4e136c3d2498f8f420a743c6498d8f1a0a5c3ce442b840a165a210c42108560f6a4c5c30905b20d0a1e4c3c9079a17aa3c7c6ad0b3a1b023b9c7730f1e0a843bb477385320a5c3b947c18f8616743e0498982b204724c3c2a1007a07a24c2c8310ae61e6a4c1c249049a064a0e5c1cb0ac526062ce883a92ff084c2ca4939884e164a46fc57b0ab51e0e30486050fb11cc601d803708c51cb621583ac8e53181c30288148e4b056408d4721907e167441847178c12180c3ef47138e2e1c4a046c15d01c1011604680448e3b1e0406087bc8e2f1c5c400847d0f051c6630386090fa1088e11185948e2f11d4245877e8e27208c40484770f0d1c3e3d487a508ea1ec2385c06102351c2601d80390ac51c1625185928e070fbc1b6429b82de0a6c1a4429186120a4443a446d88da23aa37fc5670041005e36b80168dfb1b4c38546fb8d9a1c12378c6f10e1d1be636e87088dd31bb438146db8dea1bfa360c6e90df91aee36a86fa8d6f1b2c37c46b58d8a1ada358c6e50d691ab637086b08d4b1b1c35646a18da21a9234bc6db0d41020636080808d2b1b0434b46918d7e1a5201ac023006900ae35c802a808f006434840458046011a021c023008500b6011804480370214016801a81031aec040400f801e0202006c00d0101002e0058080802f1c4c00b470b8e16005a382c705002d1c3e39680168e131c6400b47038e52005a37fc731002d1bf639280168df71c3c00b46f98e06005a35bc6fd002d1ad639080168d631c7400b46ad8dfe005a352c709002d1a8638b80168d2f1bec00b46958df2005a03bc077002d01d603a8016807700ec00b40398072005a01ac035002d00ae01580168d231adc00b407980f2005a01bc037002d014e348805280db1a9403646698d5a19a232dc6ad0cb51a26356869480071ac4001467b8d6219ea330c6b10cc119e635a86a08ceb1ad434b46738d6a1a22335c6b50cf101b633a806c8cd319cc03640538cd6014a333c66700a5196e33480528007196c00148c9853221da42bc03110ad0d461968350855b0ab449c43918c7e232212cc64711bd031e01780c68337022412c4171810e05c200fc01f0335032601780c8807f00cc1c8401b803600fa21cc08b087110de04584368157007405548e38052238a1d6c03b07590e9e01d83a6875700ec1d543a980760ea21c1c0290705011e01a8046888f024c22340b5804a02d2135c09104d5061604781848313023c0c44043806a010a0c5c08f0315011601a804490f700ec43d40dd806e037206fc03701bd074e01c81d2839f00e40e740e1806e03821bfc02906fd02de01280b6835b009c0d64187811e061a0eac03903a9074601c81d0870b00a41c2438180520e021c3c029070d06ae01381aa834f009c0d341a9804e06a24a9c02512a524ae201892a860300a4180497d833e068c10b497b88fa240a4bcc13f09ae25de031830492eb0104081497387da12aa4b8c3ed0b3125be29d8535030612724b6c3ed0b25172e1f685cb0b2525ae02083da92d301040824967822e0b324b2c12d06b5258e101825092c30564166495f84160b2a336c66d00d925761f1859292b716a426c86388aa3154413c4959847608e413c46578cae000a119c233046209e24abc2110595255616a82ca92a7027409780b492a3010407e494f83220b2a4a6c5a90c79252e21b886790ce01b24a4c2130595251e281863c928b0e2421983d4928709a42f44941888217aa19dc2450b290ce619d807b067124fe21685ea85fb018403182fc927b11ac224493b8ace155a49cc32101a20a1a49bc30904f122e601c88b8926b171c19786349267097c2e385ee926311fc47e492f848217a2496c2410bd91ace39480808cdb1acc336492b86d20fca494c4db08a91aae35986aa924f0cb4146492584261662490c3ef0b25016647780589203)) (q (ReplayFast.packedGroup 6 0x215433c80a508961134076837702d6272c26440818d7e1ae400c8080817b00f436b8a150dc2002400380050d4a15a444986bf0d72006422c893b0aa602fc05e81b5133e214c1b983650cea0fdc2c783de81cf2854370844d06e615a435f86b9003203bc07980bf017a05ac4cf81e503ce066412a80ea80b715a41c5837513a500f65178a01007a000c2a7832d0a06039a01ec6d10c1e1bd421c81590da61b445128009000e001401280030d4a280436582a70d6a285437085690a9e016c281894d140a1b7424786d5007a262414080db0c6e046c29784ae940b05bc1a2830701cf039c502863c929b000c281845f08c20e24140894d0aa528963658009000e001416c88b2941b001c00280090d6d28060028009000e1adc0028009000e1a5c2fd86070de1039e001800700f6036c07343b781b60a32040c0bf017a215202ec1d1049a0cea012c3b70049009e21983d6804b0204003800500121adc02e805b004a009c13a85fb06050ed650a86e10866111436a8375076902065108080939f10fc2f340818102273c37a4081800a001c00486f1142a1b840408002939f002400280071459265e30c84488d9b130c49e468b817203b233dc32d0d41199e31f86368c37130c224451b87da113e2dd859288732854370828f0006017402d80250012001c002802708721b2c2fd82750de20c0c30186f501030cb40404439851e0ede0128009000e001401386cb0bf609d437882e114490dc625582dd885e164a16dc5cf0a0e18f2118c32d03bf18f42eb863683630cb431e412584960742073c1d1051902ee32383230c69000e36582dd0012001c002844f0d9a077c36581590da6008c013861b06860d1412981250d7610e436b80030b1208c410081af056a0b6a001c1590da6077c2278009000e001407384690c360d1409286bb08721b5c05d8343043a1afc35c80190d4a09541db83710d8a125436e8169000619c433384dd07f6273a001c009000e00140ec86e90d9a039c23481df02b21b4c227861b068a0d0c10e81250d7602ec21c86d70d4a09541db83710ae61ae400c86610cf6006c055844d0a860dcc0f281b100050dc622786cd0012001c00281d90dd2039c23481df02b21b4c35f86b9003203040b2897b04fe116420b81b10cda265c1b8443981ce05643698009000e0014249848f0d6a05bc36e40bb889e1b340048007000a039c0ef827b0176030c3628493002d0ede073846903be113c0ac81270da508c601180270b1207ea092c1df089e1b3413c86bf14020ffc00c81df02b21b4c2278009000e00140ec86e901ce11a430d8343043a0d1409286590d3a1a2c2b88231033607741ba83bb076e146c20884389403039c23488fc8c37001400380090d9617ec30d86f0933305bc48584138a4a104c21b48b38bf61bc2227c6cb05ba056436986cd061e1bd40048007000a1b2c18486a10bf61bc4183808085bb17f437042db8d6a030413f40818012001c002859d0c0e1b0434b85b90c7a1424283808114660844254859681cf001400480070d9a056436980e7061e1bd418386cb0bf617f437882db0c7a16e43c742db8012001c00286cb0bee1ba416d86dd0bf61bc426181590da61b34073830f0dea016c012802309b227fc48586c50c0e03fc34b850301190b6e0ac86d30d9a039c18786f50c8a039c36681590da60c3c45986f481cf039c0efc6cb02b21b4c3668295144d03ae35f86b90032155c2aa841910a619641bb83ff089203ac22741d98bee1b2a073c6cb144e1b3413d80b90d960564369805b004a008c0048007000a17ec2fe86f10dc2039c36e84c3090216940ec801708c213644ff890b141907660ac86d30d9a1afc00c80c10186049c49e844b06ee266405540e78d9617f43708005000e00242fd86f10d9a09ec05c827902b21b4c35f86b9004a006401380e7068a0d1c16a82dd05b6077c13a86070d2e22dc36b80c101861b1415a86a503620764500854481cf02e401280230012001c002816301ce03fc35a80c101c6005c51c88b70d2d28e625e844a946f15f42ae4a3584220b4a248c49108c122ce0ac86d30d9a016c0048007000a0c1c18486370c6a1a8427e84ff09e622ca519c211065e0b4a363c6450c65077e12981af0046009c2b281df03f61b1a4dcc3750da9262627788b708ce123c1c489b90da922ce4c488b3010128c62e182450ab905660ac8a2f8dea001400380090d9617ec516c6030de128ae08b84ae9453196c3474a278bee1bb20acca2102b20c74002800700121bc4512c6090da105660ac8a238c8e18d2510c009000e001450fc5fb0d6d2876062845682b328143658009000e001419386470c6e14240ac869710c218543684a19822e28642594a1b8a1212aa50cc59105a5285e3238636942b002400380050bfa1ada509c46f089504ae3208632824f049c1a281250246112a093c12b024e112a508c49308c10a2e0e1831f0515283e108859481cf058c05c8025004611a40738a0d81fe1b12505c30f04f1282627e8870940f13644834a058b8e17140404a0388e2240a500c37706e621a2293c46b1205062e0c581850a4e054431b49ff82a6061a2b7c56f0aad21561c6838f10a927f61b383ac93f703043c549f9859a089c16949f78c1227d616187d293e71d64006800b0df127c625784b3027e101403249ef8a16) (ReplayFast.packedGroup 6 0x63c0d3401991de006202aca2905bd0066329876908721dc4323874900320a7425d87388033006439a82f90ca61db404885d70b3a1d942ca8915072201c4037807309761ce4303860901261d543a2857b07de084c3b080550d2a02bc05080cd0e82020c47944bb8eda02442c480938eda1d343b486190551024621c8771012602442ce84e70bd50e463b484390ee215942b3839109761d82329c8ef0ca5020e1c481b70aaa106421c87710dee020c038806f0d7a01cc30383b504fa1d543a880b91129194e3b684fb887213ec3b8448389520b32054c5b90c8e0c7431a401991de10e43b8876d0032190c27d401980321d64261848308721dc404186bd0ed216942d184fb0c8e1d2405486590d3a23f44cc40a98152112a314c5bf11b1144e32984c50cc5049605c88a281bf037c09243fb87fe0fec29244ed831a069a02bc5690c3d0156037805500ae0044109811a80af01c402b86950232085226ac36b0751023e2f9876c80b31aac331401991de1db44738645012602444768093012217b400c8513092a1d3402c838b0caa159447d4019921223bc3b686c708721dc427684d90126023c29d84d50c521d04362873508e2128428a876905320062276c4390ee21b1c362873508e223bc3b689030e8213b4314c637065a18a2276c4390ee223bc3b6807100de01cc27986070ea90be6039807100de041a11bc65d0d4e13b20a5c41b137d006637b80830182240c11b88770032052c33b82f88d8b1b14363c8ef0eda180c48d46c591de1db402c88e68d7f0fbc25546b98bf6041a34bc571111119ee10e834283eb0a340fa82868cf3046416846298c121d122c7c1230a9f278421b454388f223aa297c119096113ee04980910b3a23fa273c5b90ec901663a884f900b1131e2378458897f0e244d144bb923a1db221cc8ef1221105e1ed89fd07b90fde18b83f7025e21821fbc5fd00be0c5c1518275050a0b2c1668191025a069c0f58356876b09f406180c104f2051c2aa838b12b2215433681970cbe26ba17cc62909d90aa624288fc824b0a24092828684af0ba4175806484ab0cbc2e8863c847715f40e2855c846b0c9c31b41fb8baa0c9431a41e58e820034005800f0df507763f587dd126e1f1a0edc735001a003c00586b483b305b4262851e8007000c4f8416b800613ea0b2c00313d9056600189a680ef000c03b4075800601d201bc003006d01e600180788073000c01c40ef80061cc201dc003007503ae001870881d3000c17c40e7800621ca032c00300c9039620183f0804b094c0fd40098262046a003c2250429001600280070011006622c841708ad00264cf885303c6087432c4007836a08d42aa40058332065c434400380060024003800500321b2c01282a9054e1ba424386b48033000c0048007000a009400c80eb0d8902fe2e68a0e8103172431a40199442002400380050de2285437080190a86265a00cc0190dca002400380050de2009400186cb08720aa43748a150dc20a9435285730b3a1b042db808104a615144dc802500061b2c15186d300321b942bd85eb0866111436e816f017b130c2924081942a1b842b98009000e00144c381e30d7606bc46c405b8b6e164a01ec15501bd006601280030012001c0028019054a1ada014c38b1251008e1d48466803300f436b8009000e001435281590da6285437080290046006436e81d901de1ad424d816f00b61aec0408455128a148a040c009000a001c50a86e10d4a00f436b81d90dd203bc35a805b0d76006424d86dd0052008c26c84df09b61bd405e838907aa0f642ef85d90c6500660048007000a020434b8a150dc200f436b8009000e0014352856902b21b4c0128439000603bc35a80e5032e1b2c15486e9112602fc073893b0aaa059450a86e10ad21afc35c8019014a215412a823b03ce03a41a340e7942a1b840cb81990d7e1ae400c81b503b6214c33680e7015226d425d865881cb00240028007004a000c07286ed05521ada072ca150dc2002400380050d4a271c1b983770ad203bc35a803d0dae0564369802508721afc35c80190c020af444980bf02d615540f080e5046a112c42984bf0cb105ae01e86d7142a1b8405f8009000e0014352856911261afc35c8019133e02940b2ca39116502fe05f816481cb02a40f281e301ca07740b2c4e708ad03be0048007000a00940758002810300240038005004a000c04080eb854e1ada040c03d0dae285437084a10a2a002400380050d4a15a40ac86d3004a10e400186b5141a0aa43748893017a03bc2aa85a901d602fc0b28081032e07940f180e504a6077422584c7076a17b432586f082cb16a42d886f501db13cc36340eb942a1b8421c81590da6002400380050d4a15a40128003141a0aa4374851509421ad407781e1007a1b5c2aa85a9017a224c22b84d902ca03b40b580eb0b621b1c37a41e184ae06640f140ed807a1b5c50a86e10012001c00286a50ad2056436984390d7e1ae400c80ed01e202a405281dd068e078c11d819710a9077650a86e10d7e1ae400c825704aa07844dd854482cb13640018009000e00140b284eb02961bd41a2863d144a19ea077c0bd007a1b5c50a86e10012001c00286a50ad2224c0ac86d3087206d40d9808108ae03bc0b2814b01e207741a340ef836a06cc0408a150dc21afc35c801910a6))) (q (q (ReplayFast.packedGroup 6 0x16ec2de86d293c30de41eb840106d91d160cf874493bb136c23a845493a7172431e49cb8ab6158c2bb81ce938f068c13a49c58a1a27123e0c7c10f8d271628580929387033415e43b7839a0a341db845d039526fe199817090df171c437495f83860a320fcc25d03f11dc62df8a36876f0edc146877112be26fc01b43b7866a0eda4e0c5770ac1170e2b185c10b8600324dfc3a30ac526ee18b82cc937303a431049b58016003c36d49b1885e057c127800c935f0c840ac82a3063e1b4c14449a78b82170c369499f8b3a20a24ccc3ef1171265e1d183a5001600ea4c4c00f0016003400b49878b9e18f20c4c2a5031125863fa87fb0b3a1fda4afc5d30baa1b4a4a6c27501fa04dc0c34945808a040407e85330931215627a885492730c9c31a4929926a18d42e286d285eb178411642f385ea0bcc03247b9895e12ac08883e700c91dee177895e8eef1ee43bd82950eed1ee614f82990f711b8625b86e0841f083c0064923869a18c429d491d8bbe14e248dc2e505c6019248cc2f105de0192488c59d101519ee110867a921f16ec2de800a803320bc2b9879880070064001416b803205aa0b2c01902c9003600c800c80170064005400f8032003a074c01901d1039e00c80e680870064021402d803200b243dc01910f5019600c806492130bb43d885fd105923fe00c82cb059a082c08880648abf0064049800b001e003401d855e91f716fc314855b07360562456c2af121d1ace23c89188d0f0abc4ce466b8c8a22b22a7c019001e270a12bc0190a0e142435941718c6a135414641238032095a071c4750896147c4e0812301c605c4055866b0d0d031e28e80c70a9d23be22f846709260372476c019001e2712473c15f12c123860098011070a018c0d548d991b22114303881a91b3180c3068818917316642c98249042922ce00c800d0016003c35048a386120a544364883848e08522b7c1b70add21ce212836b07e121a600a83eb042d215600c83e700ca133c08584ae8ee3036414647358baa18f236bc1550dad113e003844f0d4e1ed430687a707da1d62227c0070d4e1ed4305844f0f5d001e35387b50dda0bb43d880070f4617e43d582a90e6a1a9c3da84b5096e21543d347358e6a1e9c3d486a70f6a1dc4266885590962154083484b82be1bda3b8c6a70dda1ed239ac6a70d9318343da454d890a15c44914007800e1e943b8854d0f521a9c3da860d0f4e212c3648157020e091c35387350f691b2636484ae90971a9c3da860d0f4e133437646c98d4e1ed442586c88ee315343d486a70f6a18343d3824f0c06041c36487b302ae1334257475d82220b422a6c6a70f6a0c1c30687a709be18b4301860f0c1616a43d9879f0f5e15342ca82470592220c083454d8032039c1dec20b0b29001e3b8886909261dd43b8848f05da1ec435387b5020e057c0ad846711c20e241ce83bd078a1eb400385a90c061ecc2a985f90ace1eaa003c6a70f6a182c3d782ed0f621d743d488730bf215342ca8007063619442f34873860e0bb42ff85e70bd6193412989dd0f411dc6434810702be1dc2434c6a70f6a2156127884b848e1cd630587348ee3056c23046ab89ee1aaa273c58909cd1d7614f82990f420c843ce46f782ae12ba364c15f0ded1a9e35386c90a0e1e9c3ae87658c221eba3aec6a70d92109c384c6310b251b26353863102be041c12387350d4e057c083832f0c261e7a353c2ed0f621c2442a876d0f3a1d74425888705da1ec43b887ad0e1217e43d5856710aa1db43ce83070e761b2438085a9049e154c083838902b61d9423387a511261a9a42ac8710e111d96234846f0ec91dc644c87088edb0cd419981068e63060c29e47098f661c242dc87708e131ecc39883310e111cc63d98731020e1ecc3b687718c0a1eba3b6c59307da181c3d347698b8a18ca3b2c45f0f491d8612d85ec8ebb0c9c19281068eb3182c3d7474988ae1e9239ec0d700e91bd60ad80a08beb107439e42ed8bee17d43d7874905da1bd43da4751819601d23a4c5f70e9217cc3d985f50f5e16e43a0474d937a1e7a3a4c5f70be61ecc3a487408a5714ac2f647498c8618d40af85f70bea1ebc2c98595084e091c0834745838207f23a0c6030f691ce6307879e8e6b16543d74731865e1c26304879e8def13c408345ab8b56015a37ac5f30ddb180c3d945f58bee17cc3d985f50b3a1eaa372c59d0f5d1b8e20283f28dc311ac26d851c8dbb017c26b46d7813e046a329c0190c6e194c31946d58f421e743ba879f05260c240a246d38032002c0b246d1898612f440746cb860212cc25581330816135a0c4c1c3050904d60c38189026a010408046c7848e1652362c5d10c691af623588ea8d570e6422f46a7871a21b234ac019001a003c00586f08cef0eb432ac3d907b6101c1c2465382b621ea27dc0410401139e02081fe89ab0934049c019012511fe019885487671b8c1d9443588fe10d225dc42f127108ee2e1823a855717242b1428b85560a2a21cc24513610e4621284d4800f063c003431580320034005800f0d610be600c800d0016003c37e403d813e00f2075c0190016003c00680ea82b3006445c4093801a0562048c4810c35023e15183230509020e18a827880e703541538288803300643ae40718026046a00cc01900e213ec0474071803210e4321877080df) (ReplayFast.packedGroup 6 0x27cc30d869494cf0724146410f80be043c03b8214948326543ab4a3f89862002094c44d025211221a5c34b0f8b202451f87c486970d2c307880d0f9225ec3c5434b86961eda04dc09b006d28fe5018786946f130c40f42498b2609242cc48e38c1e1f523bfc5d1070308142ca420f8c7a12ac214892a812b083c2ca405791c6025402b8a6b0b1201840318403070212c439280111171015e04a8071147e15ec02b830113a11df64e883e700f6042c257815d09ea02843be8a368217042c08a877d00c9015e3bf85a90b7a243c2dd84d513da003447683150d5a0a3402b81e493870a3414289c3006d28fe4eb805b0b151dfe18085928efb26ac03a470b901620dc47587fa812b025417e45138bf626f21dfc77f08f21df21c0c9d70702102c25543398fba0c2c3f5409580e2025447181df10de0c042848507067102561c183cd07961c2c04a83bf14d2162403885130c8e077c31785c7143709842f6462f8a0e142431749178016046a385c4f30c8a238c29a45138daa065c1b7870a832f1f7442087990f8e1fac14b83091259025603881df0a12141c04a886f01261b4c146409580e21b542b283830b120f341df8a6906de238c1c28301143612ac258806107ea13cc08d86d7012a0a340d7870b105e1bbc395876b104a20dc42087991016290449d84bb0332065c1c685128e171c2c2ce882d1006288425d470b9076024604888208dab15ec1c1461d8daa1ea2038c54700e1037e26c84b280e3037c038840b067f161c1c3433d89e210c206fc54701bd0af6123824104590a061978507001d037e5338369067a01c453880e701be03be105859881bf29c419e807101ce0bbc26984cd08160e1c2c4857b079e0f342568a6706ce0da400a836f0c3a037c18c8917001e17ec21781a909660b2438540df85de29bc2b28a3f01de0cfc00a80130656061c2fd80b505020af406f4a3f848e09041168195147e15145304a71867a299c1b48367095a29bc53884b3059221ac527470b85ea08b438585db14e710c40074a71867a299c1b48367095a29bc0af8a4f0d8e21442dd800e94df0cbc198800f0a0e29b62e2843094d716142c483808c3b057c30e40ef81de0cfc0ad815f08c903be195845f0a0200340774a698a06117a533c07114bb151c4714a5982b61b4a19ec54706791c2625187088c63004c1f7863094a7133c0324a51908e1122512c48708de1dfa25dc46f08910cf619e8071144a128c375815f11c612ec0074971841225c4006492d8f8e20dc43a87988f1f18243ea470b849e24b2317c695001e0034005878e8c3b01f40ab892b09650cf60388301095a238c009870b0f0612cc317815f01ce1874007833d085e245e13389168c3b093c120861d0bd9289603888e30602004c318c70b096518be0af862f0c62141c496800e8e1704cc0ab811a80e3151c38580710602166416484b08e17151c385497392e6002a385c07106022964375837106020ce2375c24f0b2501c62a38070835b21fc0d684aa8d87002c213852e8a971bac361434b8f9e25ec3bc428181fe0a0408241ad92560da403c40ef8a02003c00580ee825f0d9c1d3409d8796101c2234071944a06b40388a4f06022964431812e80e301c41978a25149d01c61808a59095a01c43c1854b067a294404e84ab085e193448b834b0c41152e1808a5910c60ce604e84b0825f003c005878f0d290276007800b0e160e12038c4ad049e0904097891700f60c040d684b1025e12ac03883390a960f34120824f00fe12b41bf809c85fb0bf4307860b0fb10bf63ef8613107d027604e85ed0b12192c288846305021b5c02f8131034e09d4227407180f60c9431786210bf60bf40988071070904be1808a530955027604e812e8f071e0c3ee86131079294e120824f095a17b43178a5c947b12143fb454b87060e1c009870a895b0f2c203838686ff0efc1b38382835b28f400a8a53035a152c533800d022e057c256892b07ce160c1bf4a6784962996106819294c70cbc198800c835b294c51e8015070a0c041c180630956057c006832f041a056453185fb032616240d64a63924a293a530c60b1055293e5148a4e94a7151c5294a5f8e2e183c3ee46c7849e1b1a529c015070a0c040308a5294bb1c5c527ca4f1089296e32785ec94a7294c52cc15f02ae12b2529c01114a5295e19a8333001904be097811a94ab213c3fc880908e6208a51ec547147a01f41808011002a0e140308a53823612c2528c3010961293e301860b1079293641d882d149716744204a498c8a14d251ec015147a291e2c38581070528f62a38a3c948b211430d8826947b00541b78565070a0c041c18063080e15ec2c48a3c94871c844224a3d924a01fc25884ab059213c4283842f147a064c0ca81ad0bf628a4520c545105d28fe2a28830947b074c18b8a25146d28ee2ce882c946f09ac32885ec945f211440584df1049289e5138802945b207c26f880491ef211441e88f7106d28a63018605107d289e26f881c944b17ec2274a218986207250ac54707090bc61788064941b180c34a4a0580ca1d761f3859282ab048c3ae409f82aa027c07047318c9e1cc2500c5670aa927f6240846f104e13bc40649f1836a16b42aa49b5801a26d2447c2690afa07fa20cc5fb0f690ed60db855508320ed413e827912b200fc0a3888e93db)) (q (ReplayFast.packedGroup 6 0x12cc1e6813f0b03101426b454f822e27e429e4547879a14e229fc2e3129e25ba29ec003059914e629d83d10a7112b642f807888e311c42fe87b48907002c2a744718bfa1bb2218c00d001e002c4c484790d750fa61d4845e879f1b1c4ab43cd8996294a1c8c39108cd0e1e2de8a0e8047003c369802286970fa403c433f87d2003a180c0630db9096e2408482830f12cc2028123059a0b441238216823727a403240ff84560c12038c00f022e12ca004c5470012102c02b857b070d015e03885f30a8e0024205805700e2133429f8387079a117c1a540918bf606b2038c009081603fc2a3800908160e140098387079a12b418080570d9612cc267809100e2046c0a686450a7901c603880090816151c1c280570d9614fc04883010966045c19f86450c76003a048c0090816151c1c280570d96133c18084b300260e1c1e684ad0a7e12d41b780910236117c0a6853d122a0f3c526409188620024205854700ae1b2c1c383cd095a12d41b780910e6211c422440918012102c2a383870b1210c4180838500ae1b2c267806501de12cc08b8015079a12b429f84b500e20dbc521818702460b2c112809104b6175c29e81850b020a9c1424581949a298425d85aa830f061c23d44318012102c2a38057070e0f3429f845e812302440e84045808a29d21e7c47b0c1229ea1c1c383100d0cf62a784bb1311096e259811704b60cf44b1800e870712ec41d433d887e0cf212dc5e304b629ca19fc5c50c72177c21842fd807600dc23242cf844e166202bc0570012102c07fc581067d027630487d281230914317405781fe02740388009094a02440738057079e0e0c17e82ef059d0f3e0048091099a0d2e25a834a813b002404884cd01ce015c28385090c7e027400785c70ec10246004840b079e135c09f80ff094a01c40488503059a0bf2048c009079e03fc25a836f0a8e11ec0488804879f03fc2798a4e81ff015c00a80130012128c26c840b00e20dbc428886b05ba09241388383001e14240ae81530b0e22e402f80ff09ad0d2e1b78a5081ff22e402f85b70bf217ec1c380b5079a0f3c2c480ff03a20a341a54587908e142425a820b01ce2914301847b88f6210202bca5d0013015c1b480090955150e2ce882087071404282800e84e313c427a800e84a3130c410400980ae0da412880090b0e1604009838700c21c942584251801217cc004805706d20dfc4e88a4f0a0e0944007400980ae0da400484aa813f247429b400980ae0da4009809f04e212c44e8837f0012188431f82fc84e3015c1b4837f013e1e0a048c59d0121073641a87f908da202204fc05706d2027c4e88071039a141c437800e841f150c40641cd80ae0da404f85fb06fe06b204fc05706d212c4088837f0706140c27989d10a0e003c04e854709b20d9c038836f041e171c4ff86b50af615f40228563048a073404f880509320b2c2ff827101fe0244525859d10161f1c4bd87888d6b151c26c836f0aca211c4a681950d6a0de43858805130216741e546b580ca080c12d822d0c87048c2ff462f847e08b2241c4850fe50f2e3fb8833100e28f4475438380ae0da4527837f93a20dc4163c249001d0946321893480af291c02b41878dca1eaa02bc057030e0e0c1288a6b08060b1a128c38300e2015c0c38a6f0906151c36a837f0b160f2c1284483924a12a43dd4251858e100c48c848304a21ada241c2c709520b4c10582110b220194172813b0d6e1df43614383830e015c038894914de061c02b80710706188450a840312290e0e1c185b90906164a1c1c383080623fa1c1c52f15010b1e25882c70b310946284811914661b0a0c3c18706fe06b63ac87b4830f061c2a3805700e21e1c08b81ad0b12275c431800d0b8e08340de825f04a106b602b8787022e061c2a386d506fe01c42c583cb035a141c1c1886f00190e0e3c381110c5e0834165820f060a018c1c2420f8b8e191c50d41ad80e2083a0c3c057035a269429786c1030e182c36d418780ae151c03881ad134a14bc1bf84b1022201e403b8035006e274426c850309e6005c317863f0c4205c41738383016a1bec5018187079a1ad2537c4ab0806285236ac5470da925be10381928fcf193c4b746b581fe1ad23ddc21305a51e4e3f3859d0fd10dfe52e837f079a151c1c1437f8a8e0e0c2c380570bf629f4297836f0f261eec492837f149d240e0068a65130608fc2f641c9801a0724532437f8a8e01c402b8a7d0aca0dbc2fd852f0f260e0c3dd8925079e0dfc4318a7914d2003410682cb095625340ca8902929b1514402490385c2201426c800d108e29940e480e104e209b44a680910b3a1f1c40589030f110246048883a900b211c4178a2108911eee374807700f201d437c848114dd1e4e02b8a7d0bf614bc2a384ad14922a0c5248a4e8b5720143c988070b561eea541c92515031bc430186da94cb29940064a4989e6292253fc5b9140929f62a3830080af291c02b4a3f947e202a51bca37106d015e2a3805694f712ec3e747ef81a21b4a23dc4bb1015051e0a38852877f0efc23d847d0fdd186e41e861b10410246048883c944b1f7426187d286e30fb41b842dd87da0b72495c3ed09e212aa3c3c4af0962141c4954471944a2024238878694f3142403881de94ef16e431c49658262259253ac2b901f929c61c5856e94df) (q (ReplayFast.packedGroup 6 0x214c21b81690a41066630487da80ab180c4204051923623fa027c08701120d1a002c005033217ec3d64005800a11c414d858b075e159402780090616015436f875b00a2207430787d5036a087648c86210bae23fc28d8915079e1cc4425809507de1b0c35641b5890212d4224851d07f208a40da405180120c2c266864b088a04dc31084f509e203a402885bd121e09c400686ac80ab01542fd878c80ab0874004830b075e15940d984810042264c144805505e212d40da851d045316bc10cc4110aa506d625a80e70896147c28e82190b1d01560da87690902264c010860f0c2e0a740ec8055060e08a2185c3e70882134420642f18bf61e8432689b885470f9c220840c845317ec3cf88ff0ef60bc210ec565099a192c22285fb026e188406c84f509e203a402885a90b7a243c26a862d0aaa09c400688ed060e06dc4e186fa80a317b42ca823d045209aa027c4710d6a0144002804f05120c2c02784710536162c2b28a5f0c0606cc3f5848100ae087414b87c70f660c5c1708949059a0b2c08c8117042212b434a421d8e561bbc1d787b305c2087403183e70882103449284b5034e112c22480a306e609d415187c706270ed4479421d843a0fdc18388750f8d0c2e027800508e20a6c2c5856500ae0a240da876900420a741a083af0c0606cc3d9848103b2264c02a83130c4e0ce42a983e70882103425a851d0822252a144ca4102f712043ab40558c1e18b433d85af0c55013e238829b0b16111406c804f053a05ec27a84f10511013e14d84710b16111406c804f09ea13c402a8288843b0bcc10e88608513297c30187eb0d2a193c48d85bd04c20c64295835c8443180c3b540558682297c30186950f6608440918339059621d419487c6809f11c414d858b000a0154027817b888a036430187eb02f61eca10ec2cb02221df202ac44501b20c2c39d404f8682111406c804f0b4a087433d404f8aca183c1a081b50ed2008422280d90c061ecc19c862d10ea16bc3e3804f10161a4c483846f024e015432c83450286214a10ec3390f65001614d800509b217ec22789bd0f3e1dec0c241e982de122c1fd41e38bf61cea0d9c60f13e9001600281998c0620da06cc0090995001600280518c061e62027c48f116e036c4f680d8800b13a43a484d908e2162c00282970542180c51787c713b61e2200dc4370a4900162b281b50ed200841d782210c061dac3f5882509c6139424081b30cda013c0288199043a197c2a281e903c60dcc00d81af036e00143e387b3014a0a8c22582890a321a2a06cc45f08c20e641ca80d9012a0bf20d9c1b50ed2008426f84e309ca195c0d98670844315940da876900420ebc301876b104a138c11086250cf6276432b40bd8116021c3ab8481017913a6238858b088a1d2426c829b0aca015c37684cb0a7e180c0da817b0fd60ce414e84e882f7159432782f30a8e16a42ed85bb0b7a187c34a87c702f623d20dac1b50b62155219cc30706721e1e09188fe89d31da4010867b0f72202c27487868f731364247845f071218942a9478790161a4c275846f024e1992349c37707fe11ea29fc44506160a7415087470d261cca185c089010a15940f381b70e7e0c2c3a3864f05460bcc2a385db0b7614fa185c089010e0c2c1a34547888a193c4f480650302151a1fbc2f3062e0fdc165877d84160192265c3e709961032185c089010e0c1c18583490e860b541658949059a082c08c83cd0d7e1a423b4c0330062155a3a4c4d908e20a6c35a87310a261f52398c18504160bbc43586790d5a1b564a4851b070e0b440ab800c830b039c3dc4137899a192c22286210a7214d409b8495095e12ac0a683e701d2061235ac603105d1a4e24a87308cc30f9c20641b38d2606ca315c65900aa26a44294311844a01ba14dc7590bf6293a110c29d09ca138c315831113b2195c3388199043a088433081e90536006a32bc4e50cad06ce00081b3007e155a31dc2e70c4115be05c80f08a930e5401d453f935e0d621d5c4850f990ae614782b90ee50d2e0668036857302cc13a420d88ce0f1423041d38ed21fea0e4c3f30a5d02362c1858508e21b542a485fd011a0cbc196833103a61d84083834b0a0e21640c9408d801215940ef85070a120724046800d14ca24d4106894f0c8e0b4c0888304811b141c28183ab0a120ae40468647126a1b0c35a408d89e6140c52a850709b20c140308111027604dc16984b1042e0fcc1228013011a0a3405c8748811b136404680450f8a0f2c3d6863b0add0ae616582cd042e0464254836d00ed072627985030a0e0eac28484d900c627e4223811912a612a41b686b7040e064c29f81c9120606bc15c808d128a1f141e587ad0aae18ee302863a8ed3130c3f947618d8621fa1a5c34b001e079418a88ed0da61aec01d889514e2005a372c32f0662041a1a5c34b10c51b5623885490bfa1b541e686e50c8e25e422786dc8dcb0f3449a87250dca25e418e81df094a1424169800d042d1b9639286dd0662298c37247258a0e1da2372c935042e19e416886b7094a1da400746dd859a12940ef46d580c60c04279864503be18cc49a83310bb2171448188f90d6b003c35b463b8ff60e2c405456f8c0a20dc3cc87fb0ade1f1a317c5c50bd911c62fc84708b571b1c0af8482830f04640c3887e8b0f046443f89f9059a) (ReplayFast.packedGroup 6 0x164c109876107da0fbc37886f90d6200ac02386910dfa1ab401b803b0df612b42408895052a005c19e8373112621b2082c0050b720ef453f406f83f200142fd85b900de0c0432381050b2a164c25186390266220a09cc647113a09d41ad81a702670c9c04a4105863a18e4252886080df07e418084b5000a16e4037858b020a127c09985af00aa086409e813f0a3616542c983a9094629a409c819f04ea0a3c0ef8307028a12ec0b283750c49059629f87fa828b200440587cf028a1f8209cc88303bd04ce180821900c204cc09f88ff02aa28cc46083310426146c3848023001e076c18a800b03ca262406086b30d75041618082b502ca16bc10c813d027e04e413a819f03ee041407e8499019e00da0b2c2b5060208640308133027a04fc09c88ff07ee28cc19881f7020a03f428d87090932116c2ed816480df07e418080050b721624107818f04fa04f409f851b0b2a164c03784a304ea0aec0ef8a571105063e2c48301000a063c13e8061026604fc1fb88c1057509f61808a7f000908a624d83d4841f16240fc8301000a16e410785950b2629fc03784a3027a04fc13a81df051e0a9c18381970a8e18243c888750f6d08661808a7e841f16240fc8301031e00142dc83870a3616542c98a7f0426128c1f784a7027a04fc29e81b1081a0c1c19882b903ca1ac443a86a48413265437f85a51126031a0fcc00501db16e407641bd841606f443586da837b082c33c419d848a06440ea413788b20e3442b827c81c70c1c4aa40d9837a07e2029c0530d46132202bc22b079d01563bc86090f11001600287b50bf6001402a85890ffa11c441880571086209c24483751489015e00280550b121ff409b84d9108620e4277820e80ab001411480050f36211402a80d9104e04dc26c8471000a20c441c88430aca27f426180570b3a147c41f87b505c2239c07181190412025436d40e385c2239c1a084d913760b343e4830706320a5c0db89b504fe14040a180e31019036602a800508e2162c422813709e213d422289b504c20674390405588e2162c1d78005108a04dc4188839108615943f685a500aa209c26c86f30ede27f42d184c303b2147432c869d086e105410c4055908a13c427a89b50e4203643da812301b208441688155095201520c7c1a7031e0d1200dc6630cb219b434e8169003504de09b80050831081e10381a105e904de0028471106204dc17782f1108a167441f86bf10fe1b6c515809485e321142ce883f07f61ed40918405124a232c36d4137826e0bbe0028229908a18243ef413788e2001409b88450e4221fc35f86db04261b5209bc845148618243ef813707f60bbc04a82290db60fb446542ef822e0b34168815b04261b6c05084b3027a1602114c095136a1b6c1088678826f0f3409b820b0b7616f44da811705a104de10583fb135619e436d4131826e04c210ec247059906762de8a5a8263036403281310c4104de31082ef00be12bc36b82270d7e04dc28d8595075217642de84670a7614d448b8179093904c609884ae832b09c4032414d801e27ca02ac5bd08550086242809e800b01540028020813f0dd44f540218c1617ec3d7400580aa008400282290012065404f83e70cc214bc2ec82f0813f246447f851b0b550016002802100aa08a40ce81848043027c02a800508e2053401088e30012065410e806100c619842ec8a04832b039c25180ee8043163430b85890042183c367874307560ffc3e64021832a10c412d8a41086206cc2b280210b1a185c4c986570552222426285a68863192c06c83e9923218820cac4b501ce128c07783e8829b027c02a800508e2053439888e2829b15942c4858d0c2e053412d80211482183c0d981950f9a0dd434b8435086106562c4819487d3183c15487cc813f027c1858054833b09941fd82ef0339027e2388055000a027c1dfc5fb0f55027e26c85890aca0fa404f85650b120fa426c83bf029a28b2218c1290b4d0efe26c814d0aca16242d88657119e0e062fd87a4829b1624266864b01b2188428d8195095e04c403282270b2a17642de853b029a245a04fc469077e2954266864b01b2027c29a817f02f2176421f8065070210c21f4c4d907d2163430b8021032a183c3e6874307fd169e10f85a68b6317ec32b87690042106c2d887a909ca0dd434b89eb043e214c35488fc8caf17ec3d1419587f606141778265041606521f4c46904b6133449586bf07d1015602a8a4e8c4f022c042874f07160ee202ac62700a9036622180d88c4f163423880050b12180c377876b105e1fec24283ff86ea1a5c10f82a902520ffc2d3419d841619e40ce86e8840721fc03182e9034608b41038203095e12ac08b833f00f20fca096c12d095d18963c7882e812b146c04a800c8bb7033c24f845e8b5f00544cc40958b7a0252104c3ef12020db20cec19d041208b22a3c6090fad14fe30487cc822b045428d89168a57182435044e987ce2492265c3e7027a0192256c4c30df110362c386f500150fee1f7851b070e01c21fbc065024604f413a434582aa0ce61f3859882ab05540324317870e00320cac22d0cf206540ce86970d7509c608884ae836b147432c84110d3a06d2002c00504e20c2e2fd87b085e325fc49086e88537216c2cb416780a6196434f8853086e059a138c00500a908a630787da836b))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac3b588370fd61e643e3820d08f5014e02c8005022a13cc28a8007020a04c42fd8043002e15942508589040a12d402984691492178c22182030329014e10281290b3a1bbc3fd869300a504a63af86270e9501660028007022a13cc1188105026217ec02180170c46159441588330ec61c8c37387e9100e20f43e1846f052a168c44980590fee16240968797096a06dc1c1855706e60ed202cc46f0716233c1ba8557047216d409485a500b104560028007020a04c42fd80430aca04cc08a8589035207e4283850902e2076c26c859d14822444377872b106e1fac41287990d261f1c22b81d913e2168444980c50cc907e60d481150b12041409880070bf6076c00282310aca04cc02182bf0b3a2444377872b0ed620dc3f588250f321a4c3e3829d13e2168430f88930b5218e418381270c5506a608a83af0aca001408281330262010c00b81f909b217ec0d441f9822a16241d78565000a04140988043000e005c11885fb0429045600281050262010c00b80ed022a17ec0ed41158aca005c0028105008603b409885fb022905c6196892902e104c60028105000e07e40984209801a003c35641f98a12141c49a8106828f168432c4131800e041400281df065e0cc4392810680a70dd42d0812900a503b6415883310421fdc40383cb07160dd42a685170705010e281804301d9041600382bf002e00142b2863f0c8a041426c8503108e0a2409883af0b1206a430286ef0e5620dc41787eb104a202c349879903b2115c14e89f11126168432c81470c5506a64158833107a1fa44108807041e168c104844a8263159442383cb022a07e43fa4105800a18fc2eb8645000e005c2b281b102620ebc2c48105035208540ed80050b120ebc2eb81b10c7e15942ce86ef0e561dac41b87eb10161f1c3cc8295036e155c1c683b4842b20ac41987630e461b9c3f487970f86083c1c1820d852a0dcc18941a9836219bc4a3820d065e1b4c1cc88ef002221fc18081868263001400385d70c7e178432280170aca162c0d481050406085409881db022b081451f859d022a2092098c20f026108563378947095e12ac19782c900460f840aa4105820a0012107c251107906a6002863f0c8a005c25a825b035204c2102c59d0ff60dd423d41a98352076e302882e8353167447e87fa826320ac15487f6800f00140c580070b1206a428385090bf61e7c3d6878d0f42041c148886f06661e72021c043041a1c940ef85c714b1001e00281310316159407681a90a0e14240ed85fb000e18d20fcc82911d6200a0fbc7d70f9e23ac3e641db8b52171c18a800d0016003c4c488cf0d7506a60028131031617ec392800703bd063e19f83f281db140c021872503be171c07680228317005c3c1412d888a13cc29c8a49092a04b40c541398b8e0ccc31a413388d2211c53485030ca61182076c50302b6055c07684b28263005c002863f0f05045641b8481112620bc2cf876b0e561bbc3fd870b0716233c1ba85a109c2155c11c81290cc903b61068390813b0adc1af409592fe01da00bc09d01da162400285b9002e045409887250c6618d42848095026618842ca8227110504ce07384d104ca111c2f64131800a13cc2668130823716e4319410f87de0dfa00bc005002e041631f85fe813b03b42c48005022a21e431f85b9065e0cc4082809504b60272082c5b909e618ca076c017000a162c076810f0b72191c0588095023616bc3928635064a041208dc5b90c8e02c404a89e9087a18d4192800f0209043e054800481db005c00285b901da043c08a80e710f2165442580951105045600b85fe821f005c076800514fe0444002810f0a12141c2dc85950422041a087c00503be229c37240ed800a16e4076863f0e4a18cc31a8509021e128c4ea8620821f1bac08340ed800a043c2dc89ab03520bfc07687250c6618d428482bd001e00ae005802a81db00140768301021e0bfc2dc89ab03520bd410281150a0e142408341158d7e077c01586f712e5043e00285b90779041600586b6813b0cc402186330e4a1364140800b13120c5447586ba80df147c04e40438a0618ca00bc1f9000a16e403780170c8e02c404a80430b1209a42f6810500c22194223410581520412058c3270a1218e2021c00503f2005c004806f0b160a8c17980b1021e010c054805f0b5e16e40998594821f017c15980b302fa04e2058c017001201bc2c582a305e6001432381f90bf616e408d80650866178c21e83c307a226ac534884701621c0c3238939017618d43198773060e0c9426c892d001627cc256851c81630acc1b0835902c605dc1928695001e002c256852513e5005e03781f9000a17ec2dc8017022a018402f85af0b2a063c2c4825b03b600ac058810f005612bc05084d90a0602e422b8145828a202a0c7c0050b72165400b811500be16bc030806f001207e40c781db0086162c02f8133910604ca0c7c11500be00142dc8595002e16bc030806f03f217ec0c781db812a142408584ae831f02cc02f8215021e01dc25784d90a06028442380b9019a065c22b81458c121f3a099c00503be18d44a3872d0bbe08a208ac01700de0014082ca7f0bf616e44d5851b0b261dfc1f7802b022a002c28484ae805714ac378401780de07e400285fb0b721594082806100be0bac088878702aa28cc46083070662) (ReplayFast.packedGroup 6 0x6840e54009886a17ec004842b11ca0bc40978782839711540a2412f8b8e0cbc08c888b059a08f44a08122801310d42fd8783065e21bc281884709b20024401881d0fea20bc261844907621152004c503065e21bc00487f7041e0dd41c14009865e21bc28189110a06141c197886f0a12072c42385c7001204bc2268a4a8013140c283832f10de14240e588470b8e0024526844d89b2241c22a80b90712116c08c80a1014611341ba896088b701dc2b1836d048a12a416941c980260cbc08c886f0392087221ac4350f3e184c3d74435865e21bc2ff443380f601fc1e789d286d70dac2594431866218f2215c57b000910563238261000a17a2206c33314cd0d06157804106810ffe42687b087fb0ccc4af436b884a0dac18843f9856e25d21eac3fd07f214721c8c1f90905001e35f84ab000e12ba116c00504590cee1538286840309940d18200848f159c2b587f4845b171c32383908103172404083ef074e0cec155408187aa2454123808083db098c1ab81ed045907ee32381fa87f7141c28480ea87430e84007412f825e0eda1fbc2650bd50b2e0bb891e834328c40d082cb07a2111c2f543f38a0e142400743df8a0e22fa1eac5cd0b3508fe08b8331047d072e00a800d074e17540e542f18baa01dc1cb855a84870cbc39a41c987a225e40e440e781ce25e211fc07b05e20b4a0d0c243047e15720aac1a102a903a608c80e910fd0f4e2ac85ea87a301844bb40e981d223e21e7c3b702b221ec2ae43a1874221721e1c00f001a0d121dfc8031062289c22a43b78ac213542ad43b5885210942ad43ab81de0f32038c071022e161c3dd807480e301ec03e8070872309842f4437f8b3a0d9637387230ec619921a4c6df0e361d6c3324345807600dc23343398632084419c80508683097c19fc1c303fd01be261805502de01ba10ec21d05a10cf634f8436862f1e4c3f54313848a092c165431189661b8c257430381aa234a17fc97d06210af61f684b0825b0af40968988831f063c40e42bd812a003453182bc85f314bc36d42f581261b4c49381e485e327e410b42ef8a120cc431b41f986620af20fbc1f9057a07dc04ac095023228ca15ec1170f7604b20fcc32f14c60cc400781f8825b01ec284807102590aee197833105f101c61f78070812b1744108809507de166a14dc50705b60fb42e7829a8573174450742a38c12183c422404385da010c3ed4293840207f411f81d480871ec42fd804285231b1c4374281864a1b1213fc00b001e003435d427d892a11144b540c78ad20ed200ec01d018d095e199825684e3013c3154167932a059a063c995018d095e2ea83b684ab0ae44c6425189a609c211bc57b11f502562e88094826713fc09942358c621afa014c473005104ae279812a846301fc43440e586d20392114c2b709f5089e0438089069105a627081690a3d08661b2845509ba0f7a10ac5ad03761552106c8710eda199a104c63d050e171c2e287ee804f0e240134207871210cc1e9420586120a4c43b42038a8e20da0fcc00b0d5907de005820883bf17dc3da41db85da00120e9c18d007106a6419899f106d06564388482831f150c412418b8b3a20720b8c7e9052a1f0a0a4c3330c7904ce32482348263028c50941158c1222ca085c5cf12d902362ca82270605014e0a8815b0205008e19283270d29005e1318356800f0f9c0854005800a001c01180530bf2005c12b83870119014e00385f900a6008e0038005022a17e401184d90a0e142428184f3011a160c1c38317001e26244f9800b062a1af435d4023800a001c2c28583022a08c404685b904aa0fec2ca851b0426008c096898900160c540f286bb14e21a92096c3310b0e01d2011c66f0045045600385f9000a005c27980070b06140c42784d90e16213c30481f6802f001400b81de820b052411b40e9880a12ca02cc5fd0f65005e00280070bfa1a9a003c005000e0164074801704ae03b6197886e802f18fc31b832f0662005a074c007000a01640748257070e2932074c00503be00140038059065e0cc42418841105a146c4c040bb85d2081a02cc007000a016405d81df10de095a05dc007000a01643ed80e904ae1b1c05d40e9800a02c43ed80bb8c2620ea058c63f0235016600380538fb6010e3048840802f1c942414007802e001c41583bf03b5001e00280070c8e010c00b80bb09e603a40c5831d00a602c42c4805880a7191c31c85a90aca20cc4038053119e1e5c2c487f681d313cc32388cd099a03a409581df0886248a058c4f30c8e081425a87e70bb2110c21f80b10c7212ac192818e817700140038647020a0c7405d82e70dba188205dc007000a041418e85650c8e04cc021801701da244408a858b075e016426c85070a120a242ce86ef0e5620dc3cc86950b8e115405d838d0f8e0a5c1da40598c8e15942ce883700b21e6208ac911063a191c2b28589040a28dc0e988eb12b6233a076c5650c8e20cc3b186e7100e20f4410820f0c3603b42d1844b06ea162444987970b4a014c26c851f0b1e1472029c8dd0c72014c3e14105800a001c3238017031617ec39287af020a1424083832510dd041612c81df064e184c459405991ba18e43e380538b52187a003c1310bf601640ed8059000a001c08a84f30462041409885fb00861594029858b075e04b425a859d0dde)) (q (ReplayFast.packedGroup 6 0x8a061c4a10c4600d400c858d008e050c075805d001202563238a7680bb211c0a28203012a0784082805d052a06d202ec88d036a07240c58147061224dc027812704f606ec0dc885301861a0c02e89b2812b1efc40e8567012904163e986cf0e0e1d0c3ee8a250f6e22cc3ea814109760ddc2d2818b025e0c344298659026e0762075c143008e006442380350012274c2e480eb060e0c9c11a8145020a15740f081af025e03b607681b4829b1824412412f8fa61b3c3a187dd144a1edc3ea8295025e112a096c84d03ba09e430487b6820b17242bd857d074e165415580ab8322073a04cc9d30b920cd40754095903e1f9404c8105052a06ec13c4047803200d40048047012a05341c84095812a120c1988a190861011e00c80350012050c0558047025a05362e783ed10c612cc1808111140902ae13b832d05b601c417a40478032146c0b38331028600d400c88470d2a0794005800f001a053425683310d2a0c7415d8295060e049c225800b001a003c3488047020e02ac2fe81f682cf002400c81498b7218f204ac5cf0129050e00c8009016102561f681850416165a00cc0190129029e114818d03a9006600c831d0012285a00cc1fb0032050a04ac1fb0f0500660fd8783003209dc01a800903620cb42e28094803307ec3c181fb0342211c0fd8019014e01643028148814f0c5c3e081a9094207240b380a70ace181441540a7852a2234449818f09861b3422586050ec620ac4c985a506ea0074053812f824e02aa053c295098616944c987630896051c18689c906ca19d4053812e82cf0a540e4888d03520afc0048825107a20bc0c585670b3e08540b385c50c7a0c1c09385a104e1059e01a80090d2a020611f8117002a0c4200cc1fb0f0607ec0d080090b7e18f40fd8081041a00d42df80090c7a0cc42b2855f060e006430288210f8620ac46485730ae21e143cb87f700820e6c21e83d706de1b3200cc565001216fc31e83070f8e20bc00c88c90ae21e243fd8041073610f436583d68103211c0fd80090b7e18f41838167111a02043b18821041e20f43f487c302e2284c09387af015617f441540ab9326169432d867d04f621dc06180aa8103020430287ea810300242df863d010208362fe844e810300242df863d06620afc01a80810c0a2234183876b0f8e20bc34a8295028e167c2078127041a11242a2821f0d52196c429868f04660b7c1a1420d86ea08dc3fd42058bf608320cac63f05de06520fdc0090bf6113c333418b871e062a0e5c0d106750726019802f08b21c420c5c4dd08a9059e019802f098e1c4204ac54f05e900d617681c9012a059c01a81450ba21b1c4a34167839202543c141498bfa1eba04cc7d30f7e0c243f240818316209201ac009006a059c021403588a2020404a8847001212840e485c704b2052410180350c12171c30287d90d8e18f201ac451045e1dac377872b104a1f743e387eb052a0c24102893704f6051c09381b9018611fc0e584dd0cda19a401a86850cc6017604c805c826f04dc2b3878e826f27dc3c781370c121f2a09bc6cd06ee0dd4261844b13c6138426e888d0c1216943a187b70036197414a80a70d3204be0978136839300240b3c32f0b8e18f20a3c4e11439020604a84510012090c3c18735049601fc2198629010104be27084530186155c0a38856812b002404a85c7000a04ba0a3c373043104164f1888d103e1d5c3e9814708aa131c4498104825f18fc49785c70c7e18e204ac0091131017616b834304360b0201ac6690cfa1304055844a80130bb42848507001200341f9800b029a140c4c484d9012a017434a84ad062a0034005803b006a0014235846d089209fc1b7899b07ad0176004805c812b00242df83fa80bb142428383f3001a002c50f400985da0024097805d0ba2105202ec50302ce002404a814509b2140c0048095108e04bc02181670392241c05c840d06660ff402e828c839305140e481e18f96073630487ea839308bc0e68203039600cc1c7838d111a0a240e441cd8fa61c1c3a187d70fba28940e5838f07161b340b4851d0cba0f5419e41c9914606d630487c682cf0a4400441478066207c3df838f071a228a097c503108e002409783890522025428184d9039504be2e885070a06268c46f808081db0a5413c400985da03b4116800881db07ec004c2ed0a0603b400483810289002600480ed0f05002626c8503108e002407680430c7e17ec284850705121eb43d08455071a0e3c48380b913c622343cf88a3137e1e72076c0ed025e050e41d88410f6217f451d412f81da140c0d080ed025e0ebc2818009108e13640a185fd065e08bc4468455120e278c14481470c0a20843f4882b041e07642d185a50369051e05c822f107a1fac41b8825105e07641c785670b3e051c3e383fd050e0a343cc828f054e06bc0f081670f11051e1c780c5028e214a0a1c4d90a06211c09783af045e115448389e305121ea40e484c30d9a147428f83d5082210dc0a18866839303b43d941a1900e1814405412f825e1e0c00480050b8e18fc2f4824110dd04be004850309b2073407684d90a06002442383cb0a061364302870a8013140c42385090a0e1364004857511ca0f3c1db886f071204bc2fe82f10392072a097c0090bfa141c2818509001215d41db85c7079e21bc1c4884709b2) (q (ReplayFast.packedGroup 6 0x63400b400b806a00ac005807f002a0adc02289510b1209a421d800d113e0d3c2f84035802a0adc059817d12a100ae00a8041056e05dc07e807b0b1209a4114800d04de0c84165400d856e010405381fe80170adc020800d015e002c022825d0b1207fc26a8940801b162402082b7001a005e15b80410402019415b804104d2110427383d706f200e2007c015056e0104080801707f202bc0bb8035006e003402e802b007600ac01b801507f205dc02082b70afe17f4058800f0ca900ee2c4841707b2101c10080648057162400a83f900820adc08080af006e05dc006803b072e003c145802a80bb11941ca82fc808f068c1318228806f005402082b7020202bc2c482b7008209a421e81ff04520f6c0c68393007100d602080350b12108201ac01507f205dc02082b7020202bc46d8025001a1524020801507f205dc46d8034801b067c06c800c806b118c012c50f0006144200bc2b7016605f44b440158b12005c01a8041004a01f406985fd006e005433b4037806a0adc012817712d2005c0688041005709cc1494025802e00d415b8041006e011c01286d307320e4c0158011019a075402ac26903fd009601a8047002e0adc020825d045207fc0cf81c3004a033c1ca845d068900de00b8035056e010405780b301ea015404d803707b20e4c1ca86d301c2097419f4055802a067c2fe88d5001a00ac1cc8654806f026c1bc82f300ca098c02e4017806a0adc020857f0162005c369839b008e0f6c0578423118622f407040178afe0adc0208745006a032c0ad817700ea25a41cb80b307b60f6420382f3002e019201ac2b7008200d42bf8745006e01f402a809d05e500de02082b7006a15fc05880f709261b4c1cd803705e6025404c8274812b15fc05886d3073617f417d80e100260e1421e83d6806f00d42bf8041006e0252058c1c504ba07fa04ec0cb00ea0e5c4f0405581ee00d42bf82b700821d1407c827500aa1b4c065815b00ea0d5c1cb809983d6158204ac39b010310ec1eb403781ee00d42bf82b700821d141bc8037004609a44d383c880df210440588251032006625b84db003100d607c82b7008209a42c484e70452063402e82f3033e01bc01b837900821624220803507ad01be15b8041019a1624220819f04d217ac0ff824d03a9017602a81ff06ae0a0c0ea405580fe01ec12e81ff02b20d5a023c2b7008225a41ed83d902fa101c022c2f3138e019201ac2b7008200d40678399072a034c01b88d70da500d615b804104d207fc114818d004a0ab406681c30da60e4c015402583aa01fc03d8024805700dc0708027833e06fc0fe4025875a004c0704023819605dc4a8401988de24f44ee851d06de009a001c2ed0005001611185e88007000c27980050032046a00dc5fd0e75001601186170f0600ac00c801b05de00941ef8004805718140114005800600140154025801e002c00686c0804700640118783003600640118025000600141778695005710fc2e285e6804b000c27983df0c6e1a5419887828047008c00d86b9000613cc26688810255008e00184f30c6e1334425401b800613cc00c801b03b6171c49786388037175431940198c8a000a004c1770139000e17680030032210400481988033000c185400980121504001890880130024001803500320a6c1c8401980062934004c003006a00240ca40038006006c011810b0f05000e00d8009000617140d840038032000c00d820d0049000e00d829b00360064001831d004b17144a3400380320024001845f112a008c365801b00fa00d42ff885d004a004406e80fb01ee00ac1f084ab081229b2015c12304ea0bfc0aa40038006008c00d8019006a00241c48399085a10941cf841f128e12ac259831d000a0c0416480250bd609ac2ff819f032606bc0d482470aad000e00c802300121b2c00d807d006a27bc1d285d307be0e8418e889508be009400885c3031a03742ad85ff01f603dc05d8275058a000a012c035001201e443f8301042e061c07386788047006c00488708037006401a80090056008c00d83350291006e0048019004600d401580250046006c0228009006a0064015808103f2052411a815b112a0ea42fe805d0c3a1eca00dc0190046002401a802b0036009619380948037008c2dc80810032002401a802b004605240ab84af09660f9c26b812103f208d4022815b112a0ea402e846108d2080c1d784b5071200943ea801b0ace011a012c019001200d40158023010205240ad846103f208d40228895075201743bb8157095e015418383c70602076c0a6806f039a18240cb8025033e1eca012c0ed02de06bc012834680df220c2ca401b8a9601543e987070e861f2c3ea87dd00de07a449d85a5083608e400d40458046002401a8019005602040fc89d30b920264183832702b605440ab89b708c212cc257849f07ce12d426b813d008a17f412d8165016223f43ea40b184b6182447e882e808b04b402281af0ee1020600480b1004501760698a10808f154c3eb40238032002401a802b00ba008c023878280bb056c0ab836b1129011e00486668057002c1e14023803200d400480e901020f0a00cc0470086006408580190046002410681488047002401a80190046050c0238149046a295c19a802a8047050c02380190b1a00d431184a101d601740618327022a) (ReplayFast.packedGroup 6 0x28c0ef884311b204dc4188007021a249402d80231072135c3ae85a900fe154c18d811700e2057409dc3890e060282086c3e71236019419c810d12e203b209aca290c2e236438b82e50269008e49280228233191408c4133860e288a08cc13300fe0a0408c413984ea17f40d341378bfa027209ac51b070e011418d88e700e104be1f38050825b239c0b0412b927a11ac1b7851d040e1152093c5950b3210a41f840078a8218044c28567000e20e2090c121043a12bc25884270089048608b8884819b0204066411f8f4e000c0d64073860601ca080c24f14b103360668636804f01040138445092a09f41ee8367015e0d2c08040778a1601da08ec645023724d408cc0810c6504560cd8346822715c41dd410d8636259a07aca290c2e03d2085c6470c5d04162828501008903f621685e681f70c7c190804481eb000c06540538306193c0294035873a00d204cc4270131030e07a87dd01ba000c38c40bb818616e443c86c701760cda039c07313be070c0b540f98146028202ac2af0926015207bc0810c6d03d62fd879e806b123c01a40238006008a076c003037903ae00189fc8013043400440e982260022056c0ad001102be057800881cf0464004401380260472008c01102390316062890681c3206441284db1015034e069879c806f00dc41340dd85461c5c3ee40d98f7626c443e40d7863a0d6a069c7a1061e1ed2067c3a30ab50336198804481971ca441e86111031011e50480470181030e50480c10272011a050c0a10011030643780810ccd02ee31a815f0c6502d60c1864f06c102c609c80b081670984192835e8163237409984fd0089029e3d2899109be027600187b48133057c012408189fa020204ac42f0049020627f804480ff16ec2de804480fb115422c84db0e3901e61948a3480ef1434022407584260b4201ac45f09ee118c01a845e80c30c6c022400980ea01e403b8044800f002403f87c90afa16dc42189430bce17a43f68253052a0184422807d002a001a03ec7ed0f92262c3ef40078b6e15f400485e904ca019403f87c91086250c3f6829504be094c2f38007104e164c20e85f5008a042403e82cd05d61ed203ec30702b605441a3816f0f6a1e2c15a80b312a101862db857d001217a412f82650bce16542c98401083a0194022848d0ab610e4439891911ce0942004c419000e19442be82690072001c03f87c90b6e17ac2ad8389083e111c00489b70f161c4c40680c108b100e62db85eb002b10042c940078afa16dc42180950072001c22185ea800f210c04a80390afa08ec2db85eb0a6214a421f8045000e005201cc07f0f92193c325857d0bca099412f80390a5a14cc030806502ea05fc022878b11a2203423e80c1097e1162030c25f0afa16dc246855b03e6164c20183e5076a0f7402283a7029e118201cc25f04ca16dc03080650072257402240398b6e15f42ae807d04ca16dc0308a051036019412f825300fe1f243f68295108a15f40e081f31316164c3ef840508060f9401c81130ab60204234853707ba05ac1d34081807201f404080d70142028c51c4081871220341d383dd092a27ec22c406184ca15f42db8061013202042c9409984be01142e580610afa005204ac57d0b6e025412f8099139e011204dc4430bcd026604a82650afa16dc2c985e70802020604089a2812b15f42db85e88127246c18d835c81032154439407f838e15f4246407b8736237a037c8410c06210a031c2a71339017e2df89b680ab01044d080d5115a054c09a4053856e22aa023c335008b041c02289b50bf62832022c0030eaa041c2fd86070d29010e2be8560807709a432788b4806f130c422403588ba05741db402b827e102c1b482cf00c9008e08782f8802f1d4c001876e802b268c2db88730b25003e3688819096e2092006c15d0049002602082b70162002c134888f0452024c0bb800900be089411581a503da0d84029815b01fa02d4470800d0ab20f041fb400d87ae177446f40098082002c13482b7111e08a40e0800d02ee0bec05880650356003c0e9839706f60f5c00a800906c2056c09d80fc802b17744e5400f856e02b4011400d80c611040d5837d07a60f5a005c2b70082005401a800b0afe02c43a2800d00ca09a44478229001e024c0bb80fd015e005c1cb81d2801f11042e085ea801b002c2bf8046801717ec0078497092600d424a8469002a0adc020800b014617f4022895100c6058c0bb802b0b1209a427381af006e00ec05080550086047c46283130019010e22080130232010c03784d90d960f5c49f83ac80df01fc03d856700dd01fe02e806e80f72074510851e80df28dc28f881e80bb23c42aa4055906e20bc420806f0ace23dc4878a048057162415b800b01460104015819f00aa005415b800b014625440bb8035008a010401c837900ba05641c9808080bb005415b800b014600ac0f58035008a227c006824d128100ee0078493092a0054463800d00fe093412580250c7900de00580a3005607ac00a82b712a20d341aa889f001a09342f4402b802a0adc4a8827506a608a2005c00f0926125424b8469002a0adc0058389078a0f042fe826909ce06bc01588c70c8e24cc006402b8056210441184c3089500ae015844b077e159c51b402b8896155c51b400b801602bc01a82b70082162413481ff0452)))) (q (q (ReplayFast.packedGroup 6 0x12f4019402786ea009a01ac6330c6a1b1c03b40338bf61caa018c2ed0e4e00c4019893b004e1c02017c59504260232016c2ed0e4e00bc01984c6804f17f438d402181861c6430a88188037029c3d440178426082c074810907ca0192005c5f3061500262fb87a6800b00143c086070f110016002880b104a038429387c6800b181c4fb87ff0f0211dc03e4001821a00f4025804d00ce01a4035804900360d241bf805b00960134033806900d6012400d8349001606bc000873f000a0ecc50085a900121d1c00b8743010609e4099876e802f012c026806700d201ac024801b0692002c0d78005076628042d4800112fe283c0ea400980b6002c0d780050002067439f8937044e013c0718742800b016c00581af00021cfc043808b0b6e00143a3893700e6013c3a1876f002e0c1c044802100ba18f2002c00b035e000439f805b000a1d0c04182790ede0c1c32388a4800b001439b857d04d200e44d185b7001607040e283bd123601940138757006a1d3c067899700120c6c0b9873d0259009e32781810bde024c01340218016001439b81c5035e000439f805b00420c1c13c4021801618d431e8641138a00ec3ab400b8042002c3a580050e6e01ac0348067009a0124025848501661d6c2bb809a804f10fc022402180161d2c242806700d2012c0358049009a0ecc010875700021cfc013803f0ede02243a18043060e0c2401687468087000439f80210eae00fc3b780430e9e13e4005874b0ad6022c042805b07720e24047c8e904f500fe301803f135a1daa029c5510c5900b600580210eae001439b805304d200b40ff82b10e75009e0338069009601ac024804d00161d2c00287370b0a009a021c00b0e9611e422880050e6e0214035806900ce0134024808b0096023c1a4857102520ee41c48042811f002c3a5847908a2001439b808500d601a4033804d0092022c025809f011e0ee42b5875f013712343b883650c161dba047c0050e6e0e241c589c10ebd0086005874b091200fc3ad808b010e14942618020807f002c04d403b8e9e00d623a803e801700ec3a3800b0eae01cc00b80870116120401a4073800201cc39f400b8e8e000439f800b0ede01ce187804e80171d1c039876b00b6002c06040898c8a047449a85c5019901ce000873f00b60224043834713160c1c18787430ede191449a80f680bb13643b587570972148201dc03d000a1cdc01d80bc809f016c027401f80120192005c307009d000639d80050e6e01ac0348067009a012402580730002007c3a3800b0e9617f4013c0b30691007e0028737054a01cc00080270eae016c04480870116148c1a3830700c61d3c370801e8003043c039809b075e01743ab873300e6016c0028737010a01ac0348067009a021c024804b01e603c405280b911760ecc2b380010e9e00fe4ca84db003f137c00b400180ce01a4025806b009201340028737017222ec1d9827708a2032444b867f0d0206bc33986890aae00fc0008363003e151202ec07300d601a4033804d0092012c05885fd069202cc3a5848f00ba036c355808e816702140458375022502c608780b30e6601cc02d8085010e15bc02ec73300e6001439b82a500b60214035806900ce01340438049009622ec1d9856701e6028c0588275112e06bc0f581ef088a0172058c05b05aa02c4113874681671ccc039805b000a1cdc0428087016615bc45d40b38e9601cc035806900ce0134024804b076615ac094408f80b6001439b804503120c1c07d804f0e8d01ce03984870e6501ce05a80050e6e0a94039817a80b71cec02d85fb0ed61d5c24084c300b627343ab405b851e001439b808f0e7e0a6414a873b0e661d1c0c1826900a6016c17982f70ed602cc301876e8167110c32780b3064e042c022408f811e1ccc14f873b0e8e02c632780b10ede17ec110408f811e0a3c39d8027804e026c087409f800a1cdc2b285770251009e00287370b120014013873681371d2c2b8809e811f0a3c0028737011e1d1c14f82950e661cfc39d80730169023e04784850e95023e0028737011e1cfc14c873b00161cca047c46f0e9e001439b84870e6601044894005800a078c1104005800a00f60f1876a800b1dbc17687670e76001414b829d05421cfc3a38733118e191c06a88dd0172281c3a740058e761dbc0338069009601ac024804d000a0ecc17687670ada0224042808703ce06bc0db873f011e1d1c113834705aa0b641838743050a0a3446082a7017200f4399866b01e2122c3ab4035896e1492010c5f90ed5001639d800501ea17ec3b5400583c61dac39d80210bee1d9c05e800508de12143a780350e95001639d85fd03c61dac01080ed026a075c2fb8767017a0224042808b0b6e12344d1864f013606bc1c4800505e601940f383b909da060414782550e9601ec07d835a826b04d4086c10d0ecd04d639d8573021d03b639d80ed021f17f43ad40ed81121d1c0868767053a02142b9802101d904362fb873a81db079c0d7848c804315ec025804d00ce01a4035804900360d242bc87670aca00843a540b588de1d3a038c4130a3d016e15980b48047120441340078c2e1c5c51488d9000e01c408689250046016c1e6407191b2133c08882e50241016e17180ec806f0fbc1d5810e800f185c514871703be210c4138037090204d4224836f0896) (ReplayFast.packedGroup 6 0x18fc00385b9110e00d402440078002046432280890175000600080cb0006293a000c00711b216e400b800711b200840008595042201dc0408593084e00941f2801305da190c47340018b260bb400388d90042005c01380050c0e28cc03b880b1082020442482c309b2004c41780090dde109c07283f1004a003400a833111ce00ac4ee8389005a20dc00e870b00520e343e3897b0f1200043cc80410b120f5a000c297000100b61768841000a27741c48a330ab60aac01687c706a20a1c13683d0805b09dc0e7857f00ce1fea015c63511b1009e00380090042007e00f8594803b0a1c14681d103ea07c42f54017800e005c31e88d8802f0bb400385930042165410888d9066201141f183eb00e6001430381b10f8e210418e87eb052a10941838009002e023c405827b10ee02e43c480ad0141004e00380050c0e0162007c03b0d5d0026003897f0041001e00180dd000e002407382130b2a001c00180dd0012039c08b8111006213a41b88065008a015c4c14009807e001e0078003000e00b4301800907de12c444d84d901ba0b4c1668211005603ac082836d11222032007c00707de12c444d80630e09001e176800301ba003c009821d059a0b4403a820b02420f3401380451152211c01b8603000e0072013c15f02b612cc26580a0803b000c06e801305a2082c03a8121079a0b0c25a82cd043a180c00481370fda20c4240844906ea0ddc22585a5014602840ad8045081e0fb406f801c8027003c00180dd004e000c3a08012804f1d7409140138006004c00780dd0f660ba409182eb07ce00bc01384b5008612cc01b844b02ba03e2009c00f00060374171891b07ce21f401380430025003e00180dd00960f9c1f6859105a60b4436380610202018c0918045065612bc25a813f12f2003c07f804d014202dc04e8603092200f2026c2ed000603744b7804d0c0604dc2ff404d85da06bc1ff88450fd6282c3e3404b89660bb400180dd01de10bc06c8027096a0f3403182d3042204140378849001a2434050402d800603741f784b1005a03bc021c2ed10820f3424088248063129c2c9800301ba010c07384a7022e0b1c00180dd0086039c2538111085a00c2021c4a70006249406e4037805a000c06e803701ce129c43e4037800603744bf802d096a00dc1f688a90966202c26c803d120a028201bc00301ba283c022402d800603741f7802d0086202c1f7800301ba226c26c803702be0b34015889106d900de44d800301ba248401b809480870fbc01f889b0492041201fc3ef00060374016c117005900c6381840b01de0192009c00301ba004c01882bd09620184097403185da02e400180dd108200c403083ed115212cc503880a80630bb400180dd0172210416980510422101425984d9020a241c40540138062004c05184b50895004e050800301ba00fc030889b00260b4c1088104802700c4405800301ba028444d803f00c20b340158012807f0b7444d403d85da2104098880a8063000c06e84b107ce048409187b28027136409d84548023000c002400f827e0c12004c1df108500163d380130c2e236439485b90c32001440987190f4e185c46c87290022002440b804d101e01a43f1800f028219bc19887ff1092052426c88e71216048c3c083f50d7a115428e81cb071e1ef421b806d00b9003e00288130f4e185c46c87190022002440b804d101e01a43f18481089601f4022840f001e1ffc2fe816910220aa42d289930062007403684d9010500c601e869b007e01a43f1804d101e002440b8481055216944c9807102da00c2007c0110012205c3d3861711b21ca438c850b0362261c3de830704f602e42fe846710220e6415487f0800b002440b861711b2012c026880f0902003c22580a30e52172438c87a70bfa204415c82a90fe2017c03d857b11be18a43aa805b07120e5c0e0800501d2010a041c1b10f7901f63948a0f0e3101a63d385fb11b217ec034881501520082034c5fb1032163407a404b809602143d3404b8f4e1f8c04187d1065a002440b804d00fa01a402587ff09b2203c0078907121602e419d87808107012c0414085801201f403487ff09b2205c19189e7113d01f6025807d0fa2020e304881880fb16fc0d8404d809a012c40c40738efa049a031c24f02be10bc022401f8b26005e108820b002e01141f18231003d018618c8060802717ec40c40118f4e002440b80130f2a0a8414e87810fc61c6400886031035004e00488170c2e1e9c1478013052a0a7c30487bd0f021f4446c832d0412018c14384d913ce1ffa009c7e30f4e0a3c30b82690e322364170831d00250136026871880db06ec1868278806300c430386d8809b185c46c87290c8a16e4026406b82f20344081406984ae01da033c825001e24c202ec03b0d3d016e2e4855d0b2a0914055404f8842003401281530205013608d88d8809717ec3d340498c6a02642c940438ea20282013c0e7096100060138001018d00fe013800110a500f600080270cd900ee01380010cb900e601380010cd100ce013800100d900c60008658805b01fc2c940138c8e0d62008c64700060acc17088a1063a00b44b2835902ee099c0098011015e04e2016c2e101ad009e38080270e5e17ec301872a804f1c04016871100621c7c02f803305da1c9c3868485004e1122019c0030e2a)) (q (ReplayFast.packedGroup 4 0x1448c88b10599002627184e5007200cc340868d001205bc28c8097089500362fd8739012216dc2c9800d0026006c05f897f003e246416688af00420092013c2d1004200643be400f89be009c31689e502962564029800e802f17ec3a685fb0f6a0244306864b002e00141f4402789d60312007c00f0b650016006801b0009004e0098592803f164c1de800d00c9006e00d807f003d007600e8004804b009401340298c9a18ea003c011000e1d9200fc97f003d00162588004804f12bc002402581ce0012010c4d30009007608880048037045c002401989a2001200bc4cd000900561f6800480270fbc002400d87ce0012001c7a1053e1dd400680030f450036009800d0f49004e4c780130f420a7c3ba844f0d0d00363d4848908a2006c35e87ad131e004c147812508ad000e009898f0b120d04020828f0002000c006806b088a09f432580fd020d00361478013131e000400180150f6a01042c487a900aa003405387a5009e17e430587af0c1a11540958005071212d435f8654802b16241a08041008e015402782048007263c0208589092a124c3d487a5002a1ed40018019000900563ac84930f4a125400d84690026263c2c48341051e1ce4306800508ae02e428d804506560a1a009c2ed07fd0036176870e801319ec08a40078002) (q (ReplayFast.packedGroup 2 0x1ed4306800b0122000c00285130185001600d800900320012004c07912320b34168832b04160114032801500420072001c0170006008c24081b2800710642fd87390bf61e842fd80d3002e0b0c00685fb00061eb43ce809100361634007887504f601b405c80090c5a16a4009897f0142028c22584b5004a) (ReplayFast.packedGroup 1 0x10bf6001400880070e9a000c173801b004e00a2003c11f000b001c3644003800617ec00340038bf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h42 h54 h58 h59 h61 h64 h120 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4124,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1003,(R u70 Z1935 70),Z3052⟩,⟨(R u71 (R Z314 u69 69) 71),Z1354,(R u42 Z2235 42),Z3427⟩,⟨Z577,Z1530,Z2419,(R Z3947 u26 26)⟩,⟨Z781,Z1742,(R u120 Z2684 120),Z4023⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4142,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u54 (R u6 Z1077 6) 54),(R u71 Z1993 71),(R (R Z3208 u118 118) u125 125)⟩,⟨(R (R Z417 u89 89) u105 105),Z1395,Z2276,Z3743⟩,⟨Z633,Z1566,(R (R Z2459 u64 64) u176 176),Z3968⟩,⟨Z876,Z1784,(R u54 Z2760 54),(R Z4050 u26 26)⟩⟩,⟨⟨⟨Z187,Z4165,Z187,Z187⟩,(R u71 Z1144 71),(R u120 Z2049 120),Z3293⟩,⟨Z484,(R (R Z1449 u25 25) u157 157),(R u42 Z2340 42),Z3902⟩,⟨Z686,Z1587,Z2541,Z3986⟩,⟨Z928,Z1830,(R u120 Z2838 120),Z4070⟩⟩,⟨⟨(R u70 Z278 70),(R u120 Z1198 120),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨Z526,Z1508,Z2389,Z3926⟩,⟨Z735,Z1639,(R (R Z2644 u113 113) u123 123),Z4004⟩,⟨Z963,Z1880,(R u120 Z2903 120),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4129,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1037,(R u70 Z1946 70),(R u61 (R u57 Z3112 57) 61)⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R Z1372 u89 89) u123 123),Z2240,Z3489⟩,⟨Z609,Z1535,Z2424,Z3952⟩,⟨Z790,Z1746,(R u120 Z2692 120),Z4030⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4147,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u71 Z2000 71),(R u61 Z3227 61)⟩,⟨(R u42 Z434 42),Z1405,Z2317,Z3817⟩,⟨(R u6 Z651 6),Z1571,Z2469,Z3974⟩,⟨Z895,Z1795,Z2806,(R Z4055 u26 26)⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1152 71),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z3300⟩,⟨Z500,Z1468,Z2353,(R Z3907 u26 26)⟩,⟨(R u7 Z704 7),(R (R Z1613 u64 64) u160 160),(R u122 Z2582 122),Z3990⟩,⟨Z935,Z1836,Z2843,Z4076⟩⟩,⟨⟨(R u7 Z286 7),(R u120 Z1207 120),Z2223,Z3376⟩,⟨Z538,Z1512,Z2399,Z3930⟩,⟨Z749,(R u65 Z1673 65),Z2651,Z4010⟩,⟨(R Z977 u148 148),Z1889,(R u120 (R Z2907 u118 118) 120),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1045,(R u7 Z1965 7),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1380,Z2256,Z3613⟩,⟨Z616,Z1543,Z2433,Z3959⟩,⟨(R u65 Z830 65),Z1768,Z2742,Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1116 7),Z2005,Z3257⟩,⟨Z453,Z1412,(R (R Z2327 u105 105) u125 125),Z3854⟩,⟨(R u70 Z667 70),Z1576,Z2475,Z3978⟩,⟨Z900,Z1800,Z2824,(R Z4060 u26 26)⟩⟩,⟨⟨(R u6 Z263 6),Z1158,Z2170,Z3313⟩,⟨Z506,(R (R Z1479 u89 89) u125 125),Z2363,Z3912⟩,⟨(R u71 Z720 71),Z1626,Z2613,Z3996⟩,⟨Z947,Z1842,Z2847,Z4081⟩⟩,⟨⟨(R u71 Z302 71),(R u122 Z1314 122),(R u42 Z2227 42),Z3385⟩,⟨(R Z552 u140 140),Z1517,Z2410,Z3936⟩,⟨Z760,(R u42 Z1698 42),Z2661,Z4014⟩,⟨Z982,(R Z1900 u69 69),(R u120 (R Z2911 u118 118) 120),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4138,Z35,Z35⟩,Z1057,(R u7 Z1977 7),(R u61 (R u54 Z3166 54) 61)⟩,⟨(R u1 Z379 1),Z1385,(R Z2270 u106 106),Z3670⟩,⟨Z625,Z1562,Z2439,Z3964⟩,⟨Z858,Z1777,(R (R (R Z2751 u113 113) u118 118) u125 125),Z4046⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4157,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R Z2035 u56 56),(R Z3261 u125 125)⟩,⟨Z474,Z1423,Z2332,Z3897⟩,⟨(R u70 Z674 70),Z1582,Z2484,Z3982⟩,⟨Z913,(R Z1824 u164 164),(R u120 Z2834 120),Z4064⟩⟩,⟨⟨(R u70 Z273 70),(R Z1186 u56 56),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3320⟩,⟨Z516,Z1485,Z2382,Z3921⟩,⟨(R u71 Z727 71),Z1635,Z2639,Z4000⟩,⟨Z952,Z1849,(R u120 Z2891 120),Z4085⟩⟩,⟨⟨(R u71 Z310 71),(R (R (R Z1344 u25 25) u59 59) u155 155),Z2231,Z3413⟩,⟨Z560,Z1522,Z2414,Z3941⟩,⟨Z772,Z1720,(R u120 Z2678 120),Z4018⟩,⟨Z998,(R u6 Z1918 6),(R u122 (R u121 Z2977 121) 122),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4125,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,(R u70 Z1938 70),(R u61 (R u57 Z3106 57) 61)⟩,⟨Z315,Z1365,(R u42 Z2236 42),Z3443⟩,⟨Z578,Z1531,Z2420,(R Z3948 u26 26)⟩,⟨Z784,(R Z1743 u106 106),(R u120 Z2685 120),Z4024⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4144,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u71 Z1994 71),Z3211⟩,⟨Z421,Z1402,Z2304,Z3749⟩,⟨(R u6 Z644 6),Z1567,(R (R Z2460 u64 64) u176 176),Z3969⟩,⟨Z882,Z1786,(R u54 Z2770 54),(R Z4051 u26 26)⟩⟩,⟨⟨⟨Z188,Z4166,Z188,Z188⟩,(R u71 Z1146 71),(R u120 Z2051 120),(R u120 Z3295 120)⟩,⟨Z490,Z1456,(R u42 Z2341 42),Z3903⟩,⟨(R u7 Z691 7),(R (R Z1609 u64 64) u160 160),(R u54 Z2560 54),Z3987⟩,⟨Z929,Z1831,(R u120 Z2839 120),Z4072⟩⟩,⟨⟨(R u70 Z279 70),Z1200,(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨Z528,Z1509,Z2390,Z3927⟩,⟨Z739,(R u1 Z1644 1),(R (R Z2646 u113 113) u123 123),Z4005⟩,⟨(R Z973 u148 148),Z1881,(R u120 Z2904 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u70 Z1949 70),(R u61 (R u57 Z3116 57) 61)⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1373 u123 123),Z2242,Z3546⟩,⟨Z610,Z1538,Z2425,Z3954⟩,⟨Z791,Z1754,Z2697,Z4031⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u70 Z1100 70),(R u71 Z2002 71),Z3231⟩,⟨(R Z442 u26 26),Z1406,(R (R Z2323 u105 105) u125 125),Z3818⟩,⟨(R u6 Z653 6),Z1572,Z2470,Z3975⟩,⟨Z896,Z1797,Z2817,(R Z4056 u26 26)⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1153 71),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),(R u120 Z3304 120)⟩,⟨Z501,(R (R Z1476 u89 89) u125 125),Z2357,(R Z3908 u26 26)⟩,⟨(R u7 Z706 7),Z1615,Z2583,Z3991⟩,⟨Z937,Z1837,Z2844,Z4077⟩⟩,⟨⟨(R u7 Z287 7),Z1210,(R u42 Z2224 42),Z3380⟩,⟨Z540,Z1513,Z2401,Z3933⟩,⟨Z751,(R u65 Z1679 65),Z2655,Z4011⟩,⟨Z978,Z1890,(R u120 (R Z2908 u118 118) 120),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1048,(R u7 Z1967 7),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1381,Z2258,Z3645⟩,⟨Z618,Z1544,Z2434,Z3960⟩,⟨(R (R Z840 u89 89) u113 113),Z1773,(R (R (R Z2747 u113 113) u118 118) u125 125),Z4038⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1118 7),Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨Z459,Z1413,(R (R Z2328 u105 105) u125 125),Z3866⟩,⟨(R u70 Z668 70),Z1578,Z2480,Z3979⟩,⟨Z902,Z1801,(R Z2829 u56 56),(R Z4061 u26 26)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1163,Z2188,Z3317⟩,⟨Z507,(R (R Z1480 u89 89) u125 125),Z2365,Z3914⟩,⟨(R u71 Z721 71),Z1627,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3997⟩,⟨Z949,Z1846,Z2849,Z4082⟩⟩,⟨⟨(R u71 Z303 71),(R u122 Z1315 122),Z2228,Z3386⟩,⟨(R Z553 u140 140),Z1518,Z2411,Z3937⟩,⟨Z768,(R u42 Z1701 42),Z2662,Z4015⟩,⟨Z983,(R Z1901 u69 69),(R u122 (R u121 Z2973 121) 122),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4139,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1060 6),(R u7 Z1978 7),(R u61 (R u54 Z3167 54) 61)⟩,⟨(R u65 Z396 65),Z1392,(R Z2272 u106 106),Z3689⟩,⟨(R Z627 u69 69),Z1563,Z2450,Z3965⟩,⟨(R Z866 u26 26),Z1778,(R (R Z2752 u113 113) u125 125),Z4047⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4159,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),Z2038,(R Z3262 u123 123)⟩,⟨Z477,Z1426,(R u42 Z2334 42),Z3898⟩,⟨(R u70 Z676 70),Z1583,Z2485,(R Z3983 u26 26)⟩,⟨Z916,(R Z1825 u164 164),(R u120 Z2835 120),Z4067⟩⟩,⟨⟨(R u70 Z274 70),(R u120 Z1193 120),Z2205,Z3321⟩,⟨Z519,Z1496,Z2383,Z3922⟩,⟨(R u71 Z729 71),Z1636,(R (R Z2641 u113 113) u123 123),Z4001⟩,⟨Z954,Z1850,(R u120 Z2892 120),Z4087⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1345 u25 25) u59 59) u155 155),Z2232,Z3415⟩,⟨Z563,Z1523,Z2415,Z3942⟩,⟨Z775,Z1722,(R u120 Z2679 120),Z4019⟩,⟨Z1000,(R u54 (R u6 Z1921 6) 54),(R u122 (R u121 Z2979 121) 122),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1034,(R u70 Z1940 70),(R u61 (R u57 Z3110 57) 61)⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R Z1370 u89 89) u123 123),(R u42 Z2237 42),Z3446⟩,⟨Z579,Z1533,Z2421,Z3950⟩,⟨Z786,(R Z1744 u106 106),(R u120 Z2686 120),Z4027⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4145,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u71 Z1997 71),(R u61 Z3225 61)⟩,⟨(R u42 Z425 42),Z1403,Z2306,Z3756⟩,⟨(R u6 Z648 6),Z1569,(R (R Z2461 u64 64) u176 176),Z3970⟩,⟨Z884,Z1789,(R u54 Z2771 54),(R Z4053 u26 26)⟩⟩,⟨⟨⟨Z189,Z4167,Z189,Z189⟩,(R u71 Z1148 71),(R u120 Z2054 120),(R u120 Z3298 120)⟩,⟨Z493,Z1457,(R u42 Z2342 42),Z3904⟩,⟨(R u7 Z697 7),(R (R Z1610 u64 64) u160 160),(R (R (R Z2565 u49 49) u58 58) u178 178),Z3988⟩,⟨Z931,Z1833,(R u120 Z2840 120),Z4074⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u120 Z1202 120),(R Z2221 u123 123),Z3373⟩,⟨Z529,Z1510,Z2392,Z3928⟩,⟨Z745,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2647,Z4006⟩,⟨(R Z975 u148 148),Z1884,(R u120 Z2905 120),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R Z1952 u118 118),(R u61 (R u57 Z3117 57) 61)⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R Z1374 u89 89) u123 123),Z2243,Z3550⟩,⟨Z612,Z1539,Z2427,Z3955⟩,⟨(R u65 Z821 65),Z1760,Z2700,(R Z4032 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4150,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1105 u118 118),(R u71 Z2003 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z448,Z1407,(R Z2324 u105 105),Z3823⟩,⟨(R u70 Z661 70),Z1573,Z2471,Z3976⟩,⟨Z897,Z1798,Z2819,(R Z4057 u26 26)⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1155 71),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),(R u120 Z3305 120)⟩,⟨Z503,(R (R Z1477 u89 89) u125 125),Z2358,Z3910⟩,⟨(R u71 Z714 71),Z1616,(R (R Z2590 u113 113) u118 118),Z3992⟩,⟨Z942,Z1839,Z2845,Z4078⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u122 Z1308 122),(R u42 Z2225 42),Z3382⟩,⟨(R Z550 u140 140),Z1514,Z2406,Z3934⟩,⟨Z755,(R (R Z1687 u105 105) u113 113),Z2656,Z4012⟩,⟨Z979,Z1892,(R u120 (R Z2909 u118 118) 120),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1051 u69 69),(R u7 Z1968 7),(R u61 (R u57 Z3124 57) 61)⟩,⟨Z368,Z1382,Z2267,Z3647⟩,⟨Z619,Z1547,Z2435,Z3961⟩,⟨Z845,Z1774,(R (R (R Z2748 u113 113) u118 118) u125 125),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4155,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1120 7),Z2022,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z472 u106 106),Z1415,Z2329,Z3868⟩,⟨(R u70 Z670 70),Z1579,Z2482,Z3980⟩,⟨Z905,(R Z1820 u164 164),(R Z2830 u56 56),(R Z4062 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),Z1168,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3318⟩,⟨Z510,Z1481,(R Z2380 u106 106),Z3916⟩,⟨(R u71 Z723 71),Z1629,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3998⟩,⟨Z950,Z1847,Z2850,Z4083⟩⟩,⟨⟨(R u71 Z308 71),(R Z1316 u89 89),Z2229,Z3388⟩,⟨Z554,Z1519,Z2412,Z3938⟩,⟨Z769,(R u42 Z1707 42),(R u120 Z2674 120),(R Z4016 u26 26)⟩,⟨Z986,Z1905,(R u122 (R u121 Z2974 121) 122),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4140,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u54 (R u6 Z1073 6) 54),(R u71 Z1988 71),(R u122 Z3196 122)⟩,⟨(R u65 Z399 65),Z1393,(R Z2273 u106 106),Z3690⟩,⟨(R Z628 u69 69),Z1564,(R (R Z2456 u64 64) u176 176),Z3966⟩,⟨Z872,Z1780,(R u54 Z2758 54),(R Z4048 u26 26)⟩⟩,⟨⟨⟨Z161,Z4160,Z161,Z161⟩,(R u71 Z1139 71),(R u120 Z2043 120),(R (R Z3263 u123 123) u125 125)⟩,⟨Z478,Z1427,(R u42 Z2335 42),Z3900⟩,⟨(R u70 Z677 70),Z1584,Z2486,(R Z3984 u26 26)⟩,⟨Z925,Z1827,(R u120 Z2836 120),Z4068⟩⟩,⟨⟨(R u70 Z275 70),Z1194,Z2214,Z3328⟩,⟨Z521,Z1497,Z2387,Z3924⟩,⟨(R u71 Z730 71),Z1637,(R (R Z2642 u113 113) u123 123),Z4002⟩,⟨Z957,Z1851,(R u120 Z2893 120),Z4088⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1346 u25 25) u59 59) u155 155),Z2233,Z3417⟩,⟨Z574,Z1528,Z2416,Z3944⟩,⟨Z777,Z1731,(R u120 Z2680 120),Z4020⟩,⟨Z1001,(R u6 Z1923 6),(R u122 (R u121 Z2981 121) 122),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4127,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u70 Z1944 70),(R u61 (R u57 Z3111 57) 61)⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R Z1371 u89 89) u123 123),(R u42 Z2239 42),Z3470⟩,⟨(R Z602 u5 5),Z1534,Z2422,Z3951⟩,⟨Z789,(R Z1745 u106 106),(R u120 Z2690 120),Z4029⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4146,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u71 Z1999 71),(R u61 Z3226 61)⟩,⟨(R u42 Z428 42),Z1404,Z2311,Z3757⟩,⟨(R u6 Z650 6),Z1570,Z2468,Z3973⟩,⟨Z894,Z1794,(R (R u54 Z2777 54) u56 56),(R Z4054 u26 26)⟩⟩,⟨⟨Z190,(R u71 Z1150 71),Z2059,(R u120 Z3299 120)⟩,⟨Z496,Z1462,(R u42 Z2348 42),Z3906⟩,⟨(R u7 Z703 7),(R (R Z1612 u64 64) u160 160),(R u122 Z2581 122),Z3989⟩,⟨Z933,Z1834,(R u120 Z2841 120),Z4075⟩⟩,⟨⟨(R u7 Z285 7),(R u120 Z1204 120),(R (R Z2222 u105 105) u123 123),Z3375⟩,⟨Z534,Z1511,Z2395,Z3929⟩,⟨Z746,(R u65 Z1670 65),Z2649,Z4009⟩,⟨(R Z976 u148 148),Z1886,(R u120 (R Z2906 u118 118) 120),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4132,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1043,Z1958,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1375,Z2254,Z3602⟩,⟨Z613,Z1541,Z2430,Z3956⟩,⟨(R u65 Z824 65),Z1763,(R u54 Z2703 54),Z4033⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4151,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,(R u71 Z2004 71),Z3247⟩,⟨Z450,Z1409,(R (R Z2325 u105 105) u125 125),Z3825⟩,⟨(R u70 Z664 70),Z1575,Z2473,Z3977⟩,⟨Z898,Z1799,Z2823,(R Z4058 u26 26)⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1156 71),(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),(R u120 Z3310 120)⟩,⟨Z504,(R Z1478 u125 125),Z2359,Z3911⟩,⟨(R u71 Z717 71),Z1623,Z2594,Z3995⟩,⟨Z945,Z1841,Z2846,Z4080⟩⟩,⟨⟨(R u71 Z301 71),Z1312,(R u42 Z2226 42),Z3384⟩,⟨(R Z551 u140 140),Z1516,Z2409,Z3935⟩,⟨Z758,Z1693,Z2657,Z4013⟩,⟨Z981,Z1895,(R u120 Z2910 120),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4137,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1053 u69 69),(R u7 Z1976 7),Z3158⟩,⟨(R u1 Z370 1),Z1384,Z2269,Z3663⟩,⟨Z622,Z1561,Z2437,Z3962⟩,⟨Z849,Z1775,(R (R Z2750 u118 118) u125 125),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4156,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R Z2034 u56 56),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z473 u106 106),Z1418,(R u42 Z2330 42),Z3896⟩,⟨(R u70 Z673 70),Z1581,Z2483,Z3981⟩,⟨Z907,(R Z1823 u164 164),(R u120 Z2833 120),Z4063⟩⟩,⟨⟨(R u70 Z272 70),Z1174,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3319⟩,⟨Z513,Z1483,(R Z2381 u106 106),Z3920⟩,⟨(R u71 Z726 71),Z1634,(R (R (R Z2618 u49 49) u59 59) u179 179),Z3999⟩,⟨Z951,Z1848,(R u120 Z2890 120),Z4084⟩⟩,⟨⟨(R u71 Z309 71),Z1322,Z2230,Z3390⟩,⟨Z557,Z1520,Z2413,Z3940⟩,⟨Z771,(R u42 Z1710 42),Z2677,Z4017⟩,⟨Z993,(R u54 (R u6 Z1915 6) 54),(R u122 (R u121 Z2976 121) 122),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4141,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u54 (R u6 Z1076 6) 54),(R u71 Z1991 71),(R u122 Z3197 122)⟩,⟨(R u65 Z405 65),Z1394,(R Z2275 u106 106),Z3696⟩,⟨(R Z630 u69 69),Z1565,(R (R Z2458 u64 64) u176 176),Z3967⟩,⟨Z873,Z1783,(R u54 Z2759 54),(R Z4049 u26 26)⟩⟩,⟨⟨⟨Z163,Z4161,Z163,Z163⟩,(R u71 Z1142 71),(R u120 Z2045 120),(R u120 Z3292 120)⟩,⟨Z481,Z1428,(R u42 Z2336 42),Z3901⟩,⟨(R u70 Z679 70),Z1585,Z2487,Z3985⟩,⟨Z926,Z1828,(R u120 Z2837 120),Z4069⟩⟩,⟨⟨(R u70 Z277 70),(R u120 Z1196 120),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨Z522,(R Z1506 u26 26),Z2388,Z3925⟩,⟨(R u71 Z732 71),Z1638,(R Z2643 u113 113),Z4003⟩,⟨Z958,(R Z1876 u5 5),(R u120 Z2902 120),Z4089⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1347 u59 59) u155 155),(R u42 Z2234 42),Z3424⟩,⟨Z575,Z1529,Z2418,Z3946⟩,⟨Z778,(R Z1741 u106 106),Z2683,Z4022⟩,⟨Z1002,(R u54 (R u6 Z1925 6) 54),(R u122 (R Z2998 u106 106) 122),Z4123⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
