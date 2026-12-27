import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2472047 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1076488969238724782) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3359079) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211743) (lf 126458870415456) (lf 35738356211743) (lf 35738356211743)) (lf 12691900403601495457864)) (node (node (lf 647175) (lf 7449862207) (lf 647175) (lf 647175)) (node (lf 102816082649251) (lf 12483338298) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 6376054815)) (node (node (lf 14429642899) (lf 3178785) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 12214255633) (lf 132503030833321) (lf 132503030833321)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3547567) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136309) (lf 125356540198966) (lf 66524279136309) (lf 66524279136309)) (lf 8855446076609906933904) (lf 62129722712165))) (node (node (node (lf 1597587) (lf 141303419314353) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3309935) (lf 127004935774371) (lf 127004935774371)) (node (lf 860289795624386718) (lf 138554169589866) (lf 860289795624386718) (lf 860289795624386718)) (lf 16711885013)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (node (lf 7315234853) (lf 15436128358) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 53332690018385)) (node (node (lf 14563942549) (lf 3457321) (lf 14563942549) (lf 14563942549)) (node (lf 33538930286643) (lf 15301640209) (lf 33538930286643) (lf 33538930286643)) (lf 14027432133) (lf 131407277777095)) (node (node (lf 14966579351) (lf 3490121) (lf 14966579351) (lf 14966579351)) (node (lf 12416622761) (lf 136351925076026) (lf 12416622761) (lf 12416622761)) (lf 48933972254741) (lf 110016824881924623630434348))) (node (node (node (lf 581639) (lf 206716306915384) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 3375481) (lf 26940786663433) (lf 26940786663433)) (lf 6644342851) (lf 68725987057741)) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 12214255623) (lf 7449485359) (lf 7449485359)) (lf 12101460473106039095364) (lf 141302345441489)) (node (node (lf 120407194837147) (lf 3375413) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 109962437656616) (lf 101716973625493) (lf 101716973625493)) (lf 14027448523) (lf 132506789404841)) (node (node (lf 6644080675) (lf 3539285) (lf 6644080675) (lf 6644080675)) (node (lf 35738222026805) (lf 123158724870216) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 1925307) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121808009) (lf 3383707) (lf 97318121808009) (lf 97318121808009)) (lf 55531042054213) (lf 139103322218701)) (node (node (lf 117108525670547) (lf 3326223) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 15301640199) (lf 16040583343) (lf 16040583343)) (lf 128107132035269) (lf 7181459523)) (node (node (lf 6241624093) (lf 3391803) (lf 6241624093) (lf 6241624093)) (node (lf 11437260579666835947542) (lf 117659824472116) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 62128917192781) (lf 8855486620552901755048)) (node (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 14631485526) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122060287959190) (lf 7584210991)))) (node (node (node (node (lf 286727) (lf 1657386792662171728) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 3506535) (lf 56627600613411) (lf 56627600613411)) (node (lf 4228341815) (lf 138553498501216) (lf 4228341815) (lf 4228341815)) (lf 14564384981)) (node (node (lf 9961593105864873607174) (lf 7382745150) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 13422862408) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3178789) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961228892078224) (lf 524305) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 5167996997) (lf 129757741613220)) (node (node (lf 4228112407) (lf 3490115) (lf 4228112407) (lf 4228112407)) (node (lf 35737953542185) (lf 136351656640566) (lf 35737953542185) (lf 35737953542185)) (lf 5704933395) (lf 59930565189709))) (node (node (node (lf 73733) (lf 8892402629997261095088) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3441009) (lf 100617059360931) (lf 100617059360931)) (lf 35738356228145) (lf 16711885001)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 16107217008) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 53332555735073)) (node (node (lf 828750302433935496) (lf 3195179) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33538661834773) (lf 15704342545) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 130857454854342)) (node (node (lf 53330676293663) (lf 3342667) (lf 53330676293663) (lf 53330676293663)) (node (lf 1116994424628740264) (lf 14362001472) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 12544182333624451366932) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 141303956054201) (lf 1630343) (lf 1630343)) (node (lf 89462576903014139050622984) (lf 3473785) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 12839366271999003951132)) (node (node (lf 10403111059) (lf 3260681) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 524295) (lf 4228243495) (lf 4228243495)) (lf 12101460473106039095304) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3506485) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442524820) (lf 123156577386536) (lf 103366442524820) (lf 103366442524820)) (lf 13893198023) (lf 136905372803301)) (node (node (lf 3422904355) (lf 3473751) (lf 3422904355) (lf 3422904355)) (node (lf 33539064504365) (lf 131954818023496) (lf 33539064504365) (lf 33539064504365)) (lf 52232641470535) (lf 9298240007368015970476))) (node (node (node (lf 1286277) (lf 68726792364093) (lf 1286277) (lf 1286277)) (node (lf 8560081976655523119240) (lf 1106053) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681115943859833552900) (lf 9298167940976811344076)) (node (node (lf 14295670933) (lf 3227925) (lf 14295670933) (lf 14295670933)) (node (lf 62125695688745) (lf 15704342535) (lf 62125695688745) (lf 62125695688745)) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 12684861595) (lf 3178813) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091751) (lf 126455917625396) (lf 105015777091751) (lf 105015777091751)) (lf 101553901350691461298487312) (lf 1925227)) (node (node (lf 88255274414894044227608580) (lf 3514795) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100906021045) (lf 128657222615126) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 7449960495)))) (node (node (node (node (lf 9518817198302440767492) (lf 1657386792527724592) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003266595) (lf 3441003) (lf 56628003266595) (lf 56628003266595)) (node (lf 4228309023) (lf 136354743648356) (lf 4228309023) (lf 4228309023)) (lf 136903762043081)) (node (node (lf 1302663) (lf 141303956250849) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 14362386518) (lf 3288703019) (lf 3288703019)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 7896026205551422750854) (lf 3162407) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 14227767313) (lf 3557187603) (lf 3557187603)) (lf 6241787981) (lf 61029808365607)) (node (node (lf 10805829787) (lf 3342661) (lf 10805829787) (lf 10805829787)) (node (lf 11511308765289750364200) (lf 116560715481146) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1744981) (lf 68727060930661))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3539313) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208975238779568176) (lf 14967070923)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 16912523388) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 12986944727638820388896)) (node (node (lf 972878685320429704) (lf 3326251) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 31339638464533) (lf 16643981329) (lf 31339638464533) (lf 31339638464533)) (lf 5436465223) (lf 1071984270166769830)) (node (node (lf 10805829789) (lf 3162451) (lf 10805829789) (lf 10805829789)) (node (lf 11584834534455804051498) (lf 15435874368) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 119311307415701) (lf 130307900350637))) (node (node (node (lf 7379454313395251101828) (lf 140754200232120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724719606218145800) (lf 3219847) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 139103322218715)) (node (node (lf 46731190509587) (lf 3260685) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 14227767303) (lf 11879702695) (lf 11879702695)) (lf 128106595147973) (lf 9445746396616225063072)) (node (node (lf 2214830107) (lf 3424567) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 136904835899561)) (node (node (lf 11476983971) (lf 3195229) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860061) (lf 14631469140) (lf 68723570860061) (lf 68723570860061)) (lf 12617996333166656897046) (lf 62129856929895))) (node (node (node (lf 1679517) (lf 1711436585126035516) (lf 1679517) (lf 1679517)) (node (lf 1400875) (lf 1187973) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 9298167940976408625308)) (node (node (lf 47830836371475) (lf 3227927) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446957) (lf 16643981319) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769480) (lf 1603340847750594628)) (node (node (lf 12684861589) (lf 3211583) (lf 12684861589) (lf 12684861589)) (node (lf 104465954168998) (lf 138550545711156) (lf 104465954168998) (lf 104465954168998)) (lf 132506252353743) (lf 61030076801067)) (node (node (lf 99517413499043) (lf 3309923) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 15034171488) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 53332287348809) (lf 132507192090855)))) (node (node (node (node (lf 1204359) (lf 132507057856721) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 3309933) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015844192430) (lf 136354877866086) (lf 105015844192430) (lf 105015844192430)) (lf 136904298930389)) (node (node (lf 1695903) (lf 141304157569248) (lf 1695903) (lf 1695903)) (node (lf 3288703013) (lf 15033475168) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 1843297)) (node (node (lf 12416458903) (lf 3326247) (lf 12416458903) (lf 12416458903)) (node (lf 3959840803) (lf 1785873) (lf 3959840803) (lf 3959840803)) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 10671579287) (lf 3375433) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297269) (lf 125356808634426) (lf 136901614297269) (lf 136901614297269)) (lf 51132995624981) (lf 68727060930605))) (node (node (node (lf 1105927) (lf 2039929) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 3473779) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11806208974138999439392) (lf 1810525)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 11274616839) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933166964805) (lf 141302345490593)) (node (node (lf 32437539397651) (lf 3244337) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 98967321215016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 128108608659657)) (node (node (lf 1335331) (lf 3391829) (lf 1335331) (lf 1335331)) (node (lf 11584834533905444192282) (lf 16912449600) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 120960776315028) (lf 132507057823949))) (node (node (node (lf 237573) (lf 2072811) (lf 237573) (lf 237573)) (node (lf 101716705222823) (lf 3441021) (lf 101716705222823) (lf 101716705222823)) (lf 55530505150531) (lf 121510733455517)) (node (node (lf 10182981046450943836164) (lf 3211535) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819226795) (lf 1785863) (lf 12819226795) (lf 12819226795)) (lf 114912455614601) (lf 6778806307)) (node (node (lf 4093911069) (lf 3178809) (lf 4093911069) (lf 4093911069)) (node (lf 34638307680295) (lf 102266661453876) (lf 34638307680295) (lf 34638307680295)) (lf 62127843434569) (lf 132506789159081)) (node (node (lf 55528088969251) (lf 3211615) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311917) (lf 128657088397396) (lf 68723839311917) (lf 68723839311917)) (lf 122610110881991) (lf 7584211047))) (node (node (node (lf 385041) (lf 17249050845) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 12080685108) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840344261) (lf 53332690001951)) (node (node (lf 10256777031044682629126) (lf 3244315) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 91882494649641645491191824) (lf 11274616849) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1486246156383649867) (lf 1603340847750348836)) (node (node (lf 1302559) (lf 3375425) (lf 1302559) (lf 1302559)) (node (lf 104465886920854) (lf 116560447045686) (lf 104465886920854) (lf 104465886920854)) (lf 132506252353737) (lf 13355929156955920744490)) (node (node (lf 125905692598437) (lf 3424613) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 16107913328) (lf 1564735) (lf 1564735)) (lf 66526963769429) (lf 131407411994799))))) (node (node (node (node (node (lf 286725) (lf 1974385) (lf 286725) (lf 286725)) (node (lf 8412526040113757855876) (lf 3408231) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592311) (lf 128657893703776) (lf 4362592311) (lf 4362592311)) (lf 123709622509781)) (node (node (lf 385055) (lf 901214) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 524293) (lf 129204361715875) (lf 129204361715875)) (lf 8412670170696942895236) (lf 12913153249393488019486)) (node (node (lf 12282224791) (lf 3211553) (lf 12282224791) (lf 12282224791)) (node (lf 797232803100295312) (lf 12215001142) (lf 797232803100295312) (lf 797232803100295312)) (lf 1053955576194228418) (lf 129757943210180)) (node (node (lf 2080595991) (lf 3359043) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558569) (lf 126456051843126) (lf 35737953558569) (lf 35737953558569)) (lf 8855446076609772716176) (lf 68727060930667))) (node (node (node (lf 1597603) (lf 132506789224625) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3342703) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356260921) (lf 136355548954736) (lf 35738356260921) (lf 35738356260921)) (lf 136904298930377)) (node (node (lf 270353) (lf 3195139) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 15704342533) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 53332690018337)) (node (node (lf 12416360585) (lf 3506473) (lf 12416360585) (lf 12416360585)) (node (lf 31339638579237) (lf 15302008932) (lf 31339638579237) (lf 31339638579237)) (lf 14832771277) (lf 131407277777063)) (node (node (lf 14966841503) (lf 3539273) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280873) (lf 138550948364346) (lf 136901614280873) (lf 136901614280873)) (lf 51132995510293) (lf 110016824868412175078228012))) (node (node (node (lf 1122439) (lf 206716306915384) (lf 1122439) (lf 1122439)) (node (lf 31338833174537) (lf 3408249) (lf 31338833174537) (lf 31338833174537)) (lf 5033746499) (lf 68725987057693)) (node (node (lf 82814444134824463330082835) (lf 3178761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 12214919222) (lf 3154468903) (lf 3154468903)) (lf 99135164195684672269221896) (lf 141302345441441)) (node (node (lf 120407060603027) (lf 3391797) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 116559507521576) (lf 103915996881045) (lf 103915996881045)) (lf 14027448519) (lf 136904835915977)) (node (node (lf 2886000675) (lf 3359063) (lf 2886000675) (lf 2886000675)) (node (lf 35738222026797) (lf 125357748158536) (lf 35738222026797) (lf 35738222026797)) (lf 52232775721031) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 1794235) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 57349) (lf 128105521160357) (lf 128105521160357)) (lf 55531042086981) (lf 139103322218653)) (node (node (lf 117110136283283) (lf 3522835) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 15301927012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107668906181) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3440955) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437233557518980268054) (lf 14631206964) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 62128917192777) (lf 9150634525732254580904)) (node (node (lf 55528894341157) (lf 3408225) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 123159664394326) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 118761685827734) (lf 7449960551)))) (node (node (node (node (lf 286739) (lf 1657386792662171696) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 3539303) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228341807) (lf 126459138850916) (lf 4228341807) (lf 4228341807)) (lf 123709622509769)) (node (node (lf 1302673) (lf 141304224751857) (lf 1302673) (lf 1302673)) (node (lf 1053944578930204834) (lf 14227767301) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 118208171532435) (lf 3195173) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 1187904) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 1062977070777794724)) (node (node (lf 6375596055) (lf 3178821) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023605) (lf 138550679928886) (lf 66524816023605) (lf 66524816023605)) (lf 5839151171) (lf 59930565189677))) (node (node (node (lf 172037) (lf 9445818464107209818288) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3457393) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 9150593986187843240136)) (node (node (lf 1319057) (lf 3260675) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 16643981317) (lf 12684992683) (lf 12684992683)) (lf 127008023044291) (lf 12986944728738600517712)) (node (node (lf 972865490509791368) (lf 3244331) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 29140480991253) (lf 15704662122) (lf 29140480991253) (lf 29140480991253)) (lf 15906611405) (lf 130857454854310)) (node (node (lf 53330676293661) (lf 3178833) (lf 53330676293661) (lf 53330676293661)) (node (lf 1531963) (lf 1785920) (lf 1531963) (lf 1531963)) (lf 12544200348022960848916) (lf 132507057873069))) (node (node (node (lf 9740061023700435124228) (lf 136904835801273) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724719606218145828) (lf 3506553) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624713411) (lf 12839492374438441746460)) (node (node (lf 84672462880915) (lf 3178765) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 1105984) (lf 7449468967) (lf 7449468967)) (lf 12101460473106039078920) (lf 9445746397716005191840)) (node (node (lf 837756402579759250) (lf 3522869) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101167217803412) (lf 125355600674856) (lf 101167217803412) (lf 101167217803412)) (lf 16040714443) (lf 132506789388489)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (node (lf 33539064504349) (lf 136352864600136) (lf 33539064504349) (lf 33539064504349)) (lf 47834326425623) (lf 9298226494919463764140))) (node (node (node (lf 1417349) (lf 208915598770268) (lf 1417349) (lf 1417349)) (node (lf 8560118005452542083208) (lf 139269) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 112713432342723) (lf 8265136760400524181660)) (node (node (lf 117110136348821) (lf 3277077) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 15704580202) (lf 62126769446959) (lf 62126769446959)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091735) (lf 128654940913716) (lf 105015777091735) (lf 105015777091735)) (lf 114912858317001) (lf 61030211084387)) (node (node (lf 95119098552483) (lf 3539297) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 131955757547606) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348821) (lf 7449927759)))) (node (node (node (node (lf 1204357) (lf 141303419363565) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 3457387) (lf 56628540137507) (lf 56628540137507)) (node (lf 96111964126363120197550110) (lf 138553766936676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14564384969)) (node (node (lf 1433735) (lf 1157563659344281824) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 1785861) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 1008928926708908190)) (node (node (lf 10805764245) (lf 3211559) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 14228267092) (lf 3959873587) (lf 3959873587)) (lf 7315529805) (lf 61029808136231)) (node (node (lf 10805829783) (lf 3211591) (lf 10805829783) (lf 10805829783)) (node (lf 11511308769138242404392) (lf 117660227125306) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 48933972369477) (lf 62129722662989))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3359091) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 11806208975238779568160) (lf 14967070875)) (node (node (lf 1543675923) (lf 3326211) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 1187847) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 141302345490653)) (node (node (lf 972878685320413320) (lf 3457325) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 33538661720085) (lf 16644186232) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 130857387475110)) (node (node (lf 15100813471) (lf 3227987) (lf 15100813471) (lf 15100813471)) (node (lf 11584834534455804051482) (lf 15704342592) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510330671253) (lf 139104127639757))) (node (node (node (lf 237585) (lf 136904768684216) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 3375485) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 123709890977949)) (node (node (lf 46732801122323) (lf 3293453) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 14228185172) (lf 12819243183) (lf 12819243183)) (lf 110514274869385) (lf 6913040483)) (node (node (lf 1946378261) (lf 3473719) (lf 1946378261) (lf 1946378261)) (node (lf 34638441930791) (lf 136350717116456) (lf 34638441930791) (lf 34638441930791)) (lf 8781650092566125297862) (lf 128108474212521)) (node (node (lf 93469629776035) (lf 3277149) (lf 93469629776035) (lf 93469629776035)) (node (lf 35738221977645) (lf 123159530176596) (lf 35738221977645) (lf 35738221977645)) (lf 12617969311018801217558) (lf 7584211051))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 58827831877675) (lf 11274616837) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 1826911)) (node (node (lf 47832446984211) (lf 3277079) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 16644104312) (lf 62126769446953) (lf 62126769446953)) (lf 8560262142083443753096) (lf 1603340847750594596)) (node (node (lf 14832345237) (lf 3277119) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168982) (lf 102266795671606) (lf 104465954168982) (lf 104465954168982)) (lf 123709085556937) (lf 13355938164705535475786)) (node (node (lf 125905692565667) (lf 3342691) (lf 125905692565667) (lf 125905692565667)) (node (lf 1135011022429913244) (lf 15302606948) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 66526963769431) (lf 132507192058063)))) (node (node (node (node (lf 1335431) (lf 141303419347153) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 3342701) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015844192414) (lf 138553901154406) (lf 105015844192414) (lf 105015844192414)) (lf 15101272277)) (node (node (lf 1695919) (lf 141303889133792) (lf 1695919) (lf 1695919)) (node (lf 4094042157) (lf 15301640197) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 53332690051161)) (node (node (lf 14563942551) (lf 3375401) (lf 14563942551) (lf 14563942551)) (node (lf 3959840787) (lf 1786001) (lf 3959840787) (lf 3959840787)) (lf 14027432139) (lf 1612345298024710182)) (node (node (lf 12819095707) (lf 3408201) (lf 12819095707) (lf 12819095707)) (node (lf 12416639145) (lf 126456320278586) (lf 12416639145) (lf 12416639145)) (lf 46734814781461) (lf 68726792429645))) (node (node (node (lf 73735) (lf 25233924184) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 3506547) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 53332555767885)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 11275395112) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 1270031589472165906) (lf 3260721) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464594523139899412) (lf 100066832859176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6375989319) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (node (lf 12819341499) (lf 116561655005256) (lf 12819341499) (lf 12819341499)) (lf 118761551593620) (lf 132507057823917))) (node (node (node (lf 368669) (lf 2072795) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 3473789) (lf 128105521160359) (lf 128105521160359)) (lf 55531042021443) (lf 123709890928845)) (node (node (lf 12147925139) (lf 3244303) (lf 12147925139) (lf 12147925139)) (node (lf 16040452267) (lf 1785991) (lf 16040452267) (lf 16040452267)) (lf 128107668906183) (lf 7181492323)) (node (node (lf 6241394717) (lf 3211577) (lf 6241394717) (lf 6241394717)) (node (lf 34638307680279) (lf 12080119860) (lf 34638307680279) (lf 34638307680279)) (lf 62128917192783) (lf 136904835670185)) (node (node (lf 55528894275619) (lf 3277151) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311901) (lf 131955623329876) (lf 68723839311901) (lf 68723839311901)) (lf 119311441649815) (lf 62129856897103))) (node (node (node (lf 647185) (lf 16980484285) (lf 647185) (lf 647185)) (node (lf 10994736874783114616866) (lf 12214255621) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377215173) (lf 6510338127)) (node (node (lf 10256777044238822162438) (lf 3277083) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 91882494649641645356941328) (lf 11275477032) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3408193) (lf 2214846491) (lf 2214846491)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (lf 8265082710607389065360) (lf 13355938164155175485482)) (node (node (lf 125906229469349) (lf 3457381) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244535) (lf 16644784248) (lf 35738356244535) (lf 35738356244535)) (lf 66526426865737) (lf 1080995317913796814))))) (node (node (node (node (node (lf 548869) (lf 62129856946257) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 131956428636256) (lf 4362592303) (lf 4362592303)) (lf 119311441764553)) (node (node (lf 647199) (lf 901182) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 1089600) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172895966150788) (lf 123710025195735)) (node (node (lf 14429708439) (lf 3277089) (lf 14429708439) (lf 14429708439)) (node (lf 1080961229026328720) (lf 12482723857) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1679437) (lf 129757943210148)) (node (node (lf 4228112411) (lf 3391811) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 128655075131446) (lf 66524816023607) (lf 66524816023607)) (lf 5839167571) (lf 62129722712141))) (node (node (node (lf 873787397950718084) (lf 9445818464107210014928) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3375473) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356260913) (lf 138554572243056) (lf 35738356260913) (lf 35738356260913)) (lf 15101272265)) (node (node (lf 401425) (lf 3219847) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 15704563818) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486189767) (lf 53332689952801)) (node (node (lf 14564139157) (lf 3522857) (lf 14564139157) (lf 14564139157)) (node (lf 31339638579221) (lf 15435874321) (lf 31339638579221) (lf 31339638579221)) (lf 15906513101) (lf 128108608413863)) (node (node (lf 8191210140627843104918) (lf 3162443) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711622837) (lf 13422362688) (lf 16711622837) (lf 16711622837)) (lf 12544200349672429731908) (lf 132507057873125))) (node (node (node (lf 1237127) (lf 141303956185305) (lf 1237127) (lf 1237127)) (node (lf 31339370061861) (lf 3424633) (lf 31339370061861) (lf 31339370061861)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 12482723847) (lf 4228243499) (lf 4228243499)) (lf 12101424440460528091144) (lf 141302345375905)) (node (node (lf 102815008776339) (lf 3424565) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 117659019165736) (lf 846777897163456660) (lf 846777897163456660)) (lf 14966989007) (lf 136904835915945)) (node (node (lf 3422871587) (lf 3408215) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026781) (lf 126457259802696) (lf 35738222026781) (lf 35738222026781)) (lf 52232775720983) (lf 9298240007368016167116))) (node (node (node (lf 1417361) (lf 138554170359994) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 1105925) (lf 128104447385737) (lf 128104447385737)) (lf 97926090784102505085681668) (lf 139103053717709)) (node (node (lf 12147990677) (lf 3178773) (lf 12147990677) (lf 12147990677)) (node (lf 1450033) (lf 15435874311) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3506491) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835849238) (lf 123157382692916) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 101553310987325458780586000) (lf 9150666052579047833768)) (node (node (lf 88253503491431971867082756) (lf 3440993) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916399665325) (lf 125358687682646) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 61030076833839)))) (node (node (node (node (lf 548883) (lf 13577312605488510795824) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 3359083) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228341791) (lf 128658162139236) (lf 4228341791) (lf 4228341791)) (lf 136904298930391)) (node (node (lf 1433745) (lf 141304224751841) (lf 1433745) (lf 1433745)) (node (lf 1053944579064422562) (lf 14228168788) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 118209782145171) (lf 3227941) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 13422362641) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 1892455)) (node (node (lf 6375858207) (lf 3195205) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 12482773050) (lf 66524279119913) (lf 66524279119913)) (lf 5839151123) (lf 68726792478797))) (node (node (node (lf 303109) (lf 9445818464106941382832) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3482023) (lf 127005875298467) (lf 127005875298467)) (lf 35738356162593) (lf 14967087323)) (node (node (lf 1450129) (lf 3285391) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 16644087928) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 12986944728738600517664)) (node (node (lf 972878685320429716) (lf 3260715) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 33538930286629) (lf 16107044881) (lf 33538930286629) (lf 33538930286629)) (lf 8707854109071898132676) (lf 1071984270166769830)) (node (node (lf 10625612834976808796176) (lf 3211601) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 34638710399027) (lf 15033172032) (lf 34638710399027) (lf 34638710399027)) (lf 12544200349672429617172) (lf 139104127639781))) (node (node (node (lf 9740205138888510980100) (lf 140754200363224) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10920688686960707141640) (lf 3539321) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 13422362631) (lf 7449600047) (lf 7449600047)) (lf 114912455614661) (lf 9445746397716005126304)) (node (node (lf 981871590655615122) (lf 3359031) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103366241058964) (lf 126455112319016) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 132506789388457)) (node (node (lf 11208532131) (lf 3539287) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 138551887888456) (lf 68723570860085) (lf 68723570860085)) (lf 52232641372183) (lf 9298240007367613317292))) (node (node (node (lf 1679493) (lf 208915598770236) (lf 1679493) (lf 1679493)) (node (lf 8560118009301034123400) (lf 1187845) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111478853827) (lf 9298167940976811344028)) (node (node (lf 7822230220957683957892) (lf 3162391) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 16107044871) (lf 35737416605737) (lf 35737416605737)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 12684894365) (lf 3309885) (lf 12684894365) (lf 12684894365)) (node (lf 101717107859607) (lf 131953475846196) (lf 101717107859607) (lf 101717107859607)) (lf 123709085573321) (lf 61030211084331)) (node (node (lf 99517145063587) (lf 3195235) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 136353804124246) (lf 139100905971869) (lf 139100905971869)) (lf 48934106603593) (lf 7449927727)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 3178861) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 128658296356966) (lf 105015911309487) (lf 105015911309487)) (lf 16711885015)) (node (node (lf 1695879) (lf 141304157634800) (lf 1695879) (lf 1695879)) (node (lf 4094009387) (lf 1785989) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 1008928926440472734)) (node (node (lf 12416376981) (lf 3227943) (lf 12416376981) (lf 12416376981)) (node (lf 3691405347) (lf 14362001425) (lf 3691405347) (lf 3691405347)) (lf 6241755205) (lf 1612349146651181126)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (node (lf 101717107974313) (lf 14631256122) (lf 101717107974313) (lf 101717107974313)) (lf 48933972369429) (lf 62129722662957))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 3391859) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 11806208975238779502624) (lf 14698504347)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 1105937) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 123710025212065)) (node (node (lf 1269787) (lf 3178801) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 16912449553) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 132506789404901)) (node (node (lf 15100813469) (lf 3277139) (lf 15100813469) (lf 15100813469)) (node (lf 11584834534455803985946) (lf 16107044928) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 120960776315076) (lf 139104127639725))) (node (node (node (lf 368657) (lf 1153058409375531192) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 3391869) (lf 97318121824421) (lf 97318121824421)) (lf 55530236715075) (lf 121510733455565)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 14362001415) (lf 16040468655) (lf 16040468655)) (lf 119311039013063) (lf 7181475939)) (node (node (lf 6241361947) (lf 3506487) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930775) (lf 138549740404776) (lf 34638441930775) (lf 34638441930775)) (lf 1712209) (lf 136905372803273)) (node (node (lf 1351717) (lf 3342685) (lf 1351717) (lf 1351717)) (node (lf 35738221977629) (lf 125358553464916) (lf 35738221977629) (lf 35738221977629)) (lf 12617996333166656798742) (lf 62129856929871))) (node (node (node (lf 918828892453732484) (lf 1711436585126035516) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 11275378728) (lf 58827831894059) (lf 58827831894059)) (lf 125908377182403) (lf 53332690001999)) (node (node (lf 47832447049751) (lf 3162395) (lf 47832447049751) (lf 47832447049751)) (node (lf 91880723694654925561987088) (lf 16912449543) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 1603336999258325028)) (node (node (lf 14832607389) (lf 3309887) (lf 14832607389) (lf 14832607389)) (node (lf 101167352037526) (lf 12214337590) (lf 101167352037526) (lf 101167352037526)) (lf 132505178579145) (lf 13355938164705535475754)) (node (node (lf 125906229436579) (lf 3375461) (lf 125906229436579) (lf 125906229436579)) (node (lf 1135011022429847708) (lf 15436824678) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526426882121) (lf 132507192058031)))) (node (node (node (node (lf 1597575) (lf 141303419347121) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3162479) (lf 96218610196643) (lf 96218610196643)) (node (lf 105015844126878) (lf 131957099724906) (lf 105015844126878) (lf 105015844126878)) (lf 136903762026697)) (node (node (lf 927837191354318982) (lf 1157563659344281824) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315267629) (lf 15301910628) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 14564139159) (lf 3408169) (lf 14564139159) (lf 14564139159)) (node (lf 92484965266054652776169490) (lf 15033171985) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 14966579355) (lf 3424585) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 128655343566906) (lf 136901614297257) (lf 136901614297257)) (lf 51133264076869) (lf 68726792429613))) (node (node (node (lf 188423) (lf 25233924152) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 3539315) (lf 26940786663461) (lf 26940786663461)) (lf 5033730115) (lf 68725987057749)) (node (node (lf 3422740499) (lf 3514795) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 12080021511) (lf 3288719399) (lf 3288719399)) (lf 48933703852103) (lf 141302345474265)) (node (node (lf 1270046982769172498) (lf 3309873) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 11363464596172608667668) (lf 102265856147496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7449731143) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3473749) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844155546) (lf 117661166649416) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172) (lf 139104396091597))) (node (node (node (lf 630813) (lf 2072763) (lf 630813) (lf 630813)) (node (lf 128104447402121) (lf 3506557) (lf 128104447402121) (lf 128104447402121)) (lf 46734412161093) (lf 139103322218709)) (node (node (lf 14295408787) (lf 3260687) (lf 14295408787) (lf 14295408787)) (node (lf 12819226791) (lf 15033171975) (lf 12819226791) (lf 12819226791)) (lf 128106595147913) (lf 6913024067)) (node (node (lf 4093878293) (lf 3227961) (lf 4093878293) (lf 4093878293)) (node (lf 34638307581975) (lf 109963242962996) (lf 34638307581975) (lf 34638307581975)) (lf 53331750395977) (lf 9150666052579048063176)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 136353669906516) (lf 68723570810925) (lf 68723570810925)) (lf 122609976533143) (lf 62129856897071))) (node (node (node (lf 253959) (lf 141304224522429) (lf 253959) (lf 253959)) (node (lf 96218878664867) (lf 12214902838) (lf 96218878664867) (lf 96218878664867)) (lf 125908377247941) (lf 6510338079)) (node (node (lf 10671546515) (lf 3391773) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 12080021521) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3440961) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558581) (lf 14631223350) (lf 35737953558581) (lf 35737953558581)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 125906229502117) (lf 3506533) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 16913219708) (lf 4362592315) (lf 4362592315)) (lf 66526963769417) (lf 1080995317913796782))))) (node (node (node (node (node (lf 155655) (lf 62129856946225) (lf 155655) (lf 155655)) (node (lf 30239321546787) (lf 3457383) (lf 30239321546787) (lf 30239321546787)) (node (lf 4362592287) (lf 136354475212896) (lf 4362592287) (lf 4362592287)) (lf 136903762043093)) (node (node (lf 647215) (lf 770110) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 13422362629) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 123710025195727)) (node (node (lf 14429905047) (lf 3326241) (lf 14429905047) (lf 14429905047)) (node (lf 1080961229026295952) (lf 12483436602) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 5436448843) (lf 127558718357668)) (node (node (lf 6375596059) (lf 3457347) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136297) (lf 131953610063926) (lf 66524279136297) (lf 66524279136297)) (lf 5704933443) (lf 68726792478821))) (node (node (node (lf 1089541) (lf 9445818464107210014896) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3408241) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260897) (lf 138555109113976) (lf 35738356260897) (lf 35738356260897)) (lf 16711950553)) (node (node (lf 663569) (lf 3227907) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 16107044869) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 53332555800609)) (node (node (lf 14564139169) (lf 3162411) (lf 14564139169) (lf 14564139169)) (node (lf 33538661834789) (lf 15436226662) (lf 33538661834789) (lf 33538661834789)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 1318945) (lf 3195211) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 14227767360) (lf 16711622825) (lf 16711622825)) (lf 12544200349672429731860) (lf 139104396091627))) (node (node (node (lf 1368199) (lf 141303956185273) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 3449251) (lf 26940786647049) (lf 26940786647049)) (lf 97322144410151951708749891) (lf 68725718556701)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 12483354682) (lf 7449468971) (lf 7449468971)) (lf 12101460469257547055112) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3473717) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 14631108648) (lf 103366442524836) (lf 103366442524836)) (lf 16040730831) (lf 128108608430249)) (node (node (lf 6644097059) (lf 3424599) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311931) (lf 128656283091016) (lf 68723839311931) (lf 68723839311931)) (lf 48934106488855) (lf 9298240007368016167084))) (node (node (node (lf 1679505) (lf 2072701) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 1089543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 139103053717661)) (node (node (lf 14295474325) (lf 3195157) (lf 14295474325) (lf 14295474325)) (node (lf 35737416622121) (lf 15436144742) (lf 35737416622121) (lf 35737416622121)) (lf 128107668971721) (lf 1876069)) (node (node (lf 10537361557) (lf 3522875) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579116744491030) (lf 125356405981236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 101553901283135817486237712) (lf 9150666052578913616040)) (node (node (lf 88255274378863047984037892) (lf 3490145) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103916399665309) (lf 126458199326806) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062) (lf 7449960527)))) (node (node (node (node (lf 548899) (lf 1657386792661942320) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 3391851) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228309039) (lf 131956697071716) (lf 4228309039) (lf 4228309039)) (lf 15101272279)) (node (node (lf 1695889) (lf 141304224686305) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 14362001413) (lf 1417261) (lf 1417261)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 118209782210711) (lf 3309861) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 13422960712) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 86441664369572614550798358) (lf 3227973) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023593) (lf 109963645616186) (lf 66524816023593) (lf 66524816023593)) (lf 12470386349580669698066) (lf 68726792478765))) (node (node (node (lf 565253) (lf 9445818463007429755056) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3506545) (lf 127005875364007) (lf 127005875364007)) (lf 35738221944865) (lf 14832853147)) (node (node (lf 1712273) (lf 3293443) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 16912449541) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 12986944728738332016672)) (node (node (lf 972878684649324680) (lf 3309867) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 33538930286613) (lf 16107315312) (lf 33538930286613) (lf 33538930286613)) (lf 1695823) (lf 127558852591782)) (node (node (lf 10625756950164884652048) (lf 3342673) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 34638710399019) (lf 15301640256) (lf 34638710399019) (lf 34638710399019)) (lf 121510599237829) (lf 130307900350669))) (node (node (node (lf 13490266249) (lf 140754200363192) (lf 13490266249) (lf 13490266249)) (node (lf 10920724715757726105608) (lf 3187075) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 111063963566275) (lf 123709890977997)) (node (node (lf 29139004465171) (lf 3244301) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 13422878792) (lf 11879702699) (lf 11879702699)) (lf 119310502125765) (lf 9445746397715736690848)) (node (node (lf 1286173) (lf 3408183) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 128654135607336) (lf 846777897163456660) (lf 846777897163456660)) (lf 16040714439) (lf 136904835899593)) (node (node (lf 11476967587) (lf 3178841) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860077) (lf 117661971955796) (lf 68723570860077) (lf 68723570860077)) (lf 12617996333166656897094) (lf 1957999))) (node (node (node (lf 1417373) (lf 208915598639164) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034107016) (lf 1089553) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907571876035) (lf 9298167940976811278492)) (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 16107233392) (lf 62125695672361) (lf 62125695672361)) (lf 8560262138234951729288) (lf 59930162274341)) (node (node (lf 14832378013) (lf 3162431) (lf 14832378013) (lf 14832378013)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (lf 132505178595529) (lf 59930565173291)) (node (node (lf 125905424130211) (lf 3228003) (lf 125905424130211) (lf 125905424130211)) (node (lf 851282596235411612) (lf 138552827412566) (lf 851282596235411612) (lf 851282596235411612)) (lf 66526426882133) (lf 110620845065368920025317422)))) (node (node (node (node (lf 1597573) (lf 141303419347177) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 3195245) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 131956831289446) (lf 105015911309471) (lf 105015911309471)) (lf 123709622493385)) (node (node (lf 1433759) (lf 141304157634784) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 15033171973) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 1004422578034032798)) (node (node (lf 14563860629) (lf 3309863) (lf 14563860629) (lf 14563860629)) (node (lf 3691405331) (lf 14362484822) (lf 3691405331) (lf 3691405331)) (lf 7315497029) (lf 1612349146651181094)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (node (lf 12416639157) (lf 123157785346106) (lf 12416639157) (lf 12416639157)) (lf 51132995625029) (lf 68727060930637))) (node (node (node (lf 1613957) (lf 203416228479026) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 3424627) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 11806208975238511067168) (lf 999920078253801626)) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 1187975) (lf 15906349229) (lf 15906349229)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 17044376608787) (lf 3211569) (lf 17044376608787) (lf 17044376608787)) (node (lf 11363464596172608782356) (lf 16912621692) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 136904835916005)) (node (node (lf 1008894837821505680) (lf 3375445) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 11584825526706189451290) (lf 16643981376) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 990910679573102740) (lf 139104396091621))) (node (node (node (lf 630801) (lf 1153058409375531192) (lf 630801) (lf 630801)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (lf 46734412128323) (lf 139103053766869)) (node (node (lf 10182836931262867980292) (lf 3162383) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11745452199) (lf 14362402902) (lf 11745452199) (lf 11745452199)) (lf 128107132035271) (lf 6778806339)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (lf 53331750412361) (lf 136905372803241)) (node (node (lf 29139809902627) (lf 3162463) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723839311925) (lf 126458065109076) (lf 68723839311925) (lf 68723839311925)) (lf 12617996332616565440534) (lf 62129856929839))) (node (node (node (lf 253969) (lf 17249050861) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 12080021509) (lf 58827831861283) (lf 58827831861283)) (lf 117111747322053) (lf 6510338135)) (node (node (lf 10256632915856606773254) (lf 3195163) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 91882494582086001678942224) (lf 16912539772) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1486230763086635074) (lf 13134568224772871192612)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 855785096552431766) (lf 109963377180726) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353741) (lf 13355938164705535279146)) (node (node (lf 99517413531813) (lf 3391845) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135011022027194524) (lf 15705260138) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 53332287332425) (lf 131407411994831)))) (node (node (node (node (lf 1335443) (lf 141303419314385) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3285391) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015575691422) (lf 136355146301546) (lf 105015575691422) (lf 105015575691422)) (lf 14564368585)) (node (node (lf 1187857) (lf 3162371) (lf 1187857) (lf 1187857)) (node (lf 4094009381) (lf 15435874309) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 12416458901) (lf 3424553) (lf 12416458901) (lf 12416458901)) (node (lf 1482805) (lf 15033573472) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 13208364209366475784230)) (node (node (lf 12819095703) (lf 3457353) (lf 12819095703) (lf 12819095703)) (node (lf 16711622839) (lf 131953878499386) (lf 16711622839) (lf 16711622839)) (lf 51133264076821) (lf 110016382146554406048989228))) (node (node (node (lf 319495) (lf 206716306915384) (lf 319495) (lf 319495)) (node (lf 31339370061863) (lf 3252619) (lf 31339370061863) (lf 31339370061863)) (lf 5570601027) (lf 53332555767837)) (node (node (lf 5570224147) (lf 3547567) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 12080701492) (lf 4228259887) (lf 4228259887)) (lf 44535120437257) (lf 141302345474209)) (node (node (lf 87421711769747) (lf 3195187) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 11274813480) (lf 103916265447589) (lf 103916265447589)) (lf 7449862223) (lf 132506789404873)) (node (node (lf 3422855203) (lf 3490133) (lf 3422855203) (lf 3422855203)) (node (lf 1548349) (lf 14631370824) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 139104396091565))) (node (node (node (lf 630829) (lf 1925339) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 3539325) (lf 101716705222821) (lf 101716705222821)) (lf 55530505183301) (lf 123709890928797)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 15033491552) (lf 16040452263) (lf 16040452263)) (lf 119311039013061) (lf 6913024035)) (node (node (lf 6241361941) (lf 3359035) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947558) (lf 116560312827956) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 62127843418185) (lf 9150666052579048063144)) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810909) (lf 138552693194836) (lf 68723570810909) (lf 68723570810909)) (lf 122060287959238) (lf 7584211023))) (node (node (node (lf 385031) (lf 1153060608667254972) (lf 385031) (lf 385031)) (node (lf 129204227498147) (lf 12482723845) (lf 129204227498147) (lf 129204227498147)) (lf 7822338331541218279556) (lf 6376054863)) (node (node (lf 12282159251) (lf 3359007) (lf 12282159251) (lf 12282159251)) (node (lf 132503030849705) (lf 12080783412) (lf 132503030849705) (lf 132503030849705)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3522881) (lf 4228128799) (lf 4228128799)) (node (lf 31339772813353) (lf 123157516910646) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906966672) (lf 1941613)) (node (node (lf 6641602578041397330052) (lf 3539301) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356211759) (lf 125359358771296) (lf 35738356211759) (lf 35738356211759)) (lf 12691900407449987498068) (lf 1080995317913600174))))))
set_option maxRecDepth 524288 in
private def p2472047 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c3574cd5805e00a46c48745150e335454f4dcb867a0f5c1e08dca9b8f00bc0148923117a268444385cd098d35464488aa7111a2abc017802d005235ac660839910a60fe41028d7914e6093c6a8891d153e22dc39b89f71b8d38261fc8d809c0f0fe44434e05953e376454d4e0386f62142700c9b914ae278a6ffc94313720ce441a85a89bfb34042614d43916e26e46a14dfb889212c26fcc3f908060dcc53d4df78ce6179a6faca871be7158c2654df18732214a6f7cdbf1bb137b63dc80749bd7341c54b4925917e24926f4c7a51051379e3ec88829bcb1fac4414de3948e247a6f0c1a305ba10726efca9f0e4a178a6eec33d1bb7374c4374dd9805e00b46784dd7840a093a6eac47b0e051efe3de87be9ba731344a24dcb94fe21745574cd59b96124c66a8a089b6718f46d98d6c9ba331344dd4dcf8fb2373636987149b970814113875b0ea22a7c5438a9b09263726369871a9b8f2a6c3c886f89b8b35b45454dc38da61f6438b4dc1844e1caa6dfcd9d123936f62618a869b77129c3944db9844e347a6dbc2dd013936d645c89e49b6726fc43788bd14b936c639e884c9b5f122438a4dad873221426d5cda312f536a633d8da78d5e369629a88829abf00b4014875b1abd3486690883c9b47295c4a14da18ac62a9a6cfc6850bc1367652b89f68f7f1efc03a4d9b98ca246a6cccd4d110e2a7c3398d97894e179238fc7e30e3d36464a68a6112f132e61028cb91b21365645c8a4491eb293c47a4d93948a291c4be4d8f8e7a1d5c6c78a9e9b232a7c3ad8d8f841e29ca6c6c8b9148a20f26c5c4a7041e2a7a6c4c75b1a15361e443853f110923de52888f69b0b00b4014820f04a62a7c179873d154d360e3c88cb09b0319dc4434d7f8b9e14f44414d7d8fbe220a6bdc3430e1135d6016802b07ae0cf44a18d75128935e61138d779a9a2a7a6b6c02f005635b26bac8b7117225ec52c88850862201c4364d73844e2a7a6b8ca49140e1c5a6b7c47d00e935b62c285a89ad70e641b94d69878e21ba6b3c8bb1241359641b894114c228ca6b1c4710b6935863e180749abf093c5394d5d8c7a16b26adc6731105356625585e69aaf290c6aaca5714a9354e30388509aa30e646a688509a9f089c1ba4d4d912222143ec8aa69a971cdc4294d35929a230469a4d498c2221326a3c02d00560c2c19c835f1a8b31944a04d438b5a18f46a0ca9310b62aba69fc9f70e2e34f645b8a029a7719cc2f04d3994e634de0168029198f331c1274ced99da248269ac91b049d34ce34885e69a6319cc4434d2f8f9e1caa696c39d06e9252e45f894a9a57183465e4d299372349e45b8d25948620fa691c8411a43290c52b89430671347e1ca83749a3b22f44df4d1b8912178a68cc6f51a2f16a468ac9fb145a26f2689c9bf1a2327a44a44d0f9336343652b89b89a170e8c4294d099912251a683c5e10d0a2a4a682c7b70e09340e32e85b49a0312242f34cff8fb2221267bc6d319ed330e017802919862a1c4208a491176267c26384890e5d33f63c88a9a99f71c5467cccb5148133de017802d0dea325c4204cf5948a291c5144cf389221c52678c6d30de933be4cf8ced945a2922001ca6b0006298c044821b11b633ae51f891499d30ec44afc8c112bd339e6728378998f331c4904ce594da299420b84150139338e1868ce1805a00ac19c4cdf894e332266ec47b09e5336e669892299b3022466788d899af1cdc4264cd5898e334e45e89a0998f22ec5248842998700bc016802b1986129c5218cc9116e2a2c4dc89f70b5220c437a8cc699a318744264ccf914a23dc09d4ccd894e1cba4caca3f1329330e65c8cc29997124c2634cc98c0a178a663ca9b0e721cba662c841192b32544a14cbb805e00a465d4cc390862aaa660c39906e932fe39e8cbd9122213265dc4c70a62132a65cc4a70e861cba496ca1f125932de18683cd066932d65308a009967118437a4cb18da61bca657c0e9074a21f41a44cad8c0e1782655c9a5149e262a654c7070e0a14a43dd8074994f1c1c382852908fd327e2a78c9e994b1b543c0877499471fcc04e4ca18daa1e1c3b94a0d94a629845064c9f85c2027264ec6d50ef5326e3e88c0099332804530891a992f27dc64aca571485324e41e8c0699230d7c38b8c8f92a6281e5168a06842b084c10a8c5398a60042646c0cd0b4d322e0ea8708991322ec4fd4c87841e0d7a640cc81138532162f485df1851320e45b8943066d320646089b698d700440f18c6a98ff184c2f14c7d80c206bc4668a51120531ee46c8c7980c231de45288cc98eb1f4438b4c739142034c638c89f002131be06a8c6d802231ae030889f149e232a634c35f18cf2904632ca611299318e2e78c619386317e4608a4110751ed650087148f671ed43d9807498bb10244424c5b8f2231661eb886c98af129c2ef4c5588c22f02629c0891146294446c4c5191b20222627c86b189b22e452c4c4b946629845204c498446027405480ab188f0e6c0984c45820e178a621c2270e5d310607485ba987f0e1441f4c3d87162dd261dcb7518730e3c59d4c378bd230a42da847b186b30d45f185fd177930d62f985f5178130ce5bb85f516f530c66178b7507162d5a617c381070a2d6a616cbe50be62ffa614cc2918562f3c2f98bd2985717e42f78be298532f745f685eb180d) (ReplayFast.packedGroup 6 0x29ec1d08a7301de00b401480e90b72178c2f0883d0d66292454b88bb0bfa24845438d8b049d10a61d2884e86af2aac2ff8357085223b4701492394f61c6c48fc20506e923b601780290bd2188431486270c2a2a2c5438a97151e357c6b648bd9182270c2e7442986f6213a1abc5ff15560d5c45e8a83071229cc3a887450eb61d5c54d8a9f150e2a9c6ec89f713f222dc45c8a2714b2316c557888d152e1f642b1880f0852366245eca8306f60e4454788530bd2188431486271aee2a2c5438a97137222dc4f188bd155e222c55385631c5e19dc21586ae917b0f5c6d943918c2a214a1abca770bfe2aac1c88a8306f6247c42280ef14da29940168029004e0d5c53d8d6b19820fe410288bd154e23b453982f3049a247445b89b913ee36145438051025e03a454585ed1ad923b64228d891af2335454385f1152d22f63ab8d3e86af0d5c1c18a730ea21d146c48a9b153e2a1c36984931bb2388c38d439195062a3c55585ff06f629dc48f884501de29b4532802d0052009c0008a63129229ec07d8d6b198223b410288a112b20e4411d8d3f154e0bcc126891d124622dc45e89f7134236145438051026232bc54b8d758d721782657caa7005e00a46ba8caf1516158c2fb84ca9b0b1d3c3a18e049aeb1a6444c4d3f908a03bc5368a65004e22443aa8051026204bc0b58195036d25261c18a730eae34fc553491f90a618545478e31150517fe55585ff123e29dc6ba8a8f129200bc014884f10a217a431486271aee2a1c54b8d5f937226f445b88bb133627ec6d084ca929300b4015839f074e29ec5418a7306160ce44a18949116e22f448e89bf1abe21346bbc5e90c4237126bac61510a2185448f8a77005a00ac1cf83a714f62a0c539830b0672250c45b891d109a357e01680291b09351e0cb81b68bff2aac48f8a7701de17fc6a38d5f152e22344488a83155e2a9c6fc8d749abf2a0c48f8a77005a00ac6bb8d5f0c4218a45458a871ada37746c789bf116e2abc45e89e311162524553833d0ac638bc33b84270d5d357e4e78a7b1aee351c48f8a7710a636f44458aa701de00b4014837306ea0fe41028d991abe29cc5438dc7049d36f634c8e329aef351c2f485f1150e214c3ad87550e9e1d0c5398aa715362a7c6ec8dbf1b79351e48f8a77073e0e9c4238a7b150629cc2018d47110a081410787cf0e562a7a4e7c6771c4d17fe555891f14ee03bc54786151c5a17fc6f58d771516273c5578d8f1505273e6bb8a8b1bba22dc4cd802f0052222c4298aa7139e37d26eec02f005a00ac6ff4d8f87ae18f46ee4d77805e00b40158029195a178c42984890a9a273c54384c7133622dc4a1833919ca32e61858a7a8bff2aac5478e2d0c2a03bc42985ff139e2a1c2fb8dea939f357c1028cb90c030dd453d45ff95562a3c30a8e2d10a600045318601152e17fc44689cf150622846c788ed01f5180654780ef15562a2c65686151c5a247c53b88530c0235dc5414601951e03bc5558a8b195a18542f1854d091200bc014800114c629ec07d88ed1142273c3008ce51286251c45b88bb133627ec2628da19c4a3682672cce314fe33941b94e33805a00ac557889907ae3894684833c9bbb00b40158ddc9c5b1854077839f14f6377e54185e11aef19cc71349c7948e271a48fc91f1505354664085ce9a9b29844e1491f923e35340778ddf074a38bc4284d4d923e354471880ef005a00a46ef8e2d111a22446a68aa714e60bcc1298dc7150e1d0c6bb4e31874a03bc6ef88531c5f189c716cd81152d35466a885e91c570e944284d518bd2247c1d280ef1c5629ec6608d5110a6081454b8d5f0be22a1a715c91f1c531714713c403110d36166c2824e9bdf0e944294dbd805a00a46de4ddf87f2100c6b58a7a923f247c5414dbd85e6094a48fcdef151e0e9430a885110a603bc0008a63123e29ec07d8d6b198223b41fc820511422404713888b154e33fc6ef491f81de00b40148d8f0806222c4468aa7152e34fc53982f304a6247448f8923116e22e445e89b912fa26844438dbd086d37be6f78a829a7f1d443a28d9915362a7c1ae86d30fb234fc6ec4e23996a27d26f7ca8f074a1854429885101de00045318e2314f603ec6b58cc111da0fe410288a11202357c5438e27074a1854428888d195e2a5c2fb8a8a9abf1d3c3a18def1abd389e02c8a6b005a00a46a68a73049e247448f88b7117227dc4be8e25154e22641798699086e05f40d74e258e7a1d247024e23874a18544298e2310a132be1d2861510a203a465785b89c47100c01680291b1e222c4468aa7152e366453982f304a6247c45c897d110e1a8c21b4d998e8a33fc54f4d8f880618540778a6d14ca00b401480271a9a29cc6c78aa711320bcc129891f117225f46cc843700a2069c0984d8f805a00a46c7873d0e92093c6f7ca9f1bde2a6a6a6c7450eae2a7c6a688989c431f6444185cd0e29387e044841311ba287c4b94e1d840a1c7270dc1fb0e9a1c123dec3ed07d61ef270cc6db1c2f124c38a4d23805a00ac1858d229c2b07ec3a68e138f4a1c12708caa7111e2a5a6d2c5331b491ef63de807493af293c4eb4df3805e00a46f94d5d805e00ac6ae4e0f841e34da6dec02f005600a433986a50d3e16b454585e10bce18142448dbc91c3022445a88e0915b237445689db0d0538361e683b29c17)) (q (ReplayFast.packedGroup 6 0x5bc293807503ee0d2a535c38514f517fe000837b01de18242f085ff14ee03a453586b9025935de2638d47933e22ec524883a8bff00042ff835694d703bc30485e100020dec53680e9025a29ac2dc42fd80020d5c17e8d269a6f1a2c25185e485fb0d5c17e8a8b0bf62a1c2f78a8f0bf22a5c2f4800106f603bc6bb42fd8bd200041ab82fd151e17d45438ce5009e349e539838f150533961bd835701de339409742fd8bd200041bd835705fa29cc1c68d8514ed0bf607785e90bc200041bd835705fa1ae40968ce581d21b1653b85ff87162a0a17ec0ef0bd234dc2f0400186ae000453b82fd0bfe2a2c6938ddc8bff000453b85ff0d8a351c53949238fe61ca2362c5ff06ae000453b82fd1a4629ec077802d00561b14547883f1482290c46088b71402250c19c833d10660dd41b9822707f22a0c54f83d71b0238847088aae8d8b0d5c0008a771a4629ec07786090bc617842a68cc501de33922ffc357000229dc17e8d2314f600b4015839b150629cc2e38a8f107e23b45218aa7116e250c19e83d7155e223c54b86771bfd171e07786090bc219cc6ff42fd800229dc1ab80ef14da299401385e90bfe2a3c2f785f30bea171c5458a97150e383c0278df9026204bc0b581b30d8a03744918a9f0e8e13cc278844908ee12940128075013a088417e826c92470d5c077802d005620f45208a43118222dc5008943067220cc18589229c1f17fc54785c5000229dc5398dff86ae03bc016802b005220f45218a49116e22ec4a189210672093c185820514f637f670383789bf30d5c0168deb80560e6c53d830b1a41377e4a188b71b1f290c41e49598efe1c0a2ffc5e906ae03bc2ff89589a8f0d5c077802d005600a441e8a43149222dc45d894312420ce4127830b040a18022ffc5e906ae000453b80ef14da2994017802d0052178c2f084890ce615346738a730bfe351c35c86b30d1a04c404e804f150e363c54f82251b8a1cac3a0873b107a2a9c54d8a43149222dc45d89f7133e220c37c8805098937163e788829b1f299438684b11b1711242da4d47800229dc07785e90bc617842a68ce714e634de2ff835714da2a5c2fe8a87009e04c4097816b1a8d17fe07785e90bfe1782673c35701de00b40158029107a290c52488b71176250c490833919c6093c1858a7f040a339c53d45ff8ce60e6c6c54265805a00a41cb83a114f62a0c5398253049e0bcc1078aa70e6a2a7a000c5ff06ae00bc01482650bd2210c5218a49116e22ec4dc899f000235b4545861b0c3e2a5c54380fb098e37cc54f8489154e20543a08a731a6e0814399400184ca17a454786130c1e18245438a971516371453d8397000109961ab82651516363c6d9c5ef1b79363e2ff826515162a3c6ef8df91b66363c53d4ddf86ae03bc4a4489d86ae0e845418a7311da20f45538a430e961cfc45b8a9b153e27dc6ec42658bfe0d5c41c80ef14da299401380e91bbe2a3c41e8a491176267c6f58df9025e04b42dd84e5150e014407d8265153e16e41a787410d7e21f444e4df986ae20f452488bb133e00bc0148397074229ec5418a7311da383c69b8aa7153e081440a873f150e131c6fac4890e6537ae1ab80e901de17cc2fa85c5152e2a1c6f5812f025a139435f85be9bd70e5c6c5cd8b14f5377e07480ef14da299401385e30bc216ec2dc84d10a9a112429386b30962120439d8051025629ae0b78d46934311ec2df45ff934217a42ff8357000220fc5218a49116e22ec4dc899f1ada2a2c30d861f152e2a1c07d8a9f1a7229ac53d4d3986ae03bc1ba8205044e34e26e3c4091b01332e5518787153529ae4e78a8281f700bc0148cca800317a4077800114c62a3c309860f0c122a1c54b8a8b1b8a29ec07d837311e20fe445488db06ae29ac017802b14c620fc5218a45116e22e44dc897d0b5a2a0c44288870a7e062c34f8089058210da6e2c35701de00bc0158029107e290c52488b7117626e44cf85ad1506389c339869d1bf936f641f8d6d1b33343452149a18bfe0d5c0778d9914f60dcc1fc89a11b662a3c41f8a43148a22dc45c89b912fa35b454580e9025a0d240d383bf08662a0a6d9c0ef06ea0dcc16e8da194da299454985e30bc21a442a6809c9b3317fc1ab80ef14da299401389a1107e290c45b89b914aa363c6b68a8b01d204bc0968d9900a216ec2dc86390a4e05bc03a81f7069e0efc1f5886f155d36662ff80ef06ae268441f8a43116e26e46c78d6d151603a4097804f14e6383c54f8cc31a7e2a0a6c7c0ef1bbe2a3a6c5ce27150526862ff835701de268454785f30bde2a5c54580e9025a1afc2dc49a18bfe0d5c07789a112b236160778a6d14ca009c074812f0b76178c269805093430d5c07789a1151617e42fd8a97150e35de0278d759aea04c24d0c35701de03a409785b90bc2013c3598a870bfa2a5a2ffc357005e00a41cb83a114f62a0c53985ff0bd2383c41f8a9f1486292445b88bb1372267c69f89a1151e35b4545861f1aed26862f489a08bff0d5c54183a114e60e5c53d85ff1c1e2a7c6bccd3f198535de54384c71a6e12246afc2050e6134fe3e78cd588062212661cd37040a1caa657c47b0b7526861ab80ef1a6e081466145ff95060e5c53d85ff1c522a3a2ffc35701de17fc4acca8b129317e46f548ed805a00a4179883d19da094a2ffc357072e) (ReplayFast.packedGroup 6 0x2c6a6ffc4930b9d372e6e58a4a9bbb20bc5974dd794ba372e68e85a69b7b296445c8a45107d36861eb886e9b0b1bc46bccc4f13f135de3c18d7390d6351e7148a549a8711843788d150b49348e44288870a7e19f4683c0890fde237c4ee8a2099cf030409d4c7f820e31fa661cd090de5269652789a487e7112c28e848487e30fcc03783f0997307341b6834a933f089c13649498a4a148438149238fea08ac3954921895a248a476c52b00ea198c3e54731828218da35ac52708fd180629384848bff1fd441645c780ca019c05787cb105d099642d8bfa8003000454140fb894a1ca2001ccb9067100062ff8a7306ae0e3c014802d0b8e2a1c0018a8f0bea210452488bb1242093c10280ef000218042ff85c706ae29cc5438003151e17d41c7802d0052210452488bb124200bc4cf84c7091203ec54f824f040a34fc399400186ae00042ff8a730b8e2a1c0018a8f0bea23b453b802d071e00a44208a491176248412982f3154e00bc4cf84c70912132c2aa80fb153e0b941278205148622dc4fb839714f634fc398882b04ca3682001c6b506ae17fc53985c7150e0e3c077802f005a00a44218a49117624844cf824f04a632ec26382bd0912179c33988871106389c0c487130005227630485e28d6b009c5328a6d0bfe171c0288a8714e60d5c1c780ef0bd217ec2fe8a8b152e178c2f0854d19ce29dc07485b90d6a04aa2e3c5ff14e60d5c44e8a770b8e23b61c7802d0056372c41f45c786ae171c547889d14ee17fc539838f0b8a37fa2e3c357113a29dc2ff8a73071e23b41ab85ff14e6210c52188b71bba171c54548ed91da2a2c077861312920d5a476c357113a29dc2ff8a73071e03bc66484a319cd22762ff8a7306ae0e3c0778a6d14ca00b4014889d1a0e2a3c4768d23153e36f4545861f01d204b44208a491176248412982f3154e1cfc66187f50fe634fc04e8a7b1a7306541b94d2386ae33dc6de8a9b1516339623d8ca38c3e3102476c3571a0e2a3c44e85ff14e60e3c00080ef0bde17cc5458a9701d2348c0d98ce5071e29b4532802d005223b441e8aa714921cfc2bc88bb1242094c172882d0fea328a672c5ff14e60d5c0778a65153e339453d837306ea0d2c16e81cd0465341e44e861306ae17fc539838f01de34e42ff8a7306ae03bc01680291a0e20f453d8a491176351c1ba489d86ae17fc539838f005a00a41cb8a7b113a210452488bb1242093c129820f05e62a7c553873f1af122761ab85ff14e60e3c1cb8a7b1a862a3c2f98a970b8a0004016802911da227441e8aa7149215e445d8921049e094c1ae82e5105a1f3c4444d479242375a6a1c61306ae0e5c53d85ff14e60e3c0778d071a732a7c693c4a70bc5341e1ab85ff14e633960168029041e093c49088bb14d7292441e45ff81de29ac1bd83571a0e29dc1c08a7b0bfe2a1c6728a8f0bea383a683cd071505348e074861b0259341e53585ff150e0d5c6728a8f0bea03bc1c28d7294d70d5c5358a770bfe2a1c6728a8f0bea348c53d839b06ae17fc5438ce5151e17d40778e0e94d72a0c1d08ce5151e17fc543800106ae349c53d8a6b1a0e2a2c074861b152e17d4017802d005220fc6a38a4314922a7c45b88bb13ee267c6f98aa70e8234e454d86f909961dfc2aa8d3f104934e60fd834a9a4f0e842ff8a8706ae339454785f51a72351c54f4d0786ae0e840778a6d004e29ac6c28a8a99cb33943078a970c122a2c2f48357005e00ac41d8d43148533960778d07152e17fc54383570bfa03bc71845ff86ae349c5478d770bfe29dc6938a8f06ae339454585ef1c5a26e445b8a43150638d61c5883e99cb013c2ff8a7706ae00b40158ce5150620f46e5ca43116e250c6e54e33992e20ea716c5ef1ad937e61c08d229a4f29b40778613009e349c098812f02d617840cb8d07036d37ae41782d51049349e1bd802d0bfe29dc6f583568bff0d5c2ff8a8f1a4e35de2f4861f1aee2a2a6d0c77f0df22a6a693c3570bfe2a3c1d0804f01de04bc0748c49951617bc6bb4a6b8bde35b44dc88b7148630fa2ffc0ef0c26178c077804f0742184c09780e915160d5c2ff8a970bf2036c71484a7153e27dc6d08dd9012e2a6c3a98d268bff0d5c077804f0742184c09780db026206cc5418df90ea61d1c54d8a9f1bb227dc45b8a430bfe29ac41e45ff8c2603bc5328d1f0bfe31226fccd2709e21adc2f24d2794da299401384a3093e027401281ed05fb0874135400186ae000417e8d268d8b184c2ffc4a30bc50bf61ab800105fa1b121aac21f06e90bf61ab835515160bf42ff8a8f1aef38b46b645ff86ae0bf4000837b01de29b453285ff0c2635dc6fc8a7b1a3e0dcc11185e7034602743478a928bff0d5c17e80ef0bfe38c66bb85e29c5f16a4716c9b91c5322dc710ca43107535de54384891aed17fe000837b01de013c09780db0bc600041ab80ef14ca009c24f80250bfe29ec6fcc385150517fe10f8d1e86ab00041ab8d2705fa00041bd835701de17fc5478df90c36187c54b8a8706aa29dc1c08d4714f62a7c1138e099c120dda1aacdf90c3e2a1c2ff8a8f05fa0d5c07783551ae729ec68f8d471ae50d5600083551bf2186c54b85ff1b022a3a6bbc02f005235da708ca2d133d383e6a38d4f153d351e6a380fa9bf300041ab86c506f603bc53680271b0b03a409685bb0b72))) (q (q (ReplayFast.packedGroup 6 0x31d457d81e115fe17a40328063160e3a040668615162e1884314811716262c3c2c284610b5226dc4608a3310ee2c0c1a383730e320fd2740c1d5069539f65858871166604dc45b894f1cfa0e9457f4e7f989a397273ec84b06f6075405680a903c22bec1ce8269160608141858e7b88060d7a73cc7810fa6202444185630cee2c3c3088b169cbf0fe44424e3186260d8263ac0ad0152099c13782050eae1d145978c75164d313662689f89c530e641a349158ac62022450c563102121c62f48e29026f2cac51a8a55026e2bec7188b33114221c41df85e906f6210452288b912fa2904460894d03c22bfc36a8e5f16160e5c58183bf06f6075448a83e9106a2c1c1fd835f047a10c2438c13715f621c40f08aff03aa03a41a64e778f1239d622f86f09cd3162c6384e6387f60d82450c1d5026e2bec0f08aff114221c2458c6cd10b61a5a450c0e9069521c659589b9146a295409b8afb03be07640f08aff1cd227dc5898e5b10e239d458f8b130daa1e1c71b88b090e31b54589858503aa17a445085a50b4e1bbc066834b069a24541df8871166d228636a85850bd22acc536809f0c7a18fc59b80611196228444f89151cc60d1c22d83e900222c1c18d8836922b04941cb834d122a2c0a734c9f716561b5458b8e690f0e39d67378b369ce72c7c738c63d10d539be42d8b1a9cdb11442de4e6b841e1c6a734c6130c122c3c71b8b129ccf161c2c48c6c9cb71b543c484630de138c64fb8b2b0daa396c7184e658e7a222c4274e318de21dfc3c38781166e38c45974e638b0a16a4730c0cd0695377605780ad0efe1e046ee4e5f966e39763c3886c9cb7396c3148b0e9cb711843108b129cb3100c1b04e31815e02b4047808d111620bc4a1c82b0e7a200248ac3e9160e21de18988368e33023404583e9083904de0ea80ad01521c64593813716661d141d3826e826f1c6459389f703aa2cac05680a9026e21dc1348205044e09bc59586e713ee21dc4548b2f06f62c0c2f480af015a019c032883f148223044a68b0b08060d7c44283130f9e2c1c414885d0f9523fe3e7872891531b54452c7810de121de36a87410de21e0459741378e322c9c0ea8b2b015a02a443b8b2f026e2c0c11387d58736099a3dac3f906f104de2288b270f6a2c7c09b88a50faa2c3a451ca511145229605780a90e8e129c27647d58bd220ec52288b914521bbc0c7c5630fa6202209bc7b5163e17a441d8a45117228a452088c111fe1bbc593823b03aa2acc53680ad0152027c58b8943040a06ec1348747161e117c22a856310222024585829905821f5410c89111226245445088a51152232c45188db00c2004404481ab01e604dc33c8401031d250e2f4883b148223044e1894d1072075405680ab015238c4077894306f60e04137812915fe1d1c074862a92871bbc2f4883b148223044a689c31c62291445c897d141e1b544a18e5786be39462018b0a9c8b06ac63dcc7b0111250e11d8ab314da0c2c1ad8943053e0a642188b0a9c632c5c58f85e91c6219dc2e84e31906a0d8c498c385161521de0ea8719164e02b4054874104d2089c5818877163e1ed63da846111631894587487796561bbc50786d5015e02b445889310f9e20a443b882c92631dd43b98883110a317414981bd058a09e421e85090cf622d649884f7116a26a2458cb2b0dde295450786d50dce29b405780ad013e019c0328b370f9621ac43686431052145414f87cf00c21dd44428c5d11a606f41628279116224ba4a1c1bf06260c5c0f289091142227c4938011087a1dcc71887788f6b186c589471996561b5438c8b2f0f021f444fb81d50bd202b405486f10f6a2ccc41d8a41148a230445c8a0114521c5c405820503760a64133894307422bfa3dac4510e1a391458784611626181c30c8b17163e124c2b18809144a29843da4e45815e02b4054808f011a2adc308875b04d209bc276839d1c89250e11d89b912862acc53680ad0152027c41d8a41148a230445c894d140228a438b87151012202c102843b0a1e12dc298826706f6394445288a3119a2634008806108ca0c440688589066e05842d34e51857a2acc04f88d9122624dc4c98089042e0bd424c840101ea393618583608e33075459586d50bd21c647268849166620ec52088c11402394457f81db03c61f8c11d8a0f156602b4054809f0e2e1c5410282690eb22c3c246849111062214164818d0112236446d88a5115224a44d38915042e102413c8e558ef61dd428684f69ca71e1c62c4e51965639341ca8b0b1606393e3f18cd49c9b1b542f480ad0152099c1378205108a2ccc41d8a41118228047254e47874609ba38cc70d015e02b4047808d0e321dfc400882a8e3327dc0ea8b2b0daa17a405680a90de2114438c8b0f08c22c4c3108b331c8e0dec13382051c9a1c5c62fcc5f140139363f18b2a9c971f8c38b4e478bd22cac36a81d508a21c6458784611626188459988411482230450087e31c8d39261e084329c8f1c542498609162d1c6638685e9015e02b4054808f011a2adc3ac882d04d213b413787cf040a12241bd871914022304520884116660e743088e458472008c2594e4387160c341e083349c83232c0304e3f87022c0a71ec3d7071638ee6de886e989f313c5224e398bd220ea71bc4610de138c6163827898e322846384e0f8d0a) (ReplayFast.packedGroup 6 0x2c2c75ccd691e9d348e2f48f42929b2cdc79c8b2f0c722c0c4a68d23107a02bc0568a4314ae2954435877f10561f3c72888849a472534581866b015e02ac03180671d7219c430786ce937302bc056877f105620bc3f887351ea62caa4a6cb03166e3ce4597866b015e02b403180670c7224c47a68d23162619c435e85e10bbe2c2c07784a708062c3c2fd883f1486290452b8a61137229544a6886b110a0d843bf87cf106a20a42d287351e6d348e79c8b1b0cd6193458f8d231e9220fa691cb1b0c9a2c7c31c8a431482295c5308a55129a21ac7a7877f0e1a2cbc55980af015a027c204831318ba0d7c3e782cb1052348c39a8f538f0e2c8a7a6cb0316363d342048f4e9ea31b6c3f18eb69e9b3d345934f4f90c62c1a7a6cb1b110a1f8c79e4f4b94b225441b049579302255a7a4c5e90bfa315c5874f47820e2c0a79ccb1b10b63ce279dc30d07823ac279ccf390bd22c6c31c8f3b166d3d1636987911c6d3ce63358f391e87041c2f04f3b9e8620ea79cce6f166e2c6c335863916063ce459385df094e2c3c7a1883b107a17ec75c8b129e733ce47378b37163619ac31c85df16063cec7a1ca431e83295c52a8f3f9dfa3cf642f8b2a9e771f6424480ad015229c455b883b107a0dec75c838707022c4c57d8aff0bf60404587849f004a07b4133826f040a1d4c38e8b2314061e4445b4f398cd6178279bc46116453cd60f083389e67173c38a8f31940e2722797c0af01522adc04784f109e611b42594f2d815e02b43e787e310561e9c5954eb38be23aca795cef715fd3ca605780ad0efe1e1c41487f116553c9e110872a9e4b1f6438a4ead9d5a2c0a791c7cf11093c861fc83709e3f1cdc3954f1d8e9e337278dc7d9165d3c661bd81329e2f26f44214cdd815e02a466e4f15945a28aa789c4931e23158c2604f0f8bf6366641d8d990b493c360fd8d118e761c1a4dfc9bf1a220cda785c3fd11093c262498dcc9e0f1e047424f0586ba1c7246dc8db01113c0e24985d299f733ec41d4f018e6a1c0a77fc74d15f5279e4f489e69dfb1e0c4354efb89d62c3a77ccd5710e93bde05580a9074a188445c4ef581de17526edcddb06693bce3bf87049de30f344374eef871620f2776c5f5107522de45b8a5510d53a9e3268b1a8cd73a9c3358b030ce63baa76fc0af015a3b7a627c83d0f22313a775ce2716153ba665a8a529dc321bc0f08a5f12960cd276aca6114493ae605580a906f60e0457f8609117303a4099466b8cd622e45998eb91d9a2c2a75cced511723ae276fcdc510593b5676f8b2f1daa2cdc3398639015e02b4047808b148622dc52a888310d61f3c3bf8ee110553b9e627883c9dbf19cc76f4ee590de3b8e6c68a589dbf221c76f8b0707fa2c2a45cc66b011e022c30388b910a23b863598ee2917319ac3038ed5166e19cc31c808f01160e641ce8b0b15fe2bec1eb886f14b222e44fc8883110e1f3c1fe8b071dbe2cbc77088911dc718b43494ee1815e02b4426873d10561d24593877f1c1e2c8a76fce7910c22caa76ec6ad10de3b6e6aa89e29db302ac05481071daf0e7c0984ed58cd6023c04586570cba1a4a769c7d10db61c52768c5fd1d82158c2fe86aa9a3703bc68d4ecf86160cd2764c0cd1d913b3605580a906f60e1458181070c1204c244ec1071139109e21386ac9d9703a41d44ec988a216ea707c1e1196119ae03380631c1e18b43354ec78c2a38aa762c0af015a222c39e882c9d871dfc3784ec19b6a20ea75fc0af0152129c3a1861109e13af630888529d7717e441d4eb9907a2cca75bc20f0e2d3ad62fb8eb38ac61aaa707ce0f1d4d34f610788370e2e34f451a4951948e2542502ca4714093ac60f083351a1232ca757c3390b421bd26e5cdcb10813ab605580a906f63aae08381309d53271452b8a349903161424984610b9e32042d24ea7811e022c31686969d4b02ac0548ea386f604c2750cb171d3f17bc41d4db59b6a29126eec3bf10dd27ee0f0833c93ef0bcc12849bd9a9a2902460c8c1138617424a1c2f3101522c645888bb8c4e2c7a458cb2b0b8e1b9c05780ad0cee39e459788b110e220b2458c0af015a019c032888b11061f2c3e788288b8f04dc59586d50b8e2c7c33b8e79165e1d544a18b0f0de6388c73e45c78b8e21142e0813716561b542f480af0156023c04586230c322c3c589858508c232cc4fd88bb137a169431c88b08b8f2cac42281370daa02bc0558b370f0e1bcc4fa89f713f2230445b88b91402289c52c85c71bba2cbc58f87d3110621ac33986390d99171e3aa85c7161d3a762c285a49d3735141b04e99815a02a41ce899e9cf31f4c4414ddd9cf22cba4a1cb2b015e02b4047808d0efe377442289429bbb1e1c6ee888b166d3a5e7198cb29d2b0e8c4274e938b0a169a2e3c06700ca1b9c3e58b2b0daa02bc05685c710561cf43e78e17164d3a4636a8e8f9c661bca746c8431d17325c3794c4b906e312c4204e7d8e7a39f45934e89845a1cca743c22d0e5d3a1636a86f29d07331419e4e819c6e118468b497f886622fe45f897e9cfb124c63ac7e30e2921de3e9871890e31f3c38cc677110504de59586d503aa04dc45b8a0310e22ccc73e8c7515f6078457f871906960d1c06683bf07d2185459b8b170f0e17a431086270c522c4c58f8b0f0b0a118431e85a91ba221ca38cc6d503aa)) (q (ReplayFast.packedGroup 6 0xdc2434201806a08020ffc03503fd3f360198fcc9ea714747a943f3806e0fca800c75110a5227e36986dd0dbe00440f3889f149e24227ffc07307ed3ff63e988848a8f209c2a3882e9ff7013c2784ff997b23fde42f8bd0942728b45094ff59fde20fa7f9c04f02653fc634d88829fd3269427b4a0f866a2516523894491b3295c50748cd9fd61f9c04488d914a223347f4878f0f1a01827f7ca5514851eae3d487ab00e93fb60af886e91af235c0444fb189263ec2234c4c9099610ec2344feb8c860f7c4374fe990da21ac1ef83dd0c8201827f3c2cd05960d7a7f2c4111fc719f44434fe182be0cda456c8ad0111234e03089dd11a53f7e41886f09fbb05cc3644fdb8efe1c227ecc78310d93f5e24485de9147228c0084df7891237dc4414c7785ea018463b8936931f28fc4c74fd5857e0af41af4fd38fb21c627e8c0cd066d2636528898c9f9f1d6c31488549f9b031c0b380ec9f971f3c7e4c4890e513f1e02786290261295652b8a5510d93f1631488529f87084c36f87169f831d6c30888549f7f1f8c4414fbd8ce6177a7d8cfb10e293eee3a8884e9f730efc4364fb78f2221b276ac7911f59280676a8a009f6b1d6c75e4fb38eb6214a7d8c8310ba53ebe4318bd09f5b202c4368fab9aaa289a6f6c4790e051f1e3dd8dec8f8b1f1403987c69f531bcc37c86d708c93e9e11383709f4b0c4c20483b29f4731744428fa187fa2dd27cfc22d06f1106e0cf81a31959106620d809708313e762498f999f3220ea7cdc83f1f3326f42ea4f9794b22794321886f02b21ab27cac4111f271a044434f91969230145cb82f307fa10c27c7c4af0a86153c4144f8d992a0cd2331c6670cca01d2330c6610cc601d27c5c4dd0bc53e260d1841c9f0f158c3e8878310113e162f58e9c9f0720f467c871a9f032e741e38bb2994f329c7bfc0370e0d1496292857a9efb0e0c7bdc31307f60d7a7bcc7571d2928d651a88369eef12e425b86aa9eeb083c648c6db19213dce0f787049b6f011c6db4f71806600dc2dd4f6f95b602727b6c30d06162dca7b5c6070b713d860f08f611c1d3da60cf85e69ecb1b4c36a8c1491af293c46b4f619a120cd27a9c44b0a053d0638a8e230de13aa641b8ea90b9d1ef654e87bd16cd291601980370b79232e5938e6f166e171c5998b23129a2c6c31c88cb163e193458985850bde20ec6cc8a4308c2295c5878a5510d61e44597873f1e51232e7378b370b8e2ccc591894d013e29b431c85f30cee20ec5218a4514ae291c52a89e510de21ac35586ad0e3236040ac82a30f221e1c3cd8da5059a01843f788cb143b293c50e4e7d811203dc46e8a1f11e5343e18683349387169468a86f48b8f2c6c42d85c68cd711842608d0f0b49171e335862113862cbc31c8b1b129a171c335864d163e39f43a48b27015e02b47a0887110513d063d28b2b1e7f1f8c38c4e7d8b823cdc5878b37164e02bc056808d00ca023c0338b230da6217c59587cb10021e1c4148f531cf93cde3aa8f2e9e571e1c43549f98efe21aa4e1cb1b0b8e2c9c4fc89c29e3b081438d4de985e620424e1cb37163618e44e18f411405270e2e38b27129a270c58784931bd22c6a4e1c639129a171c5938b370cd6270c6a18b230da61e4478e8efb08a2361278ec5c7164e1b4c38a8a0314ae295478e4efb815e02a424484931df53c7631c8b371e7e2c6a4e1c6210cd72cdc33580af0156018c0338b130ce2270c31386ce9bd33cdc38a49f98fa23cf24e1c94d0b8e2c9c2e080af01522adc04786390d7a224459789c3161e37a459186d30f223d5c435848914b213ac523845113f21bc26f4c74f09e613c423784b29387171c5938b2f0fb225342c28b1b0c72124c2f689c314c2294c79f49c3938628042e9871d110a03bc102835d07f20de458145c79636217c2e34dd1815e02b43f88de89a87187478e4a2b8f2211844ddc86b117737442d248b1948e26ea2e3c94d163618e459585c70e6e1d1439e874316462bec5978b0f0daa1e0445886510cae2c7c58985f10b0a350a458c7810daa2cdc31c886b14b2291c4fc86f10de611840f08f2b1625171e2e3894d163621344588891163e2c2c45d8d8091632cac2e388b1166e2cbc3c1863910d6296c5858a2d0fa628ac442840316063a644a18afa9163253458d8651163e21344458877165d171e4a685c71cde018c03388b10d7a18843384f59910e22ee1fe8f4e916322ec4584edf948e27e2458c06700ca39bc3e4894d011a018c04787ff0e523b7c33885af11613b7e4a685c1156e023c31184af089222c638188b0917722ec4a686771dbd22c64588b228b8f1cdc2e38b22929b2c6c42d8f59129a2ccc58b806300ce181c30686709eb33d645818b37162e2c6c33586390bc203bc7b08f6515fd3d9e2018f5c9ecb218c58384091eba2c2a7b0cf61129a3bdc5994f6385e610da7b0c66b129a2ccc58d8f59160602bc055806300ce19c436788911616100c4428f5f965e1f4c79e4f5d861636841be8f4a9eb32c5c4a68b331eb2183476c4f59962e2534599806300ce3d643384f5b8e92214a7acc6071db13d5e3c88dcf1ea73ba44354f378db63cf24ceca471339253658b8e6f129a3d4c79b883a9eab181462b4f538cd6348a7a6cb1f0c9a2c4a79bcf37166d3d2607483489e73218c58d4f378c72290c52b8a551636) (q (ReplayFast.packedGroup 6 0x1cd47e4507991061f3c83c8e790fc6308c60c87b70e6a1c0c412872908f611f42a1857aa1030ba4407507f8de631443c48c78a0fb10342058c7aa0f70e3441e507990b2307a83bc73d109d0a960ef83c305da09cc15250758c4241ce1cf8850a0e323a4467506f8ac61322836c40910b22e12835c743109941a605380a30d5d3dbe58d8f6ea0af2a4c56c8b19168e2fec0f0838d107e415c52150678782295e1798a56a0cb119c0088990a0c70c344c35061a07a221a152c78b0549417e1cf884ea0bb23c446d505b835a22cc482505990b22fda82bc30d1a1a368c4c383391a1e1b5c36c80d501a60f246388e4120ab18ec829c4630b49414681e9044a09f24040d6504d87fa221a825cc5111ce035a824c6ad1b5218ec63d5047a08e0e3c1c58b38a08f2cfc1c68b5aa08b221c821c3fd1755410641e903fa07e0e1c1c68b56a07f2ce41c08b3a956b0f0455a503d97e240ee33b8be0a0730c4c1af50378b7611242f150358a8a1534278503387f60f1c21850318ac2156c63d502f970a1e1c5c0502d969217f45a0502b8f8e01d423e8708a0530b6c16f81d2a04f08ac3995025971240345d050238e7e1ca2810c049008a178a80fc54d0965392e36d8e4aa0233e84808501d87fa10245ba4fa1910e40347d0501ba01a40665c38e791709405e3e88772a02b3d94809c7870de140465c68e2716e5403e36a86f0a00b401460e8787181d3dfe01a8f7ea01b1024443500b812e1a52804c03500660d2a803c09501221a5264dcc9b180501460548050a00b1e0c3c88c0c99032d4c5d08b6f15c6304257bcb8115962d5a579c5bb02e616d2577c10d06e52bae51a85f3147d2b0e00f8ac295cf2d945b085f316dd2b8e1e6879115bf2b2c6e9886c95b701c40a54ad78092011c3994ad38b960d8a530c1cf14c12b3e1cf8b569597078465b4ac7873e2e02561c0e3157f0d2c1a482b304012aee30e8ab78e86214a55ac30d0712078419a4ab187f60e0c2184a698c3a29963a7885294c30aa40ff4a5786260fec1c1820f06be29466c88430949f077c6584a478bda3202012caa9004928fe5488a3e947b2a3451e4a3b950a28ea51cca7d147128de5588a36946b2a6451a4a33955a28ca516caa51459287e5448a1e942f29e450b49f3954227ca4f8ca9d13e127be53a89ee93db2a044f649e9952a27a204eca710139277653889dc93a329bc4e840438062010a01cca67007125de013897680a300c4028404d81420132025c0a10095013601d804c809700ec025409d94d2027200ec01d0139006e00d809c8033006404e402595de009251fcad7004928f6569802494772b2c0124a399586009251bcaf7004928d656f802494672bcc0124a2d95d6009250fcacf0049285e55f802493e72b9c01249f195c600924f7cabb004927b6563802493d32b6c01249dd956e00924e8cab50049024e049802481230244012404980920092023c0470049010e0218024807300e4012497794ca009204ac09500490116022802480c325dc030401192ee0042483c977120d24664bb89188113277404448af93ba22ba468ca1f11a122ce50f88b29157287c455493b943e24ea464ca1f119124fe51f893e91c728fc47148a7947e229a4aeca3f12b9243651f890c91e328fc47848e9947e23a2463ca3f118d1b9652886e4863b294418e49cb94a2285a4daca5113a1269e52889a692532944494490b94a2242a473ca5111cd23f652788fc92df293c4b74927949e249a488ca4f122126265238988930f295c51a48df94ae237a0b1ca5702c5258652b8960930329844c348d594c22352061c9810185259e4c0896691bb27a446e49b393d2272a223ca2d088d0a9651682a4906f28f441b49b1947620da4c4ca37106d261e5198836930b28e441b46e593da1b924c1c9f30dc924fe4f786e4926727c4372458f936a163a47ec9b10b1d238e4d9858e888f261c22348df930a111a46ec989088d23564c18446863b24fc18e42a592660a920b1c8fd02c5030e47180c28113237c04448d191ba0222030c8d500c1233e467806091672344030401191660042457c8af002122ae4558010914f229c0084f9d8bea3e727a0c6d31e81085601f82149f1f01247c74c37907230da44fc02d113d3e0e3698f828f7b1edc3de4f378c3a3cda801c7d11c311c7e36d871e9f9f0e9c7e74fc7874e3f1a6f9c5fd1be538d62f98e3481f300f407c42f9814a0be217bc0a505ed0bee05282fa835b028c0d641af814606ba06cc02b01b10bd605282f483cb00b40f241e9805a07a20f3c02d03cd03de01e80f6843300fc10c4217807e085a10dc03f0435126602084988937010424d4467805e119a232c02f08c915960538564809b00a4026404b8052012a2b4c0a70ad1159e053856681af00ac06b4ebd8e9e3af2292c0af0a493b6630a8ed89ba31cd46e84dfb809237ea35ac0370d693a663a28e988c0300dc3004581815e1602259c049096512be02484ae896301242584483806e120a028c04300a1160e05785828af702bc2bd457f815e15fa2bec0af0af903b601980ec860702b41814307815a0c1a184c0ad0611327e0248c9e846f011c11b4231808e08c2088c045022111fe01b847e860b02b41824203806a080a0dbc0ab036d08d602382348473011c11c4233808e08ca242c0370909120601b8480890f) (ReplayFast.packedGroup 6 0x18ec88190f311a631444c387e90fda0b1c499844107620ccc2d4516da2c645b42c385a50882261a8b6c8ab114e23ec46d813b058e0ee28b5c8d718a2390488184630b5945a62fc883f1486368c8968d0d1106221433e867b0816459e46b88db18a23904881845722c6229a8b2c5f9107e290c6d18507225a292c4f38a8315922c244428fa30816235c62889011c82440c0d681070d6217842ae86131749458e2c480d31b95115e2c384570b4945866ca8962a2b70c345788b3122b62504632895f06c2457c05d83b2a2b70c34896833701a62bc4598915f22b6253a8afc3611fce417682e80f8a2bb3d0c5c4515b92c20ecc88283b08b370784458899d1b2a20fc5788b3118222fb408385e70bc212243098bcb0b36169422887088b3700b4879859b0aba13028acc9011206235c88191579b4a1aaa8aac5f9107d454e89a827aa2a32c0c8a7ced9162d453625b86aea297118437c51498fb22ec28a3cbaf21d61d243ec8bb4a28b303c3e98c0ca2872ecc3e98bb4a2831b545f4513f840a392a89ecba92277185483951398c5241aa89bc39f0e92213a89ac5870dc22622899cdab066d44c62c285d0a25f16144c4512d861a0f2c88fc0d5066d442e174910b10b6447a895c01d0032011a894c33702a60eca893c7750a1a1dea88fd11f184d43363838703039a433288fcb55223e2ee2892c8f7125209ec1db9123816a04ea890c7350e09447e1c68b3515ea0ff444288870a7e19f441e911d948629346d18961117e440288dc6d50f121dd283fc6d50fd241fa880c30d07fa0f04880511983c2377c687511783c21be288ac9451b2a0cdc41f80cd0bd216e2885c2e910b62f7c5aa91090ce619dc5f7860721c632b4077910b18261d2439b9113984a306c3ec9111910a443e1fe8bb8a21721448858bb9061a0ff455a894118ca0d841cf8b8aa21b30943ec8c1aa2170dfc83a8b8aa21341345dc5107816a054c882c2c719b1440619b83b3086210cc05a815105ce036447488daa1ef02d484842e996c60ba45f850678fd2221282bc7f10e51414630a884d10a21cdc3a4839f180230145d6906716fd351660087d918090f2622885a885d30c341749051168e35141c691010cfa19ec5e88a9315b22c645fe90570bf22fcc41f8a431492292c6868da311b2359c4f390f718a2236c46b8901126a0f244c390bf220616942d3844101aa034c63c88a70a1e07043588e430359440e31f863b18f142fe1c68507861a42fa1e4c8c717a217e458c8ad915260e3418688310b0e162445381d71c860ce468780d50b320f240d68c790d6215542ae85070ac22efc0268bf905f21d2c12488592192070c5fb87cf0ef544065a38bd11106415c5f98bfd0f9e21645fb8e790fc62fe45fa87351b76248486390c8a0af0e342fc883f1486368c6ce8839061a078482b90ff867243f6418859b0de935168228bfb1a8a42dc5f950fb8fb2317285bc615216d43e63ec8fa2a1ef102c44290f58fd24162879c1d703ba399a6a2c673061a185442885e106f60e7c0778b7d175640741b08d45156934266848338a1e3185442650ef8b0e162463850ed8c76434a875cbaf0e6e2ec2174c2e917e143a633980ef19590ba65b182e921c9439e3d080611435439682c8bfc85d30ba45a3443f820e337a174c2e920a20c3421f90450ce62fcc5fd86d503c2181c2ef885109120dec8368a03144e31d45fa8f551b622efc5fc8781031d438e303884ca1b72c945728c7a91fb0be4129443f861a16442e0838d17e62a4c58c86d503c220f45218d9d1b46261c37986f5066a0ce405c87890f1610fc1e588fd1c8142e60f0906d9b3a368c37a8ec906710ba61748bf09faf18247a142e9a0da19cc85c90510cfa19ec5a38b6317fa2fec1c6885917ee0ba47aa860517ea1f8c36d883d1492281c7eb871485d321645fb838d16322b6454986e70b222efc2fe883f148629246d18f151c22281c8718bf505d22fe43db87350e0a436c5d542e98bfa158c3e982e8a1c71f8c36d8715091218242ef50e1835a1ac2174c30d071a203c40482ef05d21e1446b898b1c8211a41e582470669437e106820918a5437630485b4a1b70754721506da0da436644390d187fa2eb2836d0b920a22ff4868906ca1af1f8c36d87150912311286ac83b17f5434e2ae86aaa1a3220c3f19058a15f21645d9506da09a41b283cc1d50e0941b6857906d1762220c83c87cf0bfa36ec5d250ad9eaa337c6dd855103421a4a844c38d107d41b68578887110641e43e78bb11b761ca43958489095a431c86490ad2112422c8368563045a20ec5248e1109821144867c7070e06433615a81fea1971f4c5fc50c98f6e2092863c9490af543161798430a18715340cb8692a183041c1b950bf879242f60ee8334a177094c12881bb043542e68288607216f213439b874917f22fd43ec9043110942d6179880ea16730742b18bc6a1633f2c44148bd917a2902857c85917ea2fdc39a90ad9cf22fe2855cbd91cf22f6a854c887214f0ff45ad50a58462428e01181cd194d42868508bd30bda2f02850c5eb0be22eea84fcc251bce306a84ec4931e65426e3a48704a133102464350978e9e213284ac2f3071210c2849c3fd1b01424609d80d911d223e2847c40906c142362a784aea11721645e3508990b23072843c8591829421639b8728a107))))) (q (q (q (ReplayFast.packedGroup 6 0x19048e8888320a2233463c85071296293441f8ce790be307a2c7cef10c8218e41e6886d1fd61024186858f19ce238e5c48b79107e18245218da31fa216e22c7c9631de219041e6886d1fd6102c206830d0d36220c46688e3076e0a5c46988b3125e09ec005800f0b1d238e2058409081a030409d88f911f633ac47188d11166003c6f281dd0a0e0a7410d89471ace092a673c96307fa102c206830d20ee47448288c79052e339c1db505193ca240c8288c50a3a3102c20686730cf63f5c6288bdd18f246ae66290bea0ef279447d88f511a2240433d90519b4a06b43574c9382fe1ab242ac2e9235621545a48c9320ee473c443830d079a061c34083b317c6258c4a28acb20a22ffa83bcc93169247448ea837b110a1f843f68c0520ee30028eac88523a70c341e687e10fda0b1c6028c0107621cf44b18967128a297c6878acb10da07547798bfea3a32d2458e8a9715ba471c8e7c389175947361868a5914a625144c4895f07660ec40e5877104f6016c0ee813b2397034c19d51c79b0e45ee18683cd11a2235c47d917b1de221b432286471c8233a6283829719d225028bdc30d14b2294c4a2895f238a0eca649cb49061a0f34603838d1926290c6aa896110da0ec4442876d22bb217c6014855861a0f3431e8ef114b2294c4a2895f07660ec444288871b020b1c339867d0cf645748bd85e90bee471c57c8ab9168a2d0446888fb0bbe4714253837b169a21543ec875516a1471e52c83cd238e0dfc1c48b752393466c5d451c7858e25141868d0f0a0e0cdc8e281d70b2a23ec4c4892d23631dc413d517b8c7a3bc452988870cf619f444283cd061a257c1d882c7076629744f38a59128a22c46aa8d5d236645ec57c8ab911a2314447d813b01aa0cec2d381bd231d45ee45888870cf619f43398885058e36044a2830d22f60dfc1c491b116e9470e06a833aa36346cc564919b162a234462888fb2385466e30a8f42a2f722c48d988870cfa19cc44282c71b0225141868d0f225a141c8e281d711f223ec8d8892d0c2a09ec8c385e1226a041c56088a6a2bb19ec33e86730c7a3bc452c8d95128a22c418683cd22ba2be455c8b5311ae31442fc9155121223dc8d9903f027645ec02d80d50dce0cec0de81e6a2bb18f47788a59128a16441e6919b0bd230a42fc8af11662314447b91c506fe45728e2c30d225a0cdc069813aa33718f47788a59128a22c418683cd1aba466c1c68af11662314447b91b3238704ec06a91c18676169c0eb918ea367162406985a6a33718f47788a591162357452e89e71b2a251418683cd22aa343c8968507066e2bc459881d701a6466a8d5c2e907fa46ac8d98baca37f281c4c251bd8cfe17428ddc6290e8621528dcc5e910a135fe33f8d7ea36f19fc6f251b3a36646d61fe8b3ea36718f47788a5d13ce294c52c894507fa102c206830d079a46cc1bd901d236e078419d80d3236a16542f485f7130221545d286d30e862ec28daca8315922c2476f9157236a31428dbd13b20be2ea48a38718a36b466487e8988a36718f47788a5d13ce29644a288b107fa102c206830d079a3384687912d0a0e0cdc0eb80d3236617ac89ed13d203946ce5848ac9233546c656a8b15233546ae8d58b4916a618f4778917f14b146ae205840d23562b7454b8b1d180e46be1c6883d235b0e3418683cd148629046aa8da312c23bc443690bf1a1e44b419b851903ae034c2cc8e41119e229c4c088f5124e1b8409d827b076d46ae1fe91ab071a2eda8d5c63d1de229646ca83fd22aa2eda8cdd10b22af19ec8ab510b91ae466c62842e985d2442c42d8b70a3531b545b551a796da1f645b451a596d61f4c5b651a38bf2235c6289103231e372c2d2846308b6390406888a2a3431184263519f8e7e36ea8cec461231e36628cdce4108ae228a8ccc6d90dae228a8cbc6772261442e174910b10b630228cac38907820ff418689411b46257c4bd83b3076222144438433030e0b1c29f815182a2464e46b9191920206ba8c2d15f03160d828c1cc050fa6300a885d10b230646128c7c5870b12228a8c6d0850956329a8c5c1d1050946165aa918507122ee28c2cb55061a46146138bb907fa0f048c48ab51826462c6c08beea317185489d884d17161d2439b8c2514ae306a8c4cda31b02221c5f786730c2a17848c381071715461e4a78361110e34ee0778d3aa30b2cd457a85f9107e290c6d18bb907fa11062208e42a2d317e441f8a431b46141c8968a4b13ce075c2209169081a102c4409158a307216c174518181aa034c72088cf18e2231c104804d049d425e3149096a2ff365475d517d820e349a8bdcb4b0bf219cc33b8b45020e179c2f084890c262d04230883b148629246ce8d0d1c22130434e85a50b5a20c41988cb2a2f345dc11685e70d1e44aa693c6131a4d45de11684ad225523f602688fca2b317e48ac81ad209145d618685f9107e290c6d1833901a6141c8968ce11496279c5248d6712c22214443867d0cf645b487988d718a2230c48089351c8223dc88181ad02761ac41dc855d0ac2070c02682f9049145ce05080a504a545c610d824aa2df11842d28831196545b616082cb0495459e1638c7aa1e717e441f8a431a1a459a220c5f9107e221c33d867d110a290c6d1912d12c234340eb802d061a45b44b08d0d03ba075c0f0802d061a) (ReplayFast.packedGroup 6 0x42de5658bf31b0242dc5f0504fa0d2455c35688d702ae413a8f9c16f026547a65eb87d917b5060e0c180bb0275473e15f8250a1a3155c24784c890ab06148e841c790aa0ba40e38b4921a2473c66ccb1d152e2b7418683cd23d2301c8f88a5914a625144af8337076622144438d8702a602d48e9818719b147c618683cd1de221b428c8ce923da05540af83b3066e47be4a28962a3db192445989d2a3d33b8c1e68b1d152e0c34778886d1902459e0af8e9b9bbe0cda640c5190c9227540308ddf0a0d071e42a82e9038e32045a18e9b22ce221a8ebc01b13dd459e1bd8677168a459c6a98b52a2cf416c81f4e9b910e44a455c8af9061a0f3433e867b1d362964529894512be0cdc1d983b1110a02d48824e9b8cee2d1433d867d0ce644a455c8a7315f20c341e68ef110da18e4320869b0d3a3a6c41f8b530c0e3dac87185b50bbe0334228848909a20cdc5a089471c22130274dc30d1486368c4b08d0f0762221415091669903475c640837b06fe0e3474d8886a3cf02d406c51e5803628ca74dcc831acb18844284c839aca2e22640d1d7061a0f348948c8123da0d5e4438ef10c7220e418683cd0cee47941ab91e716022c543038f6b230e0334641435786ae338474d8a7aa3cf19f41e6886d19d23bc43209129061a47844598007007a2b0447d83610276253c4b083b2a3cb19dc33991e723ca3f5c58a51e58cee19cc89491e11fae2b52894c30d079a44a2640c30d079a47a48f68ef10c7232044438ef123ca1a6c5558df99bf229ea8f4c30d079a47a48f6ca5914a625144af83370766221c05a867d212147ae47480d8a3d33bc431c8c81110e19cc33b91e523cf3f5c54751e59de21a6c8b891e1107e2bc28ebd1d723bf477c1c48ba6a3bf0c341e691df16f24794894cfeb14b2294c4a2895f225147964438ad116222a2c186867723c22f3c6aa91e38c2a461a8f0c67b0cfa0f34778886d0c8233a463c88d318a22864442830d079a1fa416387e107621e7c4b18945159533a61868ce8a3bf36048ef5071a0e203628efc3511a62476a8ebcb1115162f741c6883d22e30c341e68a431aaa368c4b08ef11fd60ecc44386410cfa47420e3c3fd038e2cfa869c64121a544f642f8b4ea0ef17542e780bf01ed416e33986771fae2d120e3c855038e478483a901ca0a331344364f9b816616342e84da798f2369c628496591a245c4475800b01b11b963f18c18838f0ba442a81c7071a15761fe8bb6838f071c2ae85e920e640722aec3fd16121b944a283cd061a0cdc1fe896514ba279c564855d0c86055c3568677227915764b28a5d13ce294c4af89450a0e0c3467083fd08161024206855d1b4f19ec8ab8da50c82416c357455d879a251468781d7061a0cdc2838ce11bc6234404488db18a223ac4828917127a231c63c912501b206b432080b90d622624818855d0db60be40268f9a92cb0f344a28d0f03ae0c3419b850719c20ff4205840d1de23fac436864123a2390463c88b3124e240c47581ad01b2001c05c88d7131219ec47183b712ca279c6d348e38ede09ea372c3fd1592238c4a38d67128229647788641079a21b47f5896307fa102c206907723be41444418a831de219041e6886d1fd6102c206830d18f223340ee82970f3a0a741db813b0182002c006898123ae1b928f0c3fd174d477e1fe840b081a19ec6288a8318f21e3c8eec85f1765476e5bc919b179d238e52c8ef10c8218e41e6886d1fd6258c205840d061a33846878507066e238c8e881d71c82033456883b7124e3dac13d8ad50eda1c620e3c1c714b236541fe883d176d476623d870aa3ab041c097517191a23144475912501b202e405a89890ee20eda7cdc21b04a1359633986771fae2fb20e3c30d079a3bc47f586390c8232040e38945138e365419b80cd1aca17a441e85b917b93596640830d19c2141c45988eb079a0cdc0668c790816103441f8bdd15e2314433d85b917ba036405c80b30c1217445f64c81861a0f345988b1122322c8464085e90bfa260c5864c818142029c41f8a431492368c7088337019a16f4228847b11fb132c58648e392c63bc43208feb0816103418683cd1a1e141c8e881d718f2234c1db8c51125e19ec13d88cd1105071e0e3830d0cee23f44718aab19c217cc66248fd808200f457885f31f35238e2e08ef10c8218e41e6886d1fd60ff420583ab11c617a461485f30be22f2c4c18c1119020784565879d128e31e46b388c5126e23f24c1c47b0b6924ce68785071233075c63648e38cee258c1fe840b081a0c3483b905118f2141c14b8941076e353409d858d017617420e3cef10c8218e47f583fd081610341e681c717da2a3c56a911917ca30dc41f8a431b46141c63c8c510cf641420e3c3fd15062b240e3458f88ea16d20e3c9631de219041e6886d1fd6102c206830d0b1e238c34d8883119a071c1db829718f2234c628892f14321f7c13d879f0396359456541c791060ff42058409081a0c341e691d1128e25046b3898123aa07743ce829d038e04ec005800d126637944c1891922e124ce044893323af1c4412541c791f223ec67588d11bca092c0e3821aa3ab31e446988b3122624dc6288a1911f637943ef813b05f21e7c00581e122e147461868507066e22cc05a88fb0275238e778863908120c341e688e3081a102c1fe8feb1de2)) (q (ReplayFast.packedGroup 6 0x15fa880c0072432216c59a8af50b220c344438d811b0e19cc33e8bef0c0e32b40778fd717160dfc1b09187231231944b0897922022ee2910c0b50771487e3398677243d48661fe9218a43f466c5f7521d9cf242ba90dc5490a05486642d8bb8800f071c0038867112d485e3d28702a42b228c85352138c7a45546ab8ef0a423249c13d520f89122272682c7351a09483660f86d51821482e83d8c26a41317c42b18eb302b61aba003c00722b11e162af87851011001e0e38007112d481e0d6920591a22412901c6af0a221ab2900c22f0e6547f642d9058800f001c822c85b20894266114837084cb39e482c4007800e0994613506f92c225ea449c041007641bc56640078cee19cc00388930bfa42645aa8bef179a0e347eb8f551716306c2049175841e20f46339038a13317f484c911d90b62d1a84cc38d107a19cc1868a4118ca216c81e8bbf1fae3d545be909917e9224e33b867b0cfa19cc003830d038e447457a8b3516aa224c5f7838d2112200c7eb8a4314822e2c4b08c65081231747f3915f06c20d7c04480bf0176083c510898707721dc43f7511d8cf619f42c8885b15b22c6488e4fe1861a3f8288ecb47071a422488e8baaa2d32dd48adcfd71751001e0039159a0863022882c8591805410e42d8bf08b371ce46dd4441861a0cdc1d983b101a6061c8824007800e2b6458c8b4717a22fec8218440800f166c003888707fa2cfc44383fd22b22e9a7f0c3cb1fc1456644383fd0c7e2edc44383fd081610341c685f922fe42245218a4b1b46279c671906922b1001e003885b16a91a9628c8c78800f001c3524c95925209ea003c69b0d3a19dc339830d000e456c0508b3116022c541c69089081229245208e1118ca0d8481c80ef041e2c946938c950bcd456e33b867b0cfa456c34d867b061a0e348bf9089148629046d18c6519c6440c8b484091582429a003c69b0d3a19dc33991fd2112001c52480a1162a384408385e10bce184c64ac48909922c32003c63b0c7e1a6c33d867d061a0e348bf90891486368c4b08ce32206390447a8c950882001c09d83b3078245d264ad0a710b62bd22cdc3ab0b364804806902516762de458085f919294806186867d0cf619dc9008af915722d4c5a18b3b0bf240fc41f840918ba458c5208c6522bd480633d867d24022c445688bdd071a20f488e8ba6a403480c05380a3166217e490052038cee19ec33e920322b72e24204837f18ba456c1e08bb6a4070c342fc90891482319480e9169888200f401f8367158111061c685f92112290c6d18ce3088245a28fdc1d7067146ae3e98ce68b37166c5a98b43235646d444351ab8bf22ae45398af9061a19f433d91b5110a2cfc82383c122c620fc5218d0d1b462584721912d076206f414982c7221545965248a070e39166e2cd888707fa2e9c44383fd2356459459891fb20d1459644383fd176e325644383fd081610341c6917f192a42245218a4b1b46279c6719159959245622cdc59b0d4b216c5ef459b8ce6071c35291650b36029c0518b3124031ac48fdcdb521111a962f48f431851166e35289451b2a42242cd912d11370e245db459b8d4a36548448c27128a19dc339830d23f60f041c48ab51136343c19b8c1103aa1edc2cd46a58d4a32548fec85b184d1a964be89630cee19ec33e830d23f60f041c4843108660ec41d982e705da1a948fe8af118a223dc09d91c51a2646ca8fed163211204ec52488fb1c22281c49688d10082002401d803f15aa09ec2648e4b159a45f457251fb976e45d61c690891486368c6718ac922d30e348b49174a35717e45db4c95871a20fc64a912ca2ff0e348d5516587fa19dc5d482e906f622041fe867b0cfa19cc8b28bb685d30fe486041c7838e0ba45b150e1879e21b414b83b0a1031f8484050a7881a102c62842e9838e0ba48538b5f21c22d948bf90a90c7219cc33b8b610c0e32b47b5811510a1293e3ce8a4ea11f0c4c847517fa14e2d7c5b290750c422d5c204900d18ba371c339917f16c2355470191fea1c3071c87082e8a3f3221c205840d10de21ac3559157079e144c63d51e187620ed418d813aa1c32dbc8538b5f16ca438452c8d9523c242a28fac61f13054786339867716c23f5c82050e196de429c5af8b6523f642a433986770d362d843048fd716ae40fc1898409107e2904632836101de1782634c20f18d220f2853cb6323ea2ce45b290e1214e2d5c1c18b5aa2ff21bc43583cf07a24782853cb6f214e36044438b610ce6466a870d1f516ca2ce41c790e116ca17e431e8afd157a29dc44288870cfa3aec5218a4b1aaa279c437886b079e0f448fc50e18bf2351c205840d0bf218f457e8abd14ee21bc43583cf07a245fc4f290e0a3eb2d948fa8b6f214e47f46aa8d81110e2d8433991ffa33618545ab8313230d47f68fe8b64a3ef2bfc00c801d0036285a8f0cb650cf619f457e8abd14ee47dc8f051fd8c7a47ee6b48b5aa3eb2d948aa8a431496279c31e8d5510d617e48ab886f079e0f446b491f5110e19f44428afd157a29dc8fcd0e123ef1fa485b50e1a2ae235c6d389010a2643828facafd157a29dc206840b23c3314463c878d216f217c5b541c7838e2d1c85b8389038e2eaa8b8c63d17a142de0e38b47038e2fc40e382e9208644a45498ad9163245c441e8bfb216e252c52f91e1110d) (ReplayFast.packedGroup 6 0x71c8228e0315ea2cd46128bb907fa0f041c48c949c07189c701527f8a8215f2701d21d111a216c701927f1b4625ec5d592d187fa4a0a93fc88d175649fc1fe8cd7259f33fc5fa52cd89a2112424052cba58e3142964c64d0b714b1e8cc8980a58b216c5be52c38daa3ac2822d04522113c1e0f08f06a583344c2d452bf910639e43ec8c14a20f441c88e520b8d1a1a2c89551079136441c9054c95992a4a0a95ec3af11094aee6448984a5733c5440452b7807600fc57081e1049d48de05392369ac3102c93847c18f82358295ac46111514ace8b981e116414ac622e84c0a55f1eb401a80370e114ab642c8b2aa55700cc01b8a8d0cba16fa905cc251772482c1fe8d9325054aa65138808a54f216c54a52a590b62f82951c65d0b714a86020803d0ba54a7e42d8ad8a53b216c58c529b9186013294cc85b17a14a0630b9280a52f013494ac253049e0af417c52938db6261a8e1c56500c226ba1e5c30d0796470a639cc731c814a462318793222d4a3e90e8c24a50b0e346c7521d90b62fe2883d21d250a441a946c60f1e85441e44d830d18462bb45968bb507fa0f0441e8a431b46258419b83b30762361c4428187220d4876944904d24394a2e2fa9076a51341345da489b871a226a943cf4317514a1693d91fc992b25f44bd894512c2141c68783b3192a0ec28fec8850fa647f2941c3c121894a0632e8982a4ff2eac93ecab517e549ee1fe927990b62eaa92ecc21249f217c5fe51ff8c2e19344c14c578c16315a85bd0471079071e1d5800716722d94927925d038e2d6c1fe90a90ce619dc5b18b61216e49e46b48d55233647fa93cc6390c7a2d7c3038f6b195a16d42ef80c5020a039c08a814b24e618dc2a48dfaa16f2d6c1fe8611110a177c25390b6a3ff47fc1c18b56a4ef17c424992758e2a20c42e750b796d21f8c85b52738e7a214a938c7e1110949be930926b1c8249b6320879710d549ae321926987a221ba933cb6d0fa649965b5885f16c5071e92781c710ce2262931c9e51f2e434c7205261879e497e3cc886ca4bb493c4338897038d496e1e7886ca4b31d2c6ea52578f1e21b292ac0f70ba1494e39b87049c3b122470e52518c263d0a927c007249b491c5b8524b8dbe082438b524988961474240524790b62d8a917cc7903520b9c62851df8d56060435851d3891649128e5c47b0c0a16d28cac0b301f13e4630485b899b3195c2dc43578cae260a003c30d038e001c1ab8add163a2d247c88c09079a472c5d683fd071233645e988871b0e22148e9919514b2294c52f894512be22fc89683b30866061c8c95195963a0e241e68add10da1dfc8ca8ab5196e2ffc0ea909a99b30e241fe8cd8a2f7061c8bd48e38396238a66cc59119b147364a28336a397071c00383571f2222628e2c6450c8e48f483e516983c2472c8cc51018c52299242ac8d3125e0f341868854a0b7300c42f8bf0a09f3bd41b94f9196922c7456e830d0756222c5d68c0507fa0f041c48f9112fa25ec4a289610a0e343c1d983b1110e32566c3888503ae061c1638c510fa632521abc007061a44041e6835715f22ae48278b430c7a3bc452c8a53128a257c8da83b30762221c6c08d87110a061c1638673168a314447b91c5167e0df48cd8b3aa09f0d5c88083cd000e0c348278b3f110e36043398b45195a03bc82d8b3b06fa0d847ae8c650d3e25e4219513d968e22143e9913ca09f46d41abd101000e071c1ab904f079a0c3444386730cfa19ec33b91df0c7a3bc452c8d5512a2221491791cd162a45a430a837f230d48be01e803f15aa0d9c8cd8ac0a39b0c34529895f07620b1c1d98a59128a48ec04488d118a224bc47d91cd0b12463c09d81d72385489e38287090e9e11fa8e4cdd31de1413e1e68867061a103420583fd11322e9c80e8a8316122b2431e8ef114b22974458894513ce489c8ab90a72382413c33986772391489e1cf85e90bee2e943aa8852a2d32c048cd8b14a2b7374c19b5129a14e449489a88a2a1ef35f483e4855996e21549174357a2020f344338007061a071c2c88899244e19cc33e867722b645a4894835714b2294c4a2895f066e43dc1d9516987120dfc8b4515b87fa456c80e5227910e0f34186840d08160ff480e8a8316122b24310839f10a61d2439e8baf176207843698de511ae489c52c8edf128a1bd4764833aa48b162c2e75243848a203a916c7990f2248b463c52419aaa461a91fc85f17d148f61778799101548ee015802d067548e63cb8808a46f02944074edb9de23b6c3555235819a18e42dc52338fc209ec49788d32463217c5945031814e40c2917c3b703ae09ea916ca9b0e6e2a7a913c3cd1de23fac43686410f3a390290fc5d5139238444495189825e04c40b581b6a203440488ed11d16a94406003830d038e44049138af5166a2f7c5dc83fd07820e24826867b0cee2fbc8c4921f0c2a44b45c58c5d230e2584220522b840a370a914c5850b9d489e186888b10b62fe45d583fd07820e24179843112fa25ec4a28961066e343c28383b3110e22146c3815303ae061c3f087d315b22c648928c50956f18a455b4ed7820e185476b52258ac6203a911c61118ad4406880922317f942561fe83c12129488e0e3800711160c345fc8bab07fa0f041c482f3110e10c4339903d12fa32b44a88fd701de0d845be52198a86))) (q (q (ReplayFast.packedGroup 6 0x296c442886b10da47148da8161053631e28e2c7d90f220b2415f8dc31402202a8e0c3371a26169a8dac53b235f063462851ad86c20b241b151ab8b16122c2e9517f844e0e741354d6f8b7216ec0ba8d6ea2f71d4c02784ee8a5b1bf437f852ca2d3006c00e8044a113122c2479214990332041fe8bb721120ff4205840d15062b2458491aea2330e3488c51538fe21caa640d089079a0ff40e3869911362c245db8a83107a290c6aa8da31de221b47f08c80a27b00cc01b85bea253217c7a98636a24b178c87bc54d1bf542ee22885b4952b11f478046618ca22c6c33048fd814e028447e4661952a1982844c3fd24f62ee2674d29d1669325694c8bde95c700245a891b5227921561e583b08a0f17bc89843cb837a0a4c13d4245a572296a10dc1c103cd033e2f785851e2e1742004cc95038e2154067821b048a189c00441cba2d23142004c00907120dec5418b0915920f341868d61110a361c1e581e10f2221b452c8a531dbe25144af86f306760ec41d981cb0dae061c05a8c528797451c429400999d2141c84483cd061a42ec1e58507211200244bc894125a22b8a004cef10c8e498432288d3125e0f344368783061a257c8bd83b11ac2002413d4ae395c60f34436877f196e07544428baf228e1c1285dc0850102021c8e34507a11233a42835089861a33846d18a8312f64b42674cae3079a2c8467f8b250e6e2c24968897d12f625146aa8cb710da07547794507879a0c3434c8d8723e20f2e52c8a5314be25144af88bf196e141c1d883b31ac2221496881d7030e1f4c13d892f15920222122c627019e086c122869919d242ec52c8a5b1e2a294c4af83fd15922c2487b87990f2e0c341e689452476220433991250cfe42241e5512587fa4a1c80e50f7910220246d29089881a102c47089df11b60c341e68945247622048e290a711621a0c2c2898921ee143c84485ab226a1b8c06988a6a1ef0c341e6923b238a48f48e0508980be46b2674c88107fa102c1e6830d15062b2458490bb14b2296c52989451e2a257c8968cb7066e141c0eb80d319d24b744044ce9881610346d29128848b086c0678ce907fa22041e6830d174e42ec52c894517564b24066833b048a3eb43c19088a1770ff41e6886d0f062eac844c3fd23b933a606783fd04360f341868ae3174e33a452c8945066e03349648baa99d30ff45d38b0915922a0c2058673079a0c3434c8ef110da498431c87970f0647b47f081551282257c1db8ce90cfe429c494827b037216e42da80dd175e11d451d4ce992ca3f5c80e4965a47e2f8210dc0cf25be189c5968aa715da086c84483cd061a259452c8a53128a257c65b83370a0e0ec41d988851b0e075c0698187058e236c04488a7125e454a4b2c3cd061a3bc443686450c8e33a44698c79143225943cf8acb1282257c1d883b3110a361c0c382c718a1259618684bf128a44d419b80d3126512fe4b192d4843742245ed83cd061a1a6410d8a59128a4b5a10dcb2d154e47c2067c627110e41345849289209a2b248bf80cf11061f7c18683cd14b2251491d8edf08161034628912503c21e448b486f2819f220c3ef87d914b63c5485d840b0812103482683cd21ee1e4456480cf014e029440840cf94b2294c4af8a5b1e2a3b7c0f086f30dae1b6488b8945061a0cec91d8de318a2236c4c6919919d6033c10d896500be0bbc2328811097e09328bfc3cd10da1e44892d0bb209a379c87bc37b21d6214a85dc40b081a41341e6830d15922c2485d8a5914a625144af8cb7066e141c4418e7903ae1f7c628892904f60edc0a99124a1770f3443687830f2e3bc4930904d15062b2487b840b081210341868fe102aa251c4a08d6712be0edc44187d90fbe201c8bf827b125e24ac85d8088a2ff075c0e1824aa1130e245da4855992a071c96d917f211221545fd91ab110945ee1e6830d12be0ecc6b08d8722f50f2e83e924307954706205840d11ae26ac853830d20fa159406a85ed238146b647b830d00ba143c2d580d3224a04ec0e583b6a30b1e44404517fa112157442ac3cd061a0e3441e8a43149235546d189611e2a3bc4436926124760cd46b08fe10f2e1e0c0eb885507620ecc442818723a248cc58c48559fc20c341e6923b110248dc42a5089879a0c3434c8c2315da2a9c596838d223246142f4908922fe290c6aa8da312c23bc44368fe10a32234c50c879f235a4b561d8876d110946b65218d551de20f344368da3071a3f84206840b235a32028c2cc23071a2cb45538aed079a0c3434c92df230a25044a5895f14be0ec41d98885058e061c8e391f0a30b308c96f838d079a2cb45768673061a0cdc06692d517b64b845f591851e862e1a8c2c3cd25c20e34186833701a622146c392e31de229644a89184a5c70e34896830d079a0cdc2cf908922c21102970c38d225a19fc2f79089148625842208884a5bf0ff45da52db992a226c944904d25b62edc584888725be220a96ec79725b94b7e3ef87d90a0e0c34670840b08120f3441e8a43149235546b38ef110da3f843cb8807119e41f485dcceb007642ea92ac58501a6167c92a52dd8f06215245ec83d0bde161445e496792ce297a96dc94b149a39e441e8c1f10be2fea96cc83d17f54b5e19b80cd25ab4b245fc4c95992a4472969c5a9208b34744d84e038b0a2d0a64ad107061a) (ReplayFast.packedGroup 6 0xdf420192a7146e22146c38f95039639641af41cb94de299c62889cb07ae009c4a789511aaa368c4c3897d18b221bc19a876b03964d1c40382a10c8a1e7a72cc017002a004c2e0939b074e27bc53e820f1542081c1028a6f14ce2a142018d871f2a02245108c51110a1f3c1eb830b06fa00cc018802706c23964079812b1146069c219897d12f6251489a8d55223e1fbc62c872b0f2e48b29cac94512a222fc19a835f047a4d1a1ffc017002a004c7ea85c10c4e4e6c1d389ef14fa0c2c542837d07fe0b9c105835f12a225f49ca8430a68f0f5c218533586160df420080f506c124660ee8918a23f0f5488f5205907e364c2194fd5a66a1894544913d151a005c00a8013146617bc2c28a7d0d320c2c542837d14de299c201883f148629045268d0d18ca353445f836126ae03d49ce9347086610c40d78fd524094d1e53e85ef150a0df441f8a410026005400b8a431aaa368c6328d0d0806293445f935706160d8407a934727254e7633f848f0b9d4d1e5428a7d08060c2c1be8a6f14ce009c1eb888518b2368419a8d871fce19149a35335802e00540098a33227a2a342f78a7d150a0df40198031107e29045268c65117e4cd49ce8e5902554e765428a7d002e005400981a7272239261be83fb1c914cd65428a7d06fa44f454685ef107e293445f8a4118ca00cc0188017002a004c51b83d71cb204ac0d384030865396653e830b150a0df40778e58a66700dc01887592665192e45989d30c9544f600b80150026186c99a913ca73700cc0188013025e04cc9ccc19302214e5e3a28852a6834d044435395802e005400983d727270f049c88a3690eb1e4443a539190ba27b29c7c60d0bc14b7e10792dea71b456c436538b8fa632929c4c2310e654e1e3f388d6a70b10441b093838316221a9c0c79b222e4dfe28a886aa6fb0f7492f537b937a174a522ca4515314de63a68706a6ef00dc01a874d0e154d0e4f4803700664d0a883c017002a004c8838a16a6eb17bc41f53738bd23dc2984ca3d006e00cc00b801500264c229b8c64510d5110622091eca6df10f427b4c938cf2324a9b6c0f50ba14dae459896b07c14da62fe8d76a6cf20f49b2c98114814d8e1df8ff49ae3083c1c38d7110794aae2f485fb0bfa4aac54c5361a01229e29afc809107612f438a4d3d8fa21b6c69e535d881a3f8a9adc5ef1d254d6628785111d394d5e9aa843302b6055c749535582c2057474953539496279c5248f15101e10b435853518fbe19ec441534f85d63f9c405534d8cfe35f29a5c3cd1fe94c0601b803526014d260f183d306694d1e1508c7aa68b103c7f38884948b005c00a80130c7218f45228a3ca687195c2de53419b0e22b299fc1a701de00cc01885e902554cf641e8a32a677269c27b46e99aaa1ba443553398b460ce299bc7f1233d1ba668689870dd2169299ac64d13d14cce2bc84f2a663129c5504e8b83c23a2c41e532fa62228fa996cd8708814cae0779329834e04a2984d3090b794c9e39493258e5e1fd41185323820a06da990c6d70db231c298fc06b006200d4135826f05a20c12960c1e108c232cc19c8831258126fe4df85aca63b185498dc3a710a14c66179824aa62f005c00a801311222a1401284b90f2231645508a590e8a4c5696a89eea6271f647d65311806600c48ea530f8d9a2114364530d85e62ac2985c133025e064c0db521989de486427953098cae27a2983c79100494c1606a930388c6116c63653018efe1e443848a9ca5ff26045294f338db63cca97ec85b13d14bee0cb81b6a5f319dc80852f78c0616e2742c1e31d094bd63d887af00e94bce1d28f48a5e301c403787caa5df0efc1a652ed8ba64bae798871aa5d31d5427952e7892a125c62943ed87d60fb403a483792ae20da972ca5910d94b8e2bc84f08967112425952e194b23b7c37852df94061c5a96ec3c714ad4b6e4048cf510790b0e16181c304f14b5e0fd8704a5ab0f5c1c481e1250d3d2e201830b1e963162968c6d50fa61bc495cc9432533367451352898a2247b28e1c86d10d60f6c1ec851123854a1e76f894524f71bcc921c833066948fe2848464a4774aec378523383f61ec43d78347069605c403a4a35963e006c00c8a34a42b1b64187898898d7076c63551c5910a08147904f5787ba1e74436455f8db20c3c4c344b98f221b4c3ec8885110606348e284b90e2a3d047ab8a03140a00bc28a8d9d1aaa28a4658886d246e20244058161053e39046d284251592235a25cc7d9110a47141fc88830da61e4402084b90a76157c5148a271dbe28146ca8d5519621bc46ec8dc310d621b421d82050a2a058414f91c72466264c24c85c30b924852919c515040a06ec6ca83f9131a228c23285890b3a485641d898916620d641938b0115fa47c61cc8370a38f01048e3455f8fb2220c29d84b9008222148e2818d0da61e4491b880911ae23844d589970abe1bc46448a5b10d6144434e85648abf14ec21d850f093219dc2b244b98fb2220c24984890fb21b4c3c886730abe48dc58a8a291dbe36543788f4509722c4441d8b3123a3181c2ef455f8fb21e448e8880b0abe37646448a5b110a21b42128a82a3a301043ec86d30f2228a45138edf1aaa32c43788dd910d621b4442829f08be05848e291c798f246d22afc0410fb21b4c3c888091016157c25b86f11912)) (q (ReplayFast.packedGroup 6 0x19d600b8013002a19d44f981cb14f200cc01a834d077e4eac53e93a714660ea42f493a9150a29bc5338027108629245208a4d140e319445f843108660bb4173820f06be20cc1b2871b0e2e05f49d6919d0a7a056c28c8c7a8ceb0a6454e92a7155200dc01a84d58e6a1c1a14cc017002a004c9d38a33254e2aa49d583a90bd24ea40e58a79150a00c401a883f149a22fc977843105ca0a6450f84d50eb20e8413744d5950a4ea49d58017002a004c9d38a33075217a441f8a4d117e4bbc2198299143e4eec548843109aa0a7452589e714de299c01389ef21a20b9c54693b30c4a2a640d493b711b6233c33a85130a321aaa9dbc017002a004c9d38a3314fa0ea42f493a9107e290c6868a4118ca2a149d58a4d117e4bbc21984d50532287c9db93bb152227bc8688a8d276616145248d670396299c01388c711d2013406b85a90dde116c1278207114d4eee30983a8a76f4eac53e8017002a004c1d493a9062e0d840798613147d4ece00b801500264e9c51983a90bd24ea441f8a4d117e290c68693ab150a06ac9ab8a990c1628fa49cc3170b12261a26ac0170026005414c8a1f27522a149d58a7d274e28cc1d485e9107e293445f92ef08620b945218d9d254e2aa48ce8205127227bc11e820f0de62a8436a873f145a1fc47fa872d146e13543d38828a1a3187c1d44939806200d43ac826885334ea454293ab002e005400993a714660ea42f4883f149a22fc97784311486367495393b7233a0af414c90d108be1be437881bb047a1b4c10c82f719d624e214cc017002a004c9d38a3325de4edc8ce820527522a149d583a90bd220fc52688bf08620b945218d9d254e2aa4018803505320bb46588a7515421d0413450d1a7522a149d58017002a004c9d38a33075217a441f8a4d117e4bbc21893b7233a0af42198a491c22290c6ce92a714de009c9d9815b18f224dc86882f7151a08f48a5519d94fa005c00a8013274e28cc1d485e9275220fc5208c652756072c53c903913da3fd48ce53b7802e005400993a714662a149d493ab14fa0ea42f4883f149a22fc9778433086229046328a491c22290c6ce81cb14de299c013829d276e056c28c88cf1c8224349dd836506be05f44198317062a229c22a86f503ca091c17384cb098e14c446b53bb94de4edc28c802727522a149d58017002a004c9d38a33075217a441f8a4d117e4bbc218829d0866056c63c89ad126e292470892a7057a434417b8a8d0482118426584c70d524ee62988568a76f4ea454293ab002e005400993a714660ea42f4883f149a22fc9778431053a292470881cb14f200cc01a93ad2766117c28984cb048229d49dac3a106954ece00b801500264e9c51992ef275a2a149d493ab075217a441f8a4d117e10cc2188a491c224ecc8688a3ca75b29f400b801500264e9c51983a90bd24ea441f8a4118ca290c6aa93ab039629e481c89ed10de46769d68a36a1a346741d48a85057a186c86881a9153146761d48a850356186c54c50d1a54e0ea42f48a6f14ce009c7208c7911ae240c49b82f7048246740d790d115214ece00b801500264e9c5198a8527524eac53e83a90bd220fc52688bf25de10cc5208c65148634346ce8a6f14ce009c23085ad0b4a055c41a85890b0e43f4467835f0376229a977c1cb14f200cc01a92eea6c71ac42998566a54f005c00a8013274e28cc1d485e9254e28dc9d481cb14f200cc01a834d26024d8a9d8d36306994ebe2308e37106216a299ec4930acd0ea60098015002e4cf44f480170026005453e831307514eb6019803507d20d3299ed33d275729f42018a84a67b4cf49d4c1cb14f20dec804533d839629e40198035267a255c526883d27462ab29d0c037006a1d24383533d802e005400993a112fa365499e93a7839629e49d2c033006a4e8e1d2834aa74329f41b080ef039629e45428033006200d41a683bf0866069c09543a990c627b20e5c3a91522072c54c8a85139e29f29cfc2f3244942f61e990bca7370f4c19a9343853210c299fd343146d291631e8ef0875329f400b801500260ea430a8a330bd22a148ce8a8d06fa291441f43a983960ea40828069006200cc09592fb0bc1458e30485ba948b2a1453e840303962a642e0837d1fca22146c39163148948b631e8da0a2c72a1453e837d148231941858fe71486368c20181cb153229bc533802722be3144069910307a60cda1d4c013002a005c1d48f5da5fa28da522c5c1061629bc5338017002a004c2f48615146620fc8b18a4118ca3f944428d8722bd0ea65428a7d0806072c03481b707ae29144378f5d14be22fc1d4519d8c123dc289ec90d03cd242e29d87148753072c54c8a8514fa0df421981a908621704185831f14ce00cc0188017002a009c00980ef267e04ac09486150c2618241d48a3315122a3411d883f22c6290c52080f91b463194477833506be242c14c81bb233a079a0e5ca850026005400b92a7146e0f5c0e58a3f0c1e29f4185837d14de299c0198031080644f41b080ef0256069c219897d128a0cdc4428d87270a02cc8af513d87ae29bc5338027129e25446aa8da312fa31646d08335268e10cc44388851b0e0a8428c815b0582060463d4fd58bf620fa72ccceb04310ffe31c86ca83970ffc00b801500263f542e0862727360e9c4f7913d151a161453e830b150a) (q (ReplayFast.packedGroup 6 0x13b4277857902362a6409480ef232d247e7a2806d153a072c2e98f8301de247a034c85d00d10fde2448f8280d7041c0e54069806600d4035806906960fda8bfcda50ad1115e019803508ae4aba554c1030139115e7a28017002a004c7ae8a33108629247088d671486368c6868d9d00da2a7469c8a8d150a299c013917f1552460453a87590e822a244f984610da61bc465982a103b648ac06980d525fa144c28c8457099631c498ac8c300954bf65378a67004e31e472088c518e2012c24684c6a457368c6868a6f14ce009c2d485ad106a43bc28c911f1c8146060368a9d14de299c00b8015004e004c0f08c73143e1cfc4f98e0f19e2118c22d922b06220c3c63888a723020cf41e983d5119d46060368a9d08b6118c0f08a6f14ce009c94d9181053a094a915c06d153a07845378a67004e0ce485e918098e701b454e81e114de299c0138461196645bc88b883110661b6436b85190b52447c85e8c72a2ff3d1400b801500263d745198843148235345248d671486368c6ce806d153a34e45468a850396200c8bf89ef0ebe07841798f07156a092c51689ed040a0dc420b8415013a1fdc9bb517f90063d1400b801500263d7451988431492281c0e5917f13e64bf41b8806d24562a7297ec01700260054401917f13e62924503806d153a01ac0188035060a48ac133517f839601ac018803525f93d7600b801500263d7454c917f146e223498a517f9eba2a6400a8013002e402450b8a85265622448bf8024a6573d7454c93158c4e21428bfc06d153a005c00a801309721e4462d8aa114b245fc98a4f5d8026005400b8f5d002a004c00b9009142e34e45468a850c7a368452c8a5d138e279c99592ef147d4cae01980310cee465c99586ac9a733dc469c533f880e31ea69cc017002600545198013002e005480493a7267e00540098017142e2a1469c89e8a74f3d144214d3987ae01b454e8017002a004c5218d551cba217c516411b839601a408d8d39036d3d1600b801500260dec7a28a3d1ee228cc8048a1727430e2c5424f718c423dc27a2cf4514b2271c5028d9510764e82977d3ad03953d167a28a03138a4bbc9d0caad274e4e829d6c61526214e9e00a8013002e0dec8048a17039601a40198031150a0e2453a93a727594e8600a8013002e0dec8048a17039601b454e837306e203bc083820515222a141c48a7522fe27cc9d08dc30eae2aa29d6c06b006200d4133826b0eae0c129d5c06d153a1b4c0e5837306e203bc08382051522161424992eca75318f474e53a786de04a409781950c4e06da9d2ca2d26f3217c4f44f45802a004c00b837b2012285c7a289ef071228ea7a2d2ef155a0dec7a2931f06f64de454253a18b0a00dc0188017002a004c8cb85d3153212242498a1f0c4613ba9bcc017002a004c804884f142e22444458a99245a28da7a2c06d153a005c009801522fe27cc3698d9d0eae1d6c0128a891e8a118451b86f10f022164516517f839600c401a874522fd4bbe1bd8033006a4bba994c1cb006600c41fc836f265210d29bbc1cb06ea1ccc0778489095a2a44980c5850ba54bf61138fa7060a099a977ca8507164abe1a58a78a5570efc7db52a782fe0604443430585a60c12883c1071eff183c6cf429985ba08ca036c0150026005c14c8aad274a285c01b8035220e3dfc3a889ef001227b40368708a20f0a649d08aaca1a30bcc1eb8fac9fd30bcc218887b90da14de6aa897a853300dc01a853715421c243838735053220e4019806d15023fa4433887b069a441a7f4c017002a004c51b90d1006e00d4384877f002e0054009829913de3fa47f7cfef107901b6035806d10c221743e450d18a6e2a8401a80370e0e005c00a80130e6a1c2401983bf069a285c8688a2d255e28dc1e6919d90c227b2868c0150026005c035806d0ed24bf43e44fdb840a0de229bc037006a3f6c00b801500260a644f78fe9107a292478a8a431aaa2a14868802505e614dc40587d1145a4abc4368a368a6f2a1400b801500260a644f790d1004a0bcc7f48033006a0efc1a68a1707ae20f451b8a49255e3c5429b50d1950a005c00a8013053227bc7f48037006600d4384877f0f6e28dc41e8a431aaa21b462c83bf069a29e27f4c37b071a4d8214cc017002a004c14c8a3a9a2318e443547d58fb2202a29bcaa50fa2202a14cc1cb073600dc01a9379002a004c00b8537142e0e2c14c87d5146e0094980883d148629f66aa8c588fab005c00a80130faa4aac98f8753143d14de0e58033006a0ea61ca834a8533005c0098015075227cc0198035107e290c52488d9140e0a641df834d142e0f5c1e983d5078228dc9578aa50db61f5401287d10a6e1c5a3eac7b726ed14de00b8013002a27cc55286db14de009c38a8a710faa003c0e191270ef6390429b8fe88fab08ec0e583510faa244c10b4a71859222123eaca6f004e24a463c82c3224d0a6601b80351fb60a6215ec2c905791ef616184f70ef519d60e281bb06690af615e8430853320fc5248a071e2a005c0098015075227cc0e58031006a0a640128ff5146e4abc55287d10db6202c38b82e5040a1f521d4c037006a344214cc017002a004c9bb87b714f9072e5388033002e00540098035039629e49d483a90bd24e9c51992a715520a6454e834d077e19d453a93770efe1ef453ecff5146d) (ReplayFast.packedGroup 6 0x33406e845108da27749d781d503c22bec3a3822104d14ebe37a883306714e9e1c58b0a9d733ae47acd3a7107617bc5894eb9961639bc59b8f591486355431c8eb916353d6658585c1015e02ac045808f0d9219cc7ac8696a75b13c425984f2a757290c6aa8b0b015e02ac045808f07ae368472e863916561b2442f8696a74f02ac054808d0116023c41e837b02662c2c074838b23ed4e861e38b72998707846618ab4a6ef1d5c1ce884ea6e71e043b94ad3906a2b4a9b0cb731ea22e72999c8bf08614cc61ba829906e541be1fd8313156241bc1d8531f86960d1c0b8931ea65f0d1c995c3e507ce01d2994c34b068e1c1438381710a524c7e15b8074a4e30afc93853178e8a342a93ac86b10de1e5c1e88e40943732d46a6927483830a8419580611c82261c50d86eb03821e7c3708c70a623114c2d1833d066e0a840df831118d94c26170842101321ffa97ec6070b694bd6295817500e94bbe31b8863032205940a552c185a220a2957cedf128a490c37a52458af2185c36352338912124c5bd86030bbd48ae3a082250e5539d63cd8e7492df0f341ee841312de39022abd0d30d561ab42ab815918f5482e581801b0032007451c51c98c9a4bda351c6a310de46be34f869b24091a8e52c8a5f1b2a22fc41f86a3086545e64428d87254e0b0462851778bf64eba8b4c02f005a1be2895c72b0e5212841168048a1fb018450d879ea0571bac9215021907a325c454500786160df41af4f8d8ac218ec0194f71835618fc3564f4589c61ad26b7c2f118f50fb621d92448027004c1f64ca98026482a635c01322d11f0600987c098bf004c97a4ad7802648ca556c0131add2a9600991769543004c8954a9d802645e254cc0132055024e0098092951b004c803409180260242022c013008902560098094808f004c0234a8980264082024c01300912a160098ad68cc7004c33147c780261f1a3d5c0130f5523b600988ec8f7f004c3df4a81802632a203ac01300e91ece00987b294f3317c8014a758c3e04aa50bc16902950a16154828480db004c03646b787020c2c7c6883c839714cc8d7406d8f9e1f6456b89f280d30d241a683a3040100de3408407111100ce33b86aa8063118c22d8c6a804f077c0ec8c6c802f076c1878338802b1d5403440138396004c53c839726c2004e01385e9002e0054009803106f64e845568f71151a3d145528a1f15322a141c48a7526661d6c98f4031804e17a40e58037006600c400b80150026285c5408a330bf617e42f78a1f153228fc083812b00da2a8425385e50d6e13aa036c06d153a005c00a8013150228cc0138a17039617a42f78a3f26220e6c4f781e1150a20f45218d9d151216846784a81942e009c5528a8115312a960e58017002a004c2f58a3f073e4bba540c0270bd22a045524f458bd2072c00b8015002617b49974aa580da2a7400b80150026214c428888d262e28da540c39f0395285e0138017002a004c9b98a3c806b472465b402780da2a740e58017002a004c7a28035073e0e5c1cd8a33142e27bc54281e11086290c9158aa50daa3a2c3c3878b146e4c246ce806d153a1bd401390fd01aa2a044c3522b8026005c00a806d153a072c01a8397142e0e6c4f781e1150a0e7c5198f451086290c6d18e43233946063ce83d910d940263a08dc09a2f118468b891e94df2234034c6231099009e0368a9d14de009c6868da306720cf441a83d50b52118c0344fdb87a6078c19e4f5d8d22178269cc2ed03be092a639c7d9101d2aa60838f430bce184c2584a919fb61c5a544c06d153a07846ce8da31c1e33c419e833905460f54540c06d153a29bc013851700d3116c0348e4094cf043c1bc49bd8972009248fc1e1258220cc65944ed87f2115e3f18884868b0b94414409d88aa1b5c37a406994ce009c188830f18e100d6019803500d22a2463992ae80d7216451b4069950a005c00a80131eba28cc22b8069004a4c7c4f78f4500da2a744218a491e2a281c04e848900d6373c9988a3e813b00dc01884ed0aaa42d43e787d90e522a82035cd39151a161400b801500263d745198069004a3d140368a9d108629245038a411a9a072c2448dcf0ba62a8407784a506e602741a2406980d22a0454280150026005c8048a171eba28cc0368a9d039631cc50f806b068a4e9c1b983711486368c55a8a7504462aa21a2ca81150a005400980172012285c1e084571eba28cc0368a9d1e8a00c401a83f9107e44645268a75117e09bc08dc2e5086101ae22b8017002a004c7ae8a331a722a347a28037006215bc27684890946129454889f30b0a4dd44de891e80d3115c01b80330062005c00a8013006a01a41a28a17023628fc6398a1f00d602742b784a309d901ae0e5806b06e502760e58417082a0272639c457002e00540098f5d146634e45468a851e8a01b454e81cb006200d42308843148629346ce8d0d1b4622fc6398a7504d6089c13789f305ca1b4c71b8cb303b6078c915833326524eaa08dc069002a004c00b803500660d1450b84571eba28cc69c8a8d150a3d140e580310b0a4dd45218a411b3a34346d18d4d02362a246398a7504d6089c4f98493123d046e69c8a8d002e00540098f5d14663d149ba8a411a9a161422b81cb023612242e9891f01de2a841b98375045e129420b809c82372a3401b80330062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x293445f80f7031205f47b18b0a8b97159c5938d8b09161cd4597873b15f623046fe8b0f1566027c53680f501e60e1c4218a4118ca35342e58eff23a635f472b8c529dff362c2b38b2709161cec57d83871086290c68688c101de02a4055812b019a1cd45978dfd161e3bae78c8ea38c723bfc7498b128b970e1c2e54e57881e1f8444445cb862a081c72b448b8ace232c78c8eeb1182122c2e588350ace2c9c6c58b231eb229044658f191bfa290c5878d0d149238446a68f2f1626221c44182cd0312368c046808b011e2c0c79a91f71ebe14d43ef84c1165e11443a085b715f603347514f5f9566027c46d88f12515122e2b38b2716463d6452088cb1e3237f45218b0f118235344438883059a1f3c0c48da31566027c046808b14da023c9ce85cf18a2236c244848b1ebe2c0c79a873323ee089c2af8afb114e0e340f080b306220ce27afcab314da03cc1ad92c69e6b159c4658f191182221c1fc80ef1d730e5c1b94d8b9bfa2c3c2b38b27118203bc752883f148634342e0808f1d722c8c4658f191e5e2c4c44187cf0e52362c2574f2f81de02ac054858508c23cba75ccdfd0ace2c9c46080ef1d4a20fc5208d4d1d723c6444187cf1e6a163c2e0808f1e7b12bc3944f35962616147e485ce9d7339bc59b8dfd161e23040778ea5107e290c6aa8d0d156602bc056809f14da18e4435886f0efe0a8c75c8887110606243e782cd10522cbc3ef8eff0f2e3144589935518f13ae67378b37118203bc752883f1482290c6aa863910d61dfc58d8d4d0cee173458f864d16263ae422887029e5f16a4728c0cd025523067288b131182159c41d8585011a022c0478a43148234346aa8d4d0ba2465c78c8f6f163e18e446586510b4a2cdc4acc45112b221aa728c8c11bfa2c3c05780ad1ca218e458d864d0cae3bfc58f8b37165e19dc7ac8a43110635543e7886b1df71dfc4144e519182159c5938f191e5e42c42ea48c19bfa2c3c2b38b271ca21cd459788c11df62c4c77f85b49df7159c5938e510e6a2cbc39d8afb1bfa2c3c559809f011a022c536808f0b0a20ec5218a49148234346aa8f151a9a17442e991bd232e1a0478c8f6f163e18e43288d99166e117425b886f10d60a8c9aa8c7921023142460c4511df63cd45898d99107618e45208f1911813cd677d8e510ace2c9c39a8b2f1bfa2c3c77f8f190ba23cbe4d98a4b1eb13bfe31c8b1b0c9a2c7c33b8ed09df70234045808f0b0a2c4c7b78efb0cee3c643268b1e9df7159c5938e51011602340478f6f0e6a2cbc73c8f3c9ca337f42b38b27011a022c04788cb1e323d644418a411a9a17542e88507106216347b78b131ca22bec3a08f5e9ca3159c7ac88cb1e32221c5218d9d1ca216d2751c38d1e6939465878b231566027c53684510dea07648448f4e9bfb159c5938ab3015e02a453684b51df62c8c4658f191ca21d1c39f8f5915f62cbc5218a411b3a35346fe85d50ba2220c24488310b1a162c3ef84eb093611444c986f503b2228a6fec5671df639447ac8a411a9a290c6d18d0d1b3a02ac05480ef1d4603bc593873f165e1d1c57d88cb1e322c8c55980af015602a404f808d011629b4047812b019a37f458180f501e63bfc22883ed09d612242e7858511062c4c3f087df01d231448fb801711453bfe066808d0116023c77f85a9162603a479791f69bfb02a4055812b019a04c43a38afb015e0234045808f1bfa0e5c27591f708a23cbe0f093ae9bfb1c946fe4eff9566027c53688310b16220c37a87e10fbe07646294e518ace3bec4658f19164e170405780a900ce13c427984890892121477f883f148235342ea80ef1106221c3e780ab015204ac06e912b1ca22c0a78cc0af015619cc33b86c9163d3bfe05680ab01520234045808f06f604c409980c5022203a44ee822d23ee09b41c68afa9df7159c59380af015602a439c8cdd09e213cc589848908a2161475c89c51366343452585a9107e033478c4eb98b0a02bc05580a90b9e174c339867701de2c7c36486390b4a34345218ea3107d159e05780a921763d645248a41140e35349de85671d722c3c77d8b130b0a173c24484f10e96379c5974eb99a9a2acc05780ad013e29b42498dff0baa286c418858d0b161f3c3ec87e30fd6221c38d8b2f165606243d290df1dfe20a22b3d3bd1646159c75c86391cde2c7c9db8b369df71c342e08f2f0e9611ec5978efb0fb2286a9dec5f31d722c7a85dc0af01560234045808f0ce619dc7b78b1f0d92193458985ef1076290465a8677163e022c046808f1ede02ac33980af0d92193458985850bde194459b86390cfe1a04559809f14da20ec6cc8a4308a234346aa8efb0b4e21ac437815d0a2e0a8c63c8c5114e31fb4538871c8acf3ae458f86771d722c7c2f98b23107629046a68a431a1a2c7c9de90bb1076292c4f38a431b3a36543698ab3013e02340458a6d011e1bc437a82a11ede216c59b871909723e5c3cd91b71b021fb40308c79135e31440c492a71f3a159c35753bd811a022c0478b130b0a173c77d84510b4a18f459b93bb90b63dba9dbc6771566027c536883b1486292c6ca8d5513ce3e5c4358719236e36043ce879b0fda324c63d53ab8b823d642f785f516262c3c9d58aff276703a42dc53ab9616023c04580ab015e1b2434b8a431b46367405680a907164eac59b8cd90b6a) (ReplayFast.packedGroup 6 0x4fcc3e78ea51496279c5208d4d1492359c04f8a6d0c3e2c4c2c28f711f1a173c24487290e661d1c1028afb071e0bcc69c825118f22314026507f965e070458f8b330be60d44559809f096a158c35781a911b623c483b84890e521ccc1138766826f2ccc07881c1163e17cc9f987cf27ea1cfc58781c1163e19dc8268d81160e2184202840701e2070458f85f30cee3a9452589e7148235345218d9d27e6019c1a88ab3013e29b459581370daa1f9c64b86f311b61e2c478907f20ee06ac8a653f5966602bc0568829279e1dfc59581371d214fce44293f187fa4fbe79c8b06a7db1b4c38b53eb8b824542752c1c1163e20f441d85e90be63a92794c791165e1cf479451978bd6465a9f4c7870daa397437983bf03aa0d1a9f3c34706e24f960e68200a7c70e3c41e53db8f2a3902956cb2f0fa64ab2796c7d9165e222c79640679cde019a85dd09d1655019e0338b03080642ec5958ffd165e22140e080af015a1f3c3f1882910562c9c39e889680cf1b9c032806721761f2a9e7c1c1015e02b441688290f4e225a9e6c61d277f1d6c9d5c3a710a53a9e0ad843283832c2c79c8b071d4e070458980af0156186c36493118ce6413292ac0cd066e03a457f51ab87ae0c2c19b4fb982be47b27a3c77f1f713a9e0e08ea716253b6644381890ba13a861bd8ff4916f22dc4e241c1961639bc59b93ab0bd2183c3128b17161e16147508a431aaa3744686845d038137461ed85cb8c8e21ba0e0cea1149a22fc9d5860f162e17a42c28e6f166e3b645998a411afe3d1c34c8ab3013e29b40e08dd1116631e446b890527864efc0d78885164e1f841608b2f086e0e3c1c28afb16061d042e54ea1a75617a476c93ce9ba30f64559809f148629046aa8d7f10da235c3ce878f0f3210145918b2b165e22146e887ed164d07060e093ab0c4a2c3c3078b170bd23b645998f471cde2cdc34c809f14da230c48089ab1c8206bc1ec91ab071e0e1457d804b160649545938ea11f4e172c6ca83f90e822cbc178897d27b54956249883b148629246aa8e1110da13243cc917ea3570f649ba8ff5149a0a7445f843883834eac3078b170b0a189458785e91db22ccc7a38e6f166e1a64559809f14da0dec9ba8a43149229045268d0d1aaa368c6b38c651afe22fc0e08403110a4d5c8d58aff07422bec22e925518a2235c63c82ed27b5495604f8a6d05ce45b421b8431053e31f222ec64508ba16928d5cab3013e29b46d0830b0c8a3f9c9cd8c7a838339bc59b8f471db22ccc9d585e90c1e2c5c3128b0f24aa19cc2c2837b26ea29046bf8d4d1492359c5218da31aaa343434c8ab3015e02ac04f808d011629b40478b0307360e5c57d91f707ae368462c86390c8e191498886cd0b522254069880303820cd418791ab110a48148b69192a3572acc04f8a6d080a4f0c46d88a311e203dc8d552558b0a0dec9ba8a411afe35345218da31aaa3434559809f011a022c536808f1c4e221c5818405072e236c8fb88f107ae368462c92550c8e191498885a8a7573b64599808d0116023c078894d27553b6605780ab0116023c2e386270d924f8c20183fd16062c1c76c93cc9e8f101c9f18b331e8e221a9f1c0ab0c4e171c0578d310d914f8605580a900c604cc09880c501d94f7e1cf88529d433a843078ead10793d1e046808b011e1a0458b894d1ede183c7a353dd870a0d929edce6f166e1a6404f8a6d120239040d783d9086935be1758d6ea7b31e64178880aa7af16146cc53d58e061c241318764a7a711846cc53d18e6e213a9e7c83b16654f364318696a7971f849e4c40f11094f1e1ec87991fe94f163cc886d0536202a6bfcd4d1afd4f0e559809f080a101c62853c183ea0d329dfcab3013e46dc62893bd880a1fb444253b78f2235ca9d5cf471edd4b1e1e3886ca3f70f6421850bb811a022c047909d90be3dba844c5330a7e20227f6c7d31e153f2639d8c429ec70bcc21c4f5f8e661ca412d87669e8f02bc05586c90d0a03c458b4ead870a3ab2752c3851d4a3d1c58b4f598f023a3a7a6c29d08613cd61bc825b06e5325e41d8c970de929e62fa8a7896372c6c4a685f30bde3d3278cc7870de524c605580a906f604a407f893116053bae6d18d551d470f7c7f6833c9caf1a147b74e519b7a21aa6c2c7911b0926ee3c189ba9bfb161484e4d8b8a6e10ca6becf870c7a289c6aa8efc99bb158c230880925321bc249fc63d119711846c248c1992e38da2b3c313237d03c62b38b2701e217bc2f985f516262c7c587848b1646232c9d545cb815a02a4113839b04d9122e39c8cdc81e3159c5938dfd161e23040778d8b09161cd45978ea51086290c5258d0d136603c48e98f190b963a8a078c8c101de02ac0548e5101e1172e46080ef015202ac72840f19b1623040778567164e122c75288431482290c6868735165e37f45878eeb1b1623040778567164e122c39d8afb1d4a210c5218da30b961cd459786e7156602340458a6d011e39e40788d7d23ee3bfc453893f0b1a02f44c04d7d960603bc79740f18ace2c9c6c5848b0e6a2cbc6be88c101de1cec57d8ea51086290c6d185cb160603c472b8eff15fe3cbe05580a9072e04c277fc30f23f503c6559809f01e2236c3f08889080a2c2a72bc8c101de3a945598a6d114623bc2b38b271b16122c39a8b2f0b961cec57d88c11086)) (q (ReplayFast.packedGroup 6 0x2c7c595c5f90c7a39424eec3cd2719122e1e3930c887f122c599843f00ce2c8c4a6c75114f924c60338b230ea202b40548b2a8b8f19ec6f2448b8b8e10fc0338b23091607bc4ee80dd1262391c0338b230b8e10fc24581ef13ba037449880ab015204a407f894c8917023c046808b1ae647dc2e3848b164e070458f843f00ce2c8c05680a91c7e03744ee8e6d04de099c3a68753043e2cbc5878b030ac60e043ec92da9cdb0dec1cd8b0b160620f41eb830b1486368c92a4e3f887e38fc1bd8e47873625365858b03011e02340458d7323ee0c2c1eb81c1163e391c52c8d95222a38d44a64e47811e02340458d73255938fe2458b2703822c7c21f8067164602b405580a9026609bc2f486090c3e1d3458b8b0f10762cbc2498a431492158c6aa8e11098234447364d73887e019c5918d4383f630de07493b48b8f019c59184750b8e17044a690dc8b8f019c59184750b8e16f407481c1163e2c5c2f9808d0116023c8fb883b1486355462c8b0a8b8f18e40e08b1f162e17cc6b9448b887e019c591873b1e722c1c2458b331d322c0c2e3900c965707ec7234b1b879a21b2245c48b161e10fc0338b230e76070458f80ad01520234045808f0bfa2c6c1bd826f04da07ec1138e3f23ed2c6e7fa83c7161529f631093aa8917019c591861f0915171e2e381c1163e19cc33b8b171ed6181c42981151959156e2019006887f29f4599843f164e2bec2ad8ea51615156e0e08b1f013e02340458a6d011e290c5248d55140e21b443586410c863dbc431885f160e2cac72583cf0db61f8c10687151106471c442443f94fa156c5998f39160e10fc41d8a431aaa4b1c585443f9636019c59181c1087e30da2adca7d16662bec581838703822c7c41e8a431aaa2acc04f8a6d10d63f9443686410c86350c597855b2796314463c83d91615350e045808d011e3dbc0338b230e6a350c5818c5d1e9d350e0e08867015e02b43e78897105929f657d85c700ce2c8c046808b011e3bdc31091f714fa2cbc3a48b0b18b20f5c1c48a59128a214c1cf8b030b720c2c92a4a7d811e02340458ef723ee019c5918d43161e070458f8563161637a453e8a26927f1b4c49f53f7848e132a9fac1cf04014fc630f85b8a79f08041a653c38b5a4cf6066834ea5d303a42de52ad98b247da901cd4710d9453e1eb92d525c929ae6448a6a81e334346ce80f0a29b087c1b850ed803e03b2718c3fb1c613f7e1d0861f01d23fca7acc43308720afc17b4f378f2221aa796c30b06c53ca6230863d1b093c6e36c81bb0de53b3636a8f589d8b1fb444282c927d9156e2ad87df25b5019e0338b0a9a730efc69acd4710dd12ce52186d31b3a1bc209bcd3506c503c67ef85a480cf03c4033914f00ce4fcc07881370f9e070458f839f09662c9c69c8b2f0fa62cac7628b130b0a3b3459b8f290c7a22dc5158489161e1d0c3944ecd80ce4fcc3e780f109662c9c09b839f1a724ab2762c1c11d5b41d442c88989a73070458f80af015a1cf476288290e522cdc3bf8489116e2c4c57fc62124e522de33b85850c7a22dc2e744b380ce03c41cf81c1163e19dc2e093f3026e02bc054808f0e1a1f647968b2f166e2bfc589863d148e2c3c314875525d212cc2784aff8e1a170405580a9011a022c04786211dee3cdc4298133026247dc5878757019a03bc1eb849315f617541c481e1138a1c4e6d1833c826f070458f914f0b8217c42f58b0f16260e7c55d8b271e6e3c6a078d3f300ce070458f8b33026e2c9c3ec87e301e217a42fc85f316262c5c766810715fd03c60e08b1f1d5a2c5c33b8b33026e2c9c7528a4b13ce019c1a893f30fd61fb43ec8b2f0f9e1f8c59593cf1492359c5208d4d01e243b438986af1a72101c6c04d399566027c46d88e111e226bc99e90768e27070458f8ab3013e29b40d581a911b6235c4788e4120ee1c4c2498b0f0eb22bec1c78d38a1db3a9452589e7148235340e08b1f1566027c90181a911b623c483b8493161e187c58985850c7641fe2318d989ee30a7415184389e5f146428986b09d5b4fcc09b8b270fc61f645998067020e3cbc7568afe9e5f019c08381c1163e2ccc09b8b271d4a292c4f38a431b3a4fcc3f687eb0da6027c53686130c122c3c5898e971c6e41fc150888127863dc48768c7895ff3a945218da31b3a1b4c05580a9013e02340458a6d011e04ac0988f2f019a0e6c8fb8fdb15f607847458cf1067a145c1ea83d721cd10fe0e08b1f0bf217f4589843f161d04de09b8b1715fe019c9f888870ce63d0a824c29b05ed2bfe09b8b1703822c7c599806727e63a9452589e71492359c559809f011a022c536808f0bd2184c58781070c122c4c57f907f07f222042038f7106e60de41bd8397073608148fb8afb1a720784824842d049541fe23081c1163e3a945218d0d1b3a2acc04f8a6d20fe45dc2d685a90c7e20c44438d87196619f4150916aa0ff11840e08b1f1d4a290c6ce8067156602ac054809f011a022c536808f019a04a41cb839b23ee2bec0f080d3192e027436c88871b0e229c33e88da95ff17a4599806727e61f3c7528a4d117e29246b384050fc20b0459793f50e822bec1c7916d086207540f083bf15fe3e361cb8346826f070458f8b3300ce4fcc3e78ea51496279c5208d4d0dce19dc09b8b2f0fbe1f8483f8b0f01e2070458f85f30cee) (ReplayFast.packedGroup 6 0x511e40f86caa88b1f8c5f35443868e3b2c1a65441968a0e3c5d44d07910a361c6834f4d85463d329a1c29f268550fe1c18315040e39ea97ac37b069640fa031c06325e94c7e031931ea65f018c997532980c64ca2009c063002532a60318ca898d7018c63547c180c61f0262fc06318bd2b5e0318ad6955b018c5564aa580c62a9254ec06315392a660318a988037018c00d401980c6006200ec0630039198e03186628f8f018c3e347ab80c61eaa476c06311d91efe03187be9503018c5404c9f80c6327a03ac06300e91ece03187b2a6d70a8c9b5543d8b0a4d949ba543b8b0e162410a543983c632c41518334a86f1cfc3f984a50e593aae1cd8eaaa86b2ba45768ae10f4a1df2334c6b30cd150ce03186590caa01d2a18c16d1e913c0e2fa8f02a83f0e5c074941e9e331b5478c542f873643028f2c063003a4792a16c54d0aa23a22a15c06303f64b5c3838529263d50a61c2883ca84f17ec41d542588062ed2a11cb7f041e3002908c3852421508636586cf0a4615f2908d21110794cae031932aa83f3d241a5941d8566506e0ba83f4a8330adc15a834e8a6f14dc96354179d76292c4f38a431aaa365433b85850be618f438c886b1b323e5c443886f0a2e0b341518da6a82b3aec52589e71486355433b85f30c7a1c647f586ad22ae221c95382cd1c7d504e31e8f2aa823184c2ef51d780c600748eb4ebf80c60dd43978ebf0e55503e16f8230a81b018c32d865f00e9502e2f88dfea813100c444540780c6006c00c801d13d95016031847b13061c0c3838af30a560ad403a4f319e62175209cc549089a1402068c7450e55030e63c88a301a204e40614ccd8e8e3332a01c10d06f150060f79028a1bb066486e481b8d96206c36453ff8f062daa9fec7350e554fee1698828a7f31f8c5b54ea58eb23a929f9c5790d914fbe4888908a7d70f641788430a423293445f8a4118ca290c4b08d55078e0c4c6b492c724c240e41d983b10a3205543c18e41057a070c9084c4b8daa312a9f0c10b01210d9e204831306cd4e9e2c285ed14554dce07e8090a61b071c5ac52e789722db296ac2a706054b46110826aa55b18342ef528388c23d0292ac22f0e5507260e4827aa47f1a0444381890bad48ae24992078fc63d02809c6d52025478e2498f40a36b2d641898b569cc70df4731518d8b0a462e97f886aa2a32e640f08b3c95ef2bdc59d511586fa0e2459d50df973e1e445cc50dd8192052a788c4610bee3c4286dc063003231aa85ec6d30de142ee8b88bf0a13b04142f0501584460dc27a7c1b702d6013c0974f4b956a36ac9414f3980c6006c00e8019146d3bde27784f10a421212767cd7d18193afe0cf8c9e9d4b013c1364e9985be26e274bc10f0bc126e603189b89d1745c44354e85a5aa2d324b7c3d712dd320618f8c80801308ec0044e738f024b42003c31f000d38ee39b8e3a8ffb1da480a47fb8f163a12336c7fb01361ff2334c66900e219b24b7c3df12dd320611d8c8091971b4c4654027805a009a018c02d006139be02092e695c70c7c5714e6d807e437a728c5fb1d2d391e1be8f4a9c8b0e347454e3f8146481a71dc59b231936de54f90da9ae71b549b94c75871242f254ac7b915292cde36d8c7496671fd491541cb814e072a597c04123692c9e21e923e91c70a5c4714b2385ae462a142c1cf05092c7e277854309e52c5e031801b003200744f94a3b80c6006c00c801d147503ee07d8b1380c6006400e801b15092c3e5a9822718312c2e06e80ca9543018c6db49b980362a8221fc5f90c7a38ea0e0cbdf232e2fba057c38b0bf236f46d040ad873e440204fc4092071023e31e8f84811b0e94880408b87ae019e1be8ece80c7018c599809f087e02b4057806716461d2441487cf27e62c2a031c1c11cde2cdc41c8063013e10fc05780ad011a022c0478897105626e484e8800960f06a47224b039e2a063a04fc08d0116023c04f8b2e95f749ac83e409f9cde2cdc04f8062956734347c24a6d866a0cf4499c31101b124c630a8dee916f041c1cb837490e70fe4698443f80ce2c8c3bf87b700c62cda054c5fd1075027e3c190ba80cb122430a85de80c710fc58981c1163e02a44398a591b2a018c8aa8b3280c721cc52c89c71162070458f809f087e2c4c31e886700ca018c45b8b0307324fac58b85850bd6169c066834907ea070458f83bb14da35aa45bcb0b015221cc6aa808d0116023c45b8b1708063dbc4318b070626478a45bc1c1163e273c58540ab98f2072a054c1c1163e027c21f8b130c7a21ac5858a591b2a02a47528b32815329644e388b106f62c2c0e08b1f015602a44988afb070645442f58e93019a29b4094409f813e10fc58981c1163e18f44358a5d13ce2964458893306f610fc58981c1163e18f49f086290c2a17a45878b171f0a19dc7bb88b694db03bc8cb4933811e023404591f7274e2cca439c43f16260704739409fa7de35cc599808f011a022c8fb843f1626070458f863d015602a41e6830d10e62964458894512a20cdc0668933013e161458b861502660e9c003493383822c7c05580a90bd217dc2f5812b02662c3c58b915101de0e9c75f836315f6083c593409f861a0f3419b80d3196e075489681c1163e18f40338b231566027c53685a508a21c1c3a78751161e2bec22e8453126535ce21f8b130382))) (q (q (ReplayFast.packedGroup 6 0x216c169809707e6549c1fc957100e201ccab59523029643740638d1f279d55c642d83f3090a121c01084e309c220ac44b8d312adf4bbc3645467a8ce2f52ab6ce9f17b155ae038807307e9556e26884490905549e4319526aa6f2ebc1eb8b66aa4f54dc894801b05b22a84a9386ff03a517662ec84aea253068c0cd9128aa4f217ca93552b85e62ebaa93d52b012e549c271801f2a6e3d4c439955b0c6d549ea9b8f53012e008c00f95270901559e8029567182555a680286f910da2e641e68b66aa57218ca9542818502074aab3cc210f023092ab0cbd916f22e9c5ed87d319a95436a888f652ac21bd464b89f5191232d452488872aba54342e18bd9166e2f5aaaecb4527c62ea2a95d5372a561bfcaae885f1ea55596443888529f61f64a7e552b804612141f9955f2a55540e95f9502aac741345d7556197aa2f94a86d50d0bde5442aaed55d2abf068c0cd8636aabb006c55082d903a5556eaaa85b8aa2f001c5d18b3d1732545c5ce5559aa9e555e0e38b99173612e45cf555582ce052aaa9c7490ea2071c5c98b9b172e3f4c5cf555196d22d845b28fd316d9553e0e38ba2aa9b30d45e58bed0be2301aaa5c1c71736115c5ce542d8136026400f885f045a074ca16828900de052c31b85490a963a22aa3cc132a8e3092aa4c30d1c19551e4548c20aa8b2da45b08b6b20062d72aa1c12f026205ac07655418db61c5aa9fcbdb0b0a2faaa9ecc27184a30845aa8b8b18361f446b8c6db1ae154eea118b48aa732f647df8bd6aa6f218ca9ac09901361072a6ed4dd038e54ce5c98585172154b6011847f289254b2a98c023003e18dc0a5807108fe54be27184d10bbd54b60e98073051154ae00f9526aa533efc60d54e7a9ce2f52a93c071029654961fc95239a6218daa90cedf140a5474a8fcf652a3154766068be518162f0ca8dc493166d546637a87fd16d607845a755178f0e3912a8acc2108ae306aa89cbb30d4a2daaa88cc1f08ae3062a87d50b110954367b288852a16325c372c6e5183d542e60687e3181554261818897105550562119414a9f353e46125507a57e54168028c17183a303c5f594f5240d540e60b8c1d0fc62222a80cbef0cee3022a7fd4fd097253a6a748be4a9fb300433b8be6a9f72fac33b8c04a9f32fbc6048fd318353cce60b8c1d29ea1f8c79954f7982e3efc60e54f5982e124c5e44f659eca303436d8c0aa9b7536c61154dda9ba53ce6128bef184221dc60454dd98525374a7988851b02326aa6dcc1f17ba536c60354f397b6308c602863d1b3153c65f68677180d53be36a8e44a9db3224524883b1ffa307aa75c4b9180153a633b8bfea9cf18f45ff54e58daa325aa71cc251cf23082a70cbff1806408460354df97ca2fac4548be8a9bb2f8c5e78beb17d2536e31e89baa9b32ddc5c38b8517063e1c5bf536996ca2dc45b78b6d16d62d7c5ae863d26d1535e1c594d5861631a2a69c72503a55336a668c26a9a331644358ba7299f18f45d654cba9962dbaa66cc2517723084609838b2041532e5ab8b6d16d62d9c6179020a993137ca63c52108fd4e96022804706f20fe404980950122397c3e78b13162e115c9d254c5853647b24dec9bd13e1530e0cc80c90221530642f8c21184a1f4c4319111174552fe099900100a152f60f08389049d52ee9f68cf910791f9610687e50e2d33162de85b5019a17a46628336859f20ac41282cf054e1d3418154b99d3a2f82968c1ed25a152de290857ca96352c46d054b5871652ce7718c5aa9630e2c77154af8e9a50aaa56c31b130152ae30493b2a95318248b180e90b72149c331801303ee0d3aa53cb7922c703a48b154a58e761caa862c38f218922ee23088baa9471e0c86854a18e72501295ccf070f024ae2a4fc019045e500aa4ec36f0e65526e1e68b1b2933259c1d95497879a3f62a4ac93d1eb1524e1118376a92316f408b85b4a91f040c1bb548d89560122a45c3d70865522674c872ea90f1ccc3f987f5003541b68368a42a90b12ac39947f78ff21fdc86d54838fe61fd486d42b1905a20941588302a9032434467547f8f8e20a2999d33314bd51f61ca8fa69f5b0bcc7d64a3f803a006400d8a3ea8f708bc55285e6a773131c9dc84caa8f301d423e85b4a8ef1cac11780faa8eb150c257547386063e3aa38c61b281a16e2a37c1f5069551b66ab8d68a8d707f498f87088d87014409781290d8618aa9c3c2ff10513aa62c28ea8a6f71fa49c352b1a6b24ac2215c5ef0b0a4dec74f44238be619dc31e842b10de108c9ba8a4b13ce109e2138d808847108c6c0442b8c7a19dc52c8a5d1b2a279c9ba8d8108561ab2a33c83d10763a7c75d85e90bf62f945ff8bc328ce2d2ca34c38f175d519e0278baf070a2e0475588b7020e06cc1118d371371519641e8e9f1d760e045f28bff220e2e02a31c821102e0ae29f7c3d7057a10c419a939b047a08649f781e68e23100c38888848d4b0f5c4be8a59268e10cc62c8da1053a45e40ad86a487ff0f5c4be8a59086636840d383fea8c310c46d58334a8bf1d6c30e839d10a551761ca931ea8b70aac144545991423eac9635457845e0dc2a2ac3b9076a0c6418d83d1079e31b2a29c1ef0e0d5146395908d0e5d513e5a28c8116c148461fd921085070a0c00d544d8db64d9aa25c09b20521ccc3958739095d5126116821f0ec9) (ReplayFast.packedGroup 6 0x20acaff95fc8843026c21055edaace21acaf68a5912f63b7c3788b9917022ebc607848b169557fe3998f64abfb559cafc95ed148620ec61686f11912296c43595fb981217cc5f755edaace57b2afccc11184e3614611550d90b65432afbcbd527ae3042afac9fd19123474524883b17ba3a745f6550d87f234c422891290a4e0fccaad95710c02121c27186392a1a57dc3aa875b0e8657d2afbc5df0c7257cc1fc95f72ace21ac52c8edf29be221c44286770f9e154c00e8195112a1b3ca7d8c0311522ffaafbc3f90e7e1d6479180230aa600740cf83f92a2257bc1fc841926620dec41e8a431aaa21bc4428f810f0e542aa86d1290a4e121caad84510c720b8416e87332a1a1d543ad95f5abea304c6108c2516aa39cc5dc55f5aace0fe4af7cf652bdd54368948527090e138caad85df08a218e4a8695f397be2fbc61395f18b0a17bc6cc550da2520b84aad82dd0e663d94228863907f25434ab395ef90d6296476f86f12a1d5436894852705c2556c16e873305a60b6424384e30bbe1144ab883f90eb220aca8886392a1a225c0ea865300ea0ae46ee8a591dbe365441e95b1110a0e3ca8587fd169d57b66ce8d5510d62292894c85f225157ae995834cab0330446139581183144a6431912893e728b422b89f2a7df19d49f755e98c32554aa4bcba1183e309c611949716dd579e0e395e5973a3ff45cf55e388ae2e6c18683cd097e2c6aad9d53f0b0a56caa91cc211716306c7a88b549a7b34f4a918b609a7b3db45718b9d2a662dcc5cd8b3d1a7a2e7aa91cb6d16b22d5c5b58b5f1672548c5b4549b861a526aaf0d0412b99549e5ee8c1f2a4e309a706d5112082290c5248961140e22149fc8f6d2bbe3834a8a55df97364d8459e55dd8bde28f2aedc7ff16255766a928bbb0bea2f3aae8c7350e721cecae98637026a5754ae495d12b8e575e2fa85ef17755756ae495d1110a20ec5218961234a55245ce87d3173d574e28e844b08fd57465d08c1f18462dbc18687832935573e86e8636ab9b2e845718b6e81c3038c07083f1057201d2ae5d525174d57265d18ae316e1571e5c98ae316c156ce3c18be8aa4f2f2c6038c191afa308a894c87322514da68268ba6a25356cc20e809b1ea6549c16982d905ba106489486ff0c6e216c9b4847508fa024c064814306ea01d415c839707e157165ce8783173d570e5d48ba51762400c5da55b381323d4caaf5369883244a437f952707f2107404d82e105ba3d4c31b81352aaa56cc01080c906ea4da4ad087332b86489c66095531096211c29086c6ab870dec1cb95c1aa2220f45218d9512c22214ad893f92b7e29fc5628b050d4a2e8aadfc30d07820eca9b4c37b0dfe179c2f084d1109611fc258956b0e6a1cec1a6910726d2071c5c88ba3171a2e845cb83d7087d56ce20e809b1ea618dcaaa82dd05c21bfc228809325de052c224846f08e605a4399834d2b7656cc3a495530afa4c3aad9c41d01360fe4a8895c10e9a56cc8238ba318422f7c5f78c1b16e20c34adf55c1912a15f43669564ab67555420e82d905c2106437383f910061d3402895b30bd256f2adfc6db287956f6095836b026556ee20c95b9820e179aadbc60d2b6b553cada8ae317222e745c78b9b173e35f45cb55b596da2da45ae8b6516d635f45af55b39076411c5218a491b2a368c7088a0711fa22149fc94352b621a94671cce314fd56c65d98457176150d60209435166e2b92894c863225156be44b882b0eb956b67a9844b012944a642d9128ab5745445ac55a99dbe2814378951cab4f1884ace55a5973a2e4c5cb8877173d5676ace8636a7f34fe45b4522b9822307c6138bcb17da30643c3922aab4718dcaaa861b25915686268959aab3f0e74428559daaaa16e29e7cbb30fc62ec2894d129083a21cc9e755938e7e567a894c09922514f3e9e7809b012e0b8416e8f530c6e564cace559fab361ccaacecf530c6e55542dc862109c61d7439984490c1212baacdc449095d56665248a5b10764b1c5db5597838e2e745cc8ba317422cf45ac878729dd564e9e780972aaa16e416982e10136186cac9559598421f8c60d5593ab1a20ac4228896a99b532c7b68c3d2b225334802949aab232e745cc8ba120422e7aac7c3a10691563627085210af5562e1f882b8a79f218c9e753898e8a4e22ac4c0190049561e2fb8be2987b30f45c4837d176d30f66178c3caa4b3a7c2fd8bbca79f4f3ca92957f83361072a92c3f32a4955560639554aa470c4c2c28d3ca9b730a45ee8c2717da1614a6d53cfa79e55fca915583a9e653ec25c94fcaa471064aad82dd05c21ccc42d957107e60fe4a9184e30eb634c4ac148a5982630844528c24ab0b401443655838c6e177cac186c70d92211c97780c906e9560e44c94f31b5a555aa91c09707e60fe4a91557fa79e0b7417082d3012e026cab883f30eaa20ac56d8891108e18dc20c8375020e1a529e7d55b05ba0b843999571279e1d74271957eab0312e4611557f85ba0b84399885b07f234c444a85df0d8e55929e7d55b05ba0b84399809707f24f3cabd557d97be3aec604557b88a2216c1f995750eb2548e56d9522aaf32f7c74f8beeaaef2f1c2fd8bd8aaeb5444823883d148636746d188852a16547cab9cba316e22ee455a8b5495b7120c243802115b555c62708521090d4f3e20c82dd05c2)) (q (ReplayFast.packedGroup 6 0x11c2a98147003130b622896392c3a3b2c27184e50e7e1d647b2963722ea545caff94c30c7230b430054c3a766114424283f32c5655ac31b837b29860d2406d92ef02613b2eb0e963908a2492424084832a9a01c403985210a4e55ac31b81351d961d04b1b883b148629246ce8d5512c2281ca8e959718124be45f755979eca1bc481796290ffa21a47d28b9c9d97492431b954d08a2565c3b18ecb0b620d340ea8201039a007c0a580992b2658ec7914ecbab2e56742dc80971d9654241a38f2303aa58ee80e963f174253945cc561d85b258ecb0e80710a3a149cb1ec63721ba3cd2b1dd63905b258ec271873f1eca5444a8b95ff2c7a507c3005643a21e2e8ab1ed3b32c7959063f18f0aaa232e845db83fd2a2158fe5ce83fd176558f6228848507e601c431b90dd06f20dcc102837b2c56304c60d8c2718421f8ca5d563b85b24924240876300e201cc29085270c6e43741bc8723045e5422b1cd52f2492120424180710a4e18dc86e86090bc158de5d08b8908125442b1ac1e116e158ce32b8600ac6319343004c2d8b6630b28bacba3184e2d545c58bb9070e0fec8ba4c2d9eca58a452c8edf1b2a58c46088c2d107558c63fe86f5183e075497a883cac5f547c3c38c891492296c41e8b1b174145865cc8c11175e2d9cadf9161107558ae614962d2c5630445ea8be529ce57c2b16cc1f1f022f6421f8c02ac571e1c3fe959999122924acc883b174158a6ad7886f1e563e0216cc86305b1589eb1387d90fa63052b13cc170fc63072b0cd1d12c32178ab12c7490eaa12024ddcbdd183e2f2c6118bed184e17b44dd562397661e0c5da55f5abea588c5ea8bdb11522f62b11d5f529be57dcaf88c1f1152308aafccc11183e1b54afc56218de232246ce8a5b144e202c6128f2b1839587e5c0838116cd58763a687590901586e5f4867718055386a708a430cee3674a6f56198d1e436a8a0d14117c9585660a8b4f29aa2e12b09c4570f1a1fa46db5611983e2f2c60c8c2317da309c77e8ee92005579e0cf90daab772e143c18b86a1a31e0c3e890d085b3217c16c55b7abe2571a7a2c5af1e89552e38c8b92aa8b2e847788b6ea2530e1c63442d9a25218b416c55158ca601d2a86cbdf0b0a2fba984c6850843582c33842d9aa1a1bfc894863907f2114416c844908de11d442d954b08421cdc3a895152b6e5724b0693092b8e17b45c78ae316b94c26ae38e9d136e22c465a8a592a8a4c24af18b9c937716144dd55b7ab6e177aa8ac63907f210641cc8f8d06960efc8cd80cd288b51144379514a88b296445894dd0b561614442944517d15376b088bd88843216c37f85270c720fe42289619084256eca88961329ba5854984cef116da3bf45b544218c72114439d93d70bce067caf3930908422a8439955e788a218e49eb83f9220e579a9ebd5cd29ba571c5718b5f27ae2d72b0cc6392c1619c420c83f91f1a441cb0c8bdf179a2fbc9eb8c26ac33377452c88b11b2a58645ee8bed179617b474e5619907655dca9288850fa62f6aaa5c2d92252216ca86847508de1bfc29384510e9a1cd43a4954b0831585e30785deaa970fe4aa586392c2e441c1fc95112c265374b0a960310dd53765c88b8f29ba17b45c9561787f2441ca888397068e584c6ee961597be2f345f793d78bda4f5ab09ca591b2a20ecabb95252c23115c5eb554b8ce2552cb05c1732c150b66a86912905b2584cb084fab8ea21cdc0e38b9d17462e5c5cd8b9f171e3eac77e56118c9a16bc23d83f92c22585421084b10bbe5592210c099084158567a19564ac23106439d864d07f25844af35613a2520b64a86874d0e6a106432683f92a96584632b941ea92f307c6138c071796306461194971f573eac7c35545aa8a2db2b07cc21179a2fbc60d900318490b66a8686ff2252149c35a8f45244e134427087390ea61d2c42d82d8ab17071ca6ecb912a66366216cc4190a4e53740b9867100ea22543678195083a0b7416c82d305720fc406d81d3012553762ef852707f21144a6e86532b1601d2b06cb9115c62d7aac5c8950d9e065420e960505b20b4cac554dd8ce25374b05c175069934a66948e9cac132d4c6118b6f29462edab02c3970695543642f950c946728cc4f88a372c0a0092b03c19f0336032c048560595d64edab01c3cd078e2d6a8bacba31716306c613917516a956be5cc8d69175d567e2ef84e30a4e121c2d785deaa1b44a431691292a1a195c2d7864d0c720fe422895af2b3e1d543ad87432b7a1064b00c8991b59567ead7959f2252149c966950d0b5e195c326863908a212040119601083a106444c809910a21ffc1b4839d0e661d82b00c7570e7a0a641fc841d0832067c66095bd838e2e745cc8ba30f0e57baad7d50d2b5e1394894959f0b6656f2affcae71d2156f620e819f032a29d2ad7d1290a4e4b34a8685af0bbe195c326959f286616ccad7958d01321072ad7d54d07f2107420c8897013256bc3ae87670ffe089c39955af9e4620ac15682af06020d34748c1c7173a2e645d18ba12b561e1c748559fa252149c966950d0cb216bc32b85b30c9a026c04b82e105ba0b4cac695ff08da1cccad78419036e56f43b088992b3d56f63ab80512b7957fe894950d0c9a026cac68527259a16bc2ef86570c72114424095ff0eaa1d0c1fc9564abff0b4c16e82e1112e) (q (ReplayFast.packedGroup 6 0x31c27184d10e8e11dc2dc95a50bbe3324348868f2cbe0314635821d01ce01d40f5827d03a55696ab295a52cd30ff48125651970212e45c350259762530c5dc901b89722ed2063ca3308a21d740638673203617a481294cb87363e9a812d4e3204a594441d501b8ce6538c3ae956729965534ad2904d20363a867d3947d2c063a845db54cb8ce659548129653276630f4a655651948659444435655820e3cd2063c48100e211443ae92491466096c31b90dd018e16c409a82632996533461e901d2b21098eab5834904c60d32063c6370b7256742f080c70132025cad080910ffe08843994a3389061d1c271848500e2556c1f98451146658b6a759670a9ef161491d4a33946653ae3399417a57e53da97acbff29d63012519c5df0c6e5594a7994db2b4a4374204840d07fa3cd453d8b0115822dec5bc941716fd18be61494db2bfa20ec5218d9d114a1bc4a73420385160b64101876709c21344271875f08a218bcb1892c914661ccc97a910f0ce65954a70c379022a0dc2519c75f0ece1144b3886730d121a1caed822f2ca918be31782030ece1344271875f2cde54bc2f186910d1e19cc31690db0b72597c6e290268c5f1d9c101847709c2138c3af862f2c624b2407580e300ea28cc39192f5221e1a1c3ff82db012607c40e952f58a963d4a519c4e109a2138cb3686312ce118be101876709c618bc31693b28c5f080c3b384d109c61d7c228952f276618e42d994330c5e57e451987cf0e462b0c55f837b29c2220a561c1f103a60aac1a64a33abf21ccc5198ac301960dec1b6962c946757e451995f503e24bd4b16d65329c320f4a7094faabeb3a245424203890a01cc300962d0f9e57d410196692cde356cb3956698ebe1d9c26884e32a5e178c348868f2bb640a4b33c101008957d6b1687cf0c021d9cafa8d5b2ce157d63af962d0e461f3c24286011ab601c41f987670c6e43741bc95f5003e031cb34562d8c021d9c268875f08a21cccb1696672ce619cc3448687162608bcae6903f2ca559ce3b39671912a5872b33c48500e61d7c3b384d10e664f9403884e308a2599c00f966f2a5e178c339810d2b9a594cb2f92f4acdf071cad25667950a03b411695cd038e4bd4ac8562d890a01cc3af876709a21ccc9f283f30c021384271962d2cce036cb36ca85204e55bc3448687003558b63b3875f2cda036c2688733090a01c41f9860109ca138c2288a85045a409cb3795f50ce606840cb86910262536c1bd9652abeb0fcc27284e308a218dc977952f21ba04c461494db29e60decafa96532c5a539c81094faacdf555400d86370d1e19cc80d95a4acdb1d7c3b384d10e661214b3481cd2ccd59ae348952eacd301cc1009667aad60d32145c85f051559965c6840316e5598e344961cacc30f341db565f8bc603145444c69881231a2b2eccd52415596e1bc965781fe0112b27cba90e322eb28dad55506993db67b691b4ac8f2e6ca7e963ba09a2ec29f3cbe9180658fc6c0428b90b60a2a410c40916f10a2e16c828b0ce62084b1d84e30e7e1d649f3901095a732d46328ad30e354f9e33996472c6219cc9f384512c9e4ecc82353e788a219cc24280732ad6593c1bd93e7208d593e443883d2c7e530c5218d9d0ffa54a2b1dc28b10421a14b18867305b21144241964f2cae1d04b1d5659a93e2222b1dd6372c76594c41d85e918664ecc61756578ce65956812861b2ca64ecc81f5653910e20f4a4f8a432ca33674765564f8d0a1a1c34494870ec63cd486d964d84460e6c1b8564b845e0de2a43d4872c93006463589b906f1521e3fa822f2b252086145867305b2521c27184d10e7e1d644109010aa732e0463fd50b18b920867b2862d0ce6114463f882127660e5c614837306e203fc023953919720334b1c9647983e3efc60c5639907638bc52185851b3a2f945f787fd17d1521e316867308a212042418505290e1d04b1c96372c7620ec41e85e9276659166178c3d16ad58ee5218d9d2bfe3b2c44356398ce650bcb17d54d24563d9441d8a43149236546ce8e1111fa221c441950b192e1bc401682a12b2a1ff45748b9d17d2305460191b71f2e41f2a43c451090618b43398763290e58bc9d985e9110e527c7658c89149220ec5d08409171158be74881c7174258ae5c785fd172d545e765949f974610245c54ecb985a102476554878906521c2f485b11d220e5cb028371039a2afaa43c62d2a2e1a3c348949f151208b47cf85dd290d4e660998ac3273204bab0ec4e309c21b1aaffcba3183630845c595758fc63172765cecb173130b66168b80aa2f55349d98e909d97404c5ce4c2d970a40bc8074821abfe071ca8b8ba085170b64616963108a23b2cb0e84e309a2138439f87590d921b1c8ba9511102a208411a93b32aea411c80e963f298658bc5ac4235890a0fcc039863725de154c0c8801f003208d414582e2ac3b58c492484810906148430d910eaaf7307c5a98c27176e2dbc36a87871985443e31b86c903225672765c45104b6138c270873f0eb21b247b295111d964eccaba90472c7e20f45218d9d29861bd43fe910f2b55530e5cc83fd175d3b2e12d87590e7e12141f980710c6e43740c8837906e608141bd8397107a55ec524963f140e392c5a68b9b19022da212dd249090218dc038852121ba0de41b9825b0ec63e7c3928723045e) (ReplayFast.packedGroup 6 0x48423e81272cd518ce5d08c1f18463fb45db41278bb6049a2a0c5e92765049e093857d0a82568a093c8950c361b1a090c47f0a42049c090966a824f2e8460f8c23203a3ff2090c8950bb61b1c09085e92bc2572407f858314865a543c18d55171a31645ac41218d8e1b34090812706950b3e31982ce8bb719cc80840c981da217c06382d9019218cc2ed96550ec9176e37f82d90c6a0434022942d1ea6576c81490270bba176cace95308c6b592c54e83788c671ce4a75952e819303b442f80c705b22004064873b0c6a18ca391cb9d1c962e6a31ad627112a080cb4986872b461504a244633aba611fc0389627110619ccb1e4583973e2b8c5b645538f063f6477e87d3101620240b08511298903fe5ce8ae316d5038633986368193031c16c86ff10be03b44008b0b08fa1d94afa858301c203fc7a986952bb618dc117944b01920112070cf9f2c960c1caed828d012a0de407087250e46032c31a86330aa557d606382d90dfe217c0768801161611f43b295f52cb603fea1680ff01295a56823960315c63fd49ffd3ff16d9596e44a8b0b0afa512630d9448abeb031c16c86ff10be03b44008b0b08fa1d947cf964b060e576c146809501c2568630d85b8aadf334c5174e0d845e0872585c451112a2c2caa694db1076290cad28d0d184a2fac5ed93a918092c2e23f852100e2574c3b28b0b21ba18dc34395a12bb608bc39982db03a6596a585d64b2bb61a1c36386cd024e0dca400c85f018e0b3e22884e309c211ec39c8753059d1cc60e38b96859f2254b4a94eb0d8d0a26b0695cd1d3e571a11bd4fd29d903b604b80c70e621d3439a885f01323d4ca69874b096234cc37f80ed051208dc4008e0d0c6e1a24ac68897059e074c58580909c1b025c11b8135028e02440e9945b28863834b1b901d286b411c41e8cf92bbd207e0e386c3973a2e5c5cd8f3f17250a2604b87350e9a02647a994d305b20de4119801f06e60dec0e8820510021d2c40181790dce1144144958d2a1255341479511108629246ca8e11140e23f4a1a93e72d26392c9bd8a9f18362f1460094fd24c50a2634492ef0512207c30d86ca85131a2430d956e81db02647a994d3096234cc04b847f00e6148414480ed046e074c04881470c6e19cc344954d2c6e20ec5248a072bbe403444194ed0fc62e122aecba3172e18f45c840ed812e01cc144807101322004a69956b2a121a24a9e8637026a051c0c880911f1a1b240e980ed0bd20814361837b2b8258fc96e8e4b140e292441d855d17414b765cd83fd17611cc642f80991ea6534c06382d925ba11f423d857d0e621cec2588d332be95a0eb139673107629245038c5d2cff2e745c78b9b2cfe2e7aafac8952a7a5756b139692a9a70684a69552d96fe299e33b8b7a8e63031c16c885f25ba11ec3b280991ea611f42be80970ffe1bfc44a83072a7a299cb3586910c6e1cc409a8147033201d404885e70bc21c942f485b11586071cb3295d49d13100c5c64a6781323a24257872514cd3a2604b8e892bea0a340a3810901c2032a96ec0991ea654b496e873b0ea612c423f85212d055a3eb1394db2aca59cc204954aad072254a9e966b0d22179ca69c1990c6d4b76a9680991ea61bfc96e876508fe148404b807305122254a9e966b0d2218dc0a381990122534c2f3566ba022598ea7d95a5a7ce1f4cb49553d8d125a3c31b52ddaa5a1ce4a9e8451112a4b74b31966b2d0554b604b86ff2b4a1d4ca96809102123cd2ad2c0991ea6025c37f84512d2e54b40488147021218dc1b986730d121a441bd8c2929b6210c5218d0d2d024f9c82695a4ad2f225422884e309a21ce4b3196950d22177ab4ad68329b55a4eb278f0b2a97552c5cb5691a08e071c5cb8b5916e62e3480883d708061a8ab47c1910d995a361e68c5d16ad5a2e073947098d30c4c1c38c68ad0730a4b415689972e19dc5c95149a2922ed2b43ca3b209a501aa24c5b90da2047c06e811306ee51240235685872a0d1a837c2f320dd5a0e41d8a431a1a5a04b419565071e0ff459e56839086290c68695652d020ff45d18b971722108c5c95681974e2ee45d693a9175159fe8018b92acfb0ec40c2813aacf7203c14e88089ec72ec47b18b4cacf30edc1d982c504f559de249871caceb0f5c5c6567396ee2e1c5c18b8514f22deab38cce114ed59b627184e10d91597e8348b1ca5bb2e845a98c1918462edc96e8b88ac9b2f8c31e8bce818f216c0635649a90207926ccce2f02be36629b2d365107554aea958b4aac5b0c4c5c450279626409c54240c5818a0112afec887203210245ce95a59cf22e7a063c85f018d564631e8c00aad353b43ec8b87201a2e7aa76cb9b201a2e0a8b0d645107926f600c8f39162e006c4de4c6b83d6074a519cfa3174518bea6191608517051c048425baace18ba101d64d2c91031e14582d908a2080c06386390a4e3d14b1892cd09021d1c7b296272bfa3ef444140c79466031c12d87472c59098e34285de84b71a642c8956708a212042908c6b0bd216c412d82631d432e846088c1f18462e24807840929d9098e28295671076290c5248d9d1aaa384447e954704c621ac436956902c200b414f91ec84b71d74ab384511f4e096c1bd86732b22538c8268ea098d71d74924910f0ce61a2434386852bb6568413ec225043b371439940c79466))))) (q (q (q (ReplayFast.packedGroup 6 0x8d2452c85f282d08d644c8dad10be3d94aff95612bda22942ae4127818e0c1c24187430eb61d54271955b2ae20b642428f4500e60c2442f866d024e180411a86c89e8b01cc1cc91f127ca55ac1a3430790b60c1a789c8b10b510c1e06387370e923c4c1838f452caa3eaab35c7d90e39596e3ec8cd49f5719343a486390e9e217c7d556558c9a22646d6963d90be57d6b1395912bd32e3466a8b72ab23589c7d152278d0a443a183d2271e26031c3a887370e92217cac883072bc357fc84c8ae32c062db4ae7cb6916722d6c52b8b56ab231cdc30395e8860f031c3a487511e26489c37f847d07e20b6418385b8a1332cf45cd8b9f16b22e348688b9c860f039c06e839f29c201d4023909903a20c1a2a2c57d01321514ace558797662e1460a8a57169d489e06386ff1e264ecc2d8884b06953c4e063874f0dfe0b6491386b52ba601c442f8f130e9e1d4439b87492b0e34f4ada860d0d0a4282ac3c7490e6e1d441cf941f86e6437431b8673110e03fc7df92dc9e271bfc78950a1ab9e1782789d56b0191326e6058b4d17622ad45b44307860e0ae2452cf652ace042c1558c9b0c7a2d545dc8c21114a0bcc3e88d9d144e202a64dcc0917fe2d245d68c9b078e2b0e1798ed4950b42845de9587179d1c860858bd68c6759345f742ab984a18f4602410bab22306a064c3a5068d031e42d80c71e261cd4064885f0c6503260638f1301921ce435a85b31e8a1bfc16c87350e7618e4afa864d28661ce439a8639283e0d3415782ab0c5a17842ef87250e4212b41718ac3150a042c589541faa9a4ed441d8a431aaa217c81f4f1381923d1431c80c70dfe3c4c3a5874d0d6a16cc326941f174230646038b53184e2edc6b4904d14b225447be8c82a83f18e432695e10cb218e4a0f81c72c7a2e8c5218d552a11507e31c834d06960efc1bd883d14863554437941f22e95786aa6883b14863554af093b597462fbc5dc909318113c4e7898c1918461f64984cba11e162eda789c0c91e8a18e406386ff08a24c2435a87650cb216cc3268f13276a58f45218d552a12444e8898ba2ac971f64785563d907a0decb2281071e864bec0964f13aa9a20ec5218a491aaa384478995e19bba0d34a8453099e8a149c31c86ff08a2134423d87532bc24c242ef86730d0a071c5cd96379bce2e7aafad047107a290c6aa95092b914c26984952eabc348cca36d5b72a7651b4ad155b7972257c45c955a3907a0e3c533553b974e57c45d45531ab6e58327bec20f1ef95426437960316b236845c64f1398362fbc6128c091e262f32a62d6032cea2d62a1ac10321b548ce5ef95f117dd40fe437886b1f021e0c5cf8d691769299e5a28e9f1685032642d80c88c6b589cb398fa31d122212167d04d2292220a114cae301db3c2c5ad40c9818e217c07680c90e961cd43a68229059e58dc533863529563dfe0e3943494cf3dfcaa69637046f20ec5248a072bbe08dc63487e31c9631744418a672a753dfeb1b944b2082290c5248d951aaa281caef95231efe30545c18b690812578a7bfcc6908ae3dfc2048c329eff20ec5248a07166e115c3f1840911062ddc3399232859f08a406380c90e9a1cd43a5885f059e58dcae9847f00e23dfc2908073207e19cc31b90dd0bce12c42a7809b2a1140fea768fbf18d32e745a78c6917093dfe342863721ba3dfa167c85f018e032439a874d04521d2cae982cf153a41045248a072bbe40fc2ed901d0c6e04d4ae04a9d9742307c5a98c1917ba2e245f683131ea21b6c2c291be859f031c064874b045203b423f95d30dfe55ac54e4229818e032439a874d0e9603b442f82d904520b3c31a94c5038e2e745cd94d98fc6220c3398fd6a98b217c06380c90e961cd43a6822905b203b4a5582cf859e19cc34293a5038e2e747df8b9aa74b0e5c86042cf88fe01c4ae995310c6e43742f383790962026c1194229818e032439a80ed10be0b64167822927ce5a4c3f196468453512c11449738fc61b6c59b8e4b11060104164853b031a23444ed89730d06104c70b8b4119022d72114c3f10dfe186c2dc80e701ba2a649d294e1045207444dc94630ae21a1c3634cf98fc633e470b5497971e0ff45d2544b8c364eca9d4c15b0871154e6108be918064ea45ec42cf818e03243a5847f0e6a1d3442f86ff05b20b3c23f80712ba65444823883d1492281c2a98a918ce62006441888702430484b1f45538c6e04d486e95c12c7e4b743f186db15210b3eab58f8c82431f8c96e40c981da217c06380c9059e04842a98800a2c3153425846358d0a180cace8f530a92177a2a9c47d112a154c39d94ab0c6a49fc8b094968c6b1a143018634a4ff589c93f51c981d247222a9c5910c6652acae485530d325a42400c121059e200423f544997362c6c5b44b03abc257240e380ff0b0629245c78b970f062c0aa16cfd9170d2c2e3c1880a90031484ae986ff2ad62004585873b2c4e549c54e9645107a49fe5248f152bfe3e8c4428e8929b12c2eae98633153a5a44ae44a9da02219cc8da863690032254342860f0d8d154e7b695e12b9240fc07f8583148629243e98d551b463c54b3892370aa5049e33995fc82430b3c37f81210e7658dc093847d2d065534b1b9627112a5a0c2f48d5b0c6b1b1c93f959c824f58dcb13889508a211fcb4796830a4217a46ad86c68243) (ReplayFast.packedGroup 6 0x11449eb82892b8e5744b0695cd1486292452085850c8a17bc6868d551e2a38446a692a11ada5afc2c180ff11fa22043c18fd910162024938829b015509f642d92ef2c2e1d94b1388952a221b2c31a85e9107622141cd8a492c7e4b741b88a07227d08deb2a820310b6217c43182d908a209f411b874b08da54bc6148814846f112c42d802310be218c31b80210892114411b828d0e821db4a698d331523553440ac815174253c4acc481590764ed45218d9d27ce3834443901329d11db6aaa814b15b616e403785e9040218bc748428d88a2216c31b81350eda534c699954d05191db6228955515b616e430485e9245633e441d8a4314923674503951d0ffa4f9a11bc44b10b6008c42f88630c6e112401086ff08ea1cd43a684e30c5e025ca6982331a660de4aa68237153918be50b91b489c7112422881c717421574b158f7f2b72562a13ed6550042112c10192ef1046138c10196550042112c97788230bd2216c13e8637026a008c42f886308920b64228876d0132025ca698d3315221d0480c9571090e1b34039956b102a0804ac99631046218bc1b9837b215655ec5d050ab9076290c5248d951b3a3844b4e88fd15d22a8cb1f95131841406630d88229c1b530c80996429523534c41185e90c6e04d442d84510519208ea2386c88edb18dc431955502962b6c0379470851b1d8ca888cf91e6a20ec5218a491b3a35544b08a072b2e547213ed65504061124b0b82d92caa0084011844b0406217c43186ff08de11d423987350e9a216c31b813525de208c04b814129a60a34119807506f257fc54e827d077e1db4452d5a32b9620ea3b6ca43149235544b08a0710da577c80e83b51f463e943b68b8484fb0ae4a31827c904704d450b9555069a544485b90471492570450394972c7e048496e8e19289e2e4a13ec8230d99080e42d88632caa0b64228885f15222294101827d08da19cc86c90aa84fb114433984490eba1d9c533868f0d2209f400e4a67a9c6559cb614203914a217c33984510d0e1a14344801d1c1a11b410187472d7e5634b5990192ca6545c1c38a668407217c3af82032bf938363448687003a229433984490eba09f43b348a590be19cc224845108ea2294a0b94db0d1e1a44706801cab3341345db4e0d9c1a5ac2a6dd4db2b4a5aba452c85f0ce61a1c344801d114a1cecb5f85db2b1b08bca43c39706e134c65ee858517d92a4642f88630ce65b14a43965510c6217cb608897152234c4224868f0d225634b5c801c9a631144aa68d312986590cb1f86d50f0e5664378551794863674a8b8886ad932eec2fe8bd2ad8f146443656c58e7e2002a43c6850d121a1c431885f0ce60b6440094870bb55b06339873510014366a7195672d665b042fc90d9172d5b0eaa696c1ad6620ec5218d9d1aaa21b44438f81201e530ab5fc5831cf203fab5ec7812d771b543e98cdcad731fd441582d10e655ade44188870fc65a42b5ac2d105715ace60f8e7918455ac644396a51cf25a52b57cbdb2d1e57c45f556ad9712100c5db56ab8fde28749315525aa4a20eab54c5fb17815a9e2c28dfe987730ec1c28387167d5a965d98e2717095a8e5f28c0f1fa62ffab1acc152c6a2fa2546ca8915195a866a6871b1062502ab4fcb8508062ecab4ed4e5201e1e1caed569b871a5a6653586f4ac6b30747e98c02abb758d45aa425b84b6576ab4bc7d3184936ce6d98a8aad2b50945c356919762100c5c1568f85562f6ab41c8d90ee959ce1eb8fd8acab218c08f550f97022ebc201950eac732ebc3c38bb2ac630d34092834699f3309c60d8bef18422f3441d86db19f157b631e8bd884b730a4a6d825b10761b545218d0d0aa557860ea86f89cff39fc3fe55db9852304c5f294e72bed558660f8bb327c62d3aaadcec518f505260a486890c6d3d166088bd517ca17bcb1c43f38fa23eb2140c2810035047e42d811e824f530ca87411f860e031c093811f07e61cf43a28f452a0f217c850c1c701fe160c5cc8b3d16b22e343e992b89e8b1d0c24085270e7a4ecc4258f44903f063c60644858fa62e721f9c11f018e049c18383f30eaa1d5cb12924900e2149c2428621103e428434786730962178c0839010a9ff071ca0fcb97171a2dcc4e78b92903f217c40f500b8136402a242d6252ad64bca1f9c11f018e049c1838451090a0fca7d5d4f92a0a53fca8343f39132507c30383f329f253f4a7d8fab09722f92a0fd31b0ec1489e31093b29f5753f433b84b917fd3d16ab58899069216c44284485818e1d6c08f83072ab2047c44c80c70eb6138c18384511b5a121431c863110be3d94af64631983630945dc965b1715180625c8b98890b138c9d98126823f031c093830705b258c430c811f0e861cf492484810a42217c88786730d0e1a24aed8235846a4042241cae316cd08d61cf9456823f031c093861925920c1cb1882352c4a224429086d1023e214211ac0c7024e1864183963108a208d492484810a42443c913867307e7217c44394c32c864b7425c9504846b031c09386192592039c18380c70eb60fcc27081270c324b24b1882d910be08d4318961d0d92211c08983732bc10fce06381270c320c1cb1893b2824f049c063830709061d0c3ad8755090a01c41f9860105b2217c11ad5e1073e217ca0f4127818e0c1c24187430eb61d54271812708a2)) (q (ReplayFast.packedGroup 6 0x35de82396b72d3e35da706c20f1ea20c2c6478e7a9aef58545b54d33a86616f2273c6cd09ce1b2a67cc01923c92c0e2c28f0295b7006c00e8019147e17d450f4a918c9e54524ddc64d0b6925ce46b893505f1208eb6485f92d511db682390b71b2a11c2338c97308ad16be4438d87110a115c3f68b2915d22a8c6108bc717d22d3cabb8dd109261a041c792b111ae39041ec8f4d1fe913866bf8db6823b0dc41bc811d0232208a238d5b1110a4fe41838457164a2b9454f86a518350c1e5948ae915461a9461042d998362d546138bb91716535c5b84203a54e584a08fc38729a901a603485270406031c08f87370e7a1d1427092cd0b5e195c32691d110c6217cb3788991c55047e42d80c7040601a4293863908a2217c431811f08920b64acf83070c9a11b4548430788a2121c39f87472ace57e4af98adb10d654c452c8edf1b2a403ca3342d98c72114439a87390e7611d416c8d3313750b6622485df0bd21cd423a873b0dfe149c31c82d92c16183c33842d9ab9a57242c18d7701fd031e42d80c682e72f5caf88be6818f031c034852702e60b64238845110c6217c31c95671eca589c442964329864094b1f9621084a39fa16cc0c702e601a42938487040618e4228885f10c654bc16c95812ace48ccadb96692bdd0b662288173018e01a431c85270406121ca97875910c6217c67c428d976e0f5c5b7417390b605ca11ac677179d05ce146875100d2149c063847110c60c1c237844900461bfc10182d908a205cc42f82350ca6582c70642358c722c0c03a823501920efc8f88399040a0d2c06694452c4e590c96e963f207e3ba4aa0423587e234f43b6823504652c0eaff903f2c4e29645028b031e16577a0b9d2ad0bbe19c4425817302ea0d3c42f8e0c851b216c14644e3973a2e6c5c684219c9e2dca146c863060e11bc22480c7040601a431c845110be108414696112c4e56dc785953a851b179c2ef85e90c1e549c083828c8843217c0638863060e11bc37f820300d21d34228863919f211242ef860f0a4e10842714e91968a2f9c5f48b7b041e5502699d46d2be533e6af9946d2a212b6e3168be8903f2d0c1078b788cdb2dac6d08bb28c5b307caf88bd8818f031c034864d0cae080c29384510cda18b496691d110be218c08f846d1f5519b606380690c9a195c2d982030a4e18e422887490eae5894966802323a2217c431866d074a2afa336d69310022204ade40c780d216bc1018527018e18b496685de8c6b1e1c5d7462f809201142f240c780d2193432b863908a218b442f8863018e11b4aa6922b19f220ec5218a491aaa281c435951d0f361e1cb0d962e8c5b11d4b2a44e18e6e1d0c24344718e921d54243444b9786207c5ff425b9c32124c798423585ae5ad2101c62d00d30b64b2a80210046112c224820310be216c11a863710c6096c23884e10c5e2b6c3ad87432a5e19b4aac8ea100d2025c31a4adb95b6026404b94d30ffe34cc74887451eff505c750d58329d13a463b0966f1ad64e22317c4490896008437f846f0e6e1d44706866d0c5e025ca698d331ad653e431a959129f653f45ce8b8f142f2e5c6be8b9089c3218c31b92ef261e4ab427085210afa55c404c809b0dfe1cdc3a8862f046634f43b6c39f06e111c612d844b0046218c01092ef0892114423a846d23a211c4750876d1d2101a60a59555142e01bc0344e918ec23a4404c809729a61ffc9c48d6b2a0d3a4631b9555142e56744258e909d4318642a286c884b7112c01188630c6e11243a487550eae1cf412d8adb090e55c404b94d300e608cc699820106f23a84ab580c929fd3a86448953c84b71cf43ab844b0046218c01092ef0892474412d95a7012e534c1198379244e53fa12dc619104508d6431825b2caa217c10182d90469299eab38a671849383639b87512b6908d670686731d4208d43a194ea846b3dfc11a4f5f9eca56a211ac2350ec13a863398737282d38363398e0d1d423d7c80986351eff1d14a0b46359efe53cc01186351f1a1d0c11991f12aad3e3622894f32ace121c542966f00e608047c683bf10da296476f88b10aa639e48078c0ea0271a3c348801c9eff008c3a88737046618d48f895529ebf3834224802308a211d42368f5f0eda3d7c7508761271241d442293b32cdd3d7e34886072c313a862a887fe9d230d248504e0d8d0e1a2400e4b03ab862eca54ecb7f0c7a2de2533cc21179a2f7c60996bb18112056af68c028edb1d147d546358892008c9c4941684fb09f48078b6a84fb403c88b8b4e84b7217c10188630ce61cf4400423791061f8cb524203acaa0b64228820310be216c11b827d0c6a11bc236952f04b518d6225885b04fa18dc42f88630892114431a876d0bce177ca69860915b51db6b318a668c6b09f4225885b10be218c31b80210892114437f847529b6179c2ef810729a617a43178b030e76549c146d27f107509f6010844b25de59b42258637026a216c42f886300424bbc224845104fa1d9c31a8099012e534c3ff8f35051a17a4a5b86c8851b1d9c3ae873304ae3d7cab38ea110760a345219517110236746aa954710da0efc1a394cc8c6b5554ad08ada851b20ec5218d9d2a8e3b2c442427d8896216c42f88630c6e0084977844908ea11cc13e828d013215f444a86cc851b1bfc0a5862f029e585c42d873b2b92) (q (ReplayFast.packedGroup 6 0x2ca45748aa3181a30545d98b6b169e19b4a8c8ec5080e3d5c9c083d703c218e4228833d019a057c2db8c790c0a31448db8be8823b16bc07084bd216e29245038a431aaa1db41fc8763097e1f8c7258b371106081424486730f5e218cb1496930c7204723d7c6050bbd16be07090b71486368c6aa8d9d208e16bc25f87e30f5e3c2cb018baf167e44645ad47af81c242dc5218d55208e36746d185af0eda218ca6195ab1e3116be7b28c0d17662dac5a78bd90cda54641eb81e10b460cf225fcb691762394c60544bda16e29245038a4311b235546ce876d1eca543c6bb901d2d3e5a44a9195191d8a3c6444087871c962cdc7958e5d0876145414f81bb19421dd429d88b504f10386070844390be218ca884441a4662f643428ebb18050d06a1992e884af01cca354203971e17ec5c840e190b6218c42f918b04ae038410181fb0e1257d4144d45d2ad65a12101d18b0eca218c42d885f1ae2328c431885b10be589c1018289171a2ee45d88bb3174e1e0c36d83411d763a7c5d6910717510d06b138a430faa23643ba83af21550a2642d886310be0a2441e95a3071e2d0c75d910716910a26b138203148629246aa88d9140e4afc8558f0b2c86110c59e420388822e7a070c25710b6218c42f918b0e9a1d2c14480e10e121eec3e38d33040503860fe81f510c6217c10194331a6616f403a83412662437406284fd01c22002101c85f097a4f3c42d886310be12fc3918121148629245268d0d1aaa384445f94dd1002361c2d78c1b169a30541e392c71ba20e3c3c78203086516be6c387e30fda16bc5948ae918423e045a785c11ad20e3c31e8433254e22b2391cb9b0fc62e7225ec86310be12f47858b3f17622b245848a8317662e9c5d286db0bf620ec5218a49140e1f949258b37110a20042468b2f231e1ebc45144bf907a20ec452838f220e40b225ec86310be2e6c5ce8b8d167a2e3c1c7883d1492281c3918e19040a22dc5c94289897e57fa12bc85b10c6217c8c582890e9a1d4cb1390411f0e095c3bf84411e162d6c5dc8bb117662e9458d8a5914b628146ca8f15097a2cda220cf0b1769095e3a9874d23161c249ea825706e20fe4855428990b6218c42f82890eda1d2c2209642a7af038c2de53b597223c2c5d350b3983a300c859880881db03b45ac5389973e31745c3533ba03a138a25ec83b097a202298fc6470c8a3902987cd5511b230cc7ec4fad878e3eb256bc1fb15ae1c22977cbd71d3e2f9a93fcb1515aa22b2919d56d17d11ebe18d898688872e6c3ec8b050e462e7410686db0f062cdc77e8773165e48ac221850b26751bf637e87af263d489e36e87149ae3589caff8d71244e20ec2f48c412c4e505c8558c5d081610345c28ac116022e1c5c195bb16f248ac75d85ef115948ae844853b1452281459b5227ac4e290c5248d5511b23c54a0b90ab18ba2e145608a7b16022e1c5c195bb0db63f648448c329ae32e6c59e8b9d1ae22dca26dc5e709b61782782c5f509263c147d851e5abb220ea7c3cba3171e2e6c5cf8b9d14f22e4c883962b172e20ec67a8f86a08341048e7962714863554aff968d18ba50b45c251cf907620f42f491e50bfa17ec8e785b50c9a2d941c08b7ea3cb2d741c08b76a39f2d7c1c08b78a083589c5628b0517462e3c5cd8b9f173a2d645b98a790f060e0496d8883110a158c2ac8411081e22b2144d6270eca160cae480ff20820d448e78ae3038e2da48ff91072c1a5724ae382890b0a290c44292931aaa0eb47ec51cf81fe160c3c1962714fe2c145cd8b3d16b21b6c1c6883d25b6220c5218a49110a3554503818d1fb23bf43f2851112dd46d618991289a6703ac6994fab91c226bc7d55127879a0c341d850bf841a473a645cc8b06713eae26384c90a1e15a2634c64d289530ce1e783d1075e449c83e44bf897e20ec41e8671070e2d0481685fb0bea2d0c32694ab168919c65bb8c330bf6529a25fca43149229046ca8d55140e3194aef90bf18d230545c18313070e10241af8671097e21b2338cc1514822e0c62e8ae5164a0c4c85f838718ca4e149bd8a4312c2355420490e1153e0f443388e411f56191431c864117ae512ca114c6998d23d443f18b371c96115c53d8b0116ee3864248848d081a2dec736831b252616248b1881ea3171bec06350bf969a2d3caba8b3a8ce32c945728a9f182a2e0c3c68313270a31749bd8e40888341041a8844115fa2d645b58b6927f22d740e386990ce220ec2fa910716c119c65248a070ce111068208441107a20ec1c68b41205a17d48838b44888341041a88a43149236546aa8da312c2281c8da81c71de22c6c34c85192316110457c8b4f0fc619c6785867088830f341868c81217e0e3422b8885110e361c6708fe116522ba422051b59492281c5c78b9b173a1f8c59b88831c32122433995b9172541068208a43149236546aa8a072bbe46d45b58b6916ae3d4459c51b5a36a462e5a6918b182946d663487e32bc631746408b3aa3173204af147d594923c545218d5510da306c5aa8bb9184a0bcc3ea50d9910e220cb4a87d92d2142aeb138884a04b3c547c350198db61f4477e88832316296452d85870b12281478a8e4b211222142088214a027225431286c69f57290c5248d55140e21aca914f8d979a3cc65dd863d17813ba65e6849317dd3a8620b84150035) (ReplayFast.packedGroup 6 0x3554a668e11140e537462c86f322d22c6c436832d173a2e445628b05114a2e6aa89c699051e19cca88883b23ca17a41018f430ce250a420495b0aa230c7c7b2823b148653fc0f2950797ae2f645888a8b097d07965218d9d03ca172e8b48e37161a2f1425f8bc683cb191c5218d9d12d6292450389610f0e21a45948aa3182a2f1c5ce8e41119e172c7628cb3124e24341e581e506320ec2a7fcd552c5153ce8c78d98a9d7533431e8643296f2a2ca5b54e3859214ec0c688aca9bb1e1c3cd8b2915462f1c5ec957708c2191c63c94db918a26b49dcc04b2771535e5b48b6b16be2bf4a6ac5cb08ad534e41d91e50bd23d0c8e754cd9b3a34346aa8f2b10de2f1c5ec957716d632cc23083330b5952de33d867d0c7a19045eb8ad11622556a9b5ca431aaa2e3c5c88b970aba2e6c49f936b10dd4cf60ea933ca6d71e6c4118a431a1a2e3c5c88b9714fe2b145828b9b08c24f3c2d6815d26d5529e2f48c40a8db012c2655469973635a45d85467971e35a45d2546398362f345ef84612179513e3698c59071636843cd883d23da29247538a071102063420287151c2e14ec456411d823a110a637c31118dd511e52c86a50b5f10142d744978fd6125c38a5445840a0dc2a16c417082a33e2a11c79b12d6313473853f5949e31348c053ed809a094a9eacfeb18f54f3e5218a491aaa3c8450391811d8a446a9bfc0a3014a10da8ebc01923ad48ce1e8907ca3f7355479085ae857f45b444282bf0592092a0b9cbd708c619140b951a3907a29245038ec5149a22fc5218f211aaa37448c085cb11a631e46c3893d18a20bdc0c08436a23719ec33e8c5118f242ae32183db10dd410610687ed27d93e1e28c86f09e8b441c5ba4ea7949a22fc5218d5507b63a9c4374f219aaa36743cd937f21791d8e020803f0e35172e3698a431b3a25ac5248a071d8a37646aa8d0d110206349f68715007e14ec3b688ac823b217c08e42ed85da47ea220cd551a1a2f545708b21153617bc3b686452bee10fe28b886a863b0f7c2e5411d81c21d8c7b2811d063a303421f84412ac23b0e5218d9d14e6328a729c6410f3621aa6bbd2a70d5d26ee30b89ba94e7114476180c688832d3c60a8c0d1eca216c220499585524fd2220c44117b226546104441907620f422092330bd20e1c7a18b84932b221c44187ed1bca2a8c5748b29148636746aa8a4f12d62ecc2d7cdd1267d10fe18e8c1501c2303408e8f650ec6216cab08a43184219cc5a785af087e300c33b8be9132a0e1c6bb49958ce610fc601867717d226545a7860514e635de7eb8b8494e729046328a49140e083c38d8365091203bc2f2499590c658fa2d7ca49140e3b146ce8a4f1aaa34343398aa315d22ca45ec896b0b5e0dec1c38b85132a361c3b6925117d126565518ae916520fe444090c10e2a2fa429d876c8b5f16bc5d9476d8d0217bc6288c790c5b191c9aa886e8b5f36745ec896b1492281c7628a4118ca293c6aa8d0d15462ba45948dd10c5a31e46c38c510b5e1a043b68be892d7118c3cd86f08edb2e146c38d551ba22a8c5748b2918f2314433e9107180516be107943f0e360d942e6818b0b5d18b65ec8aa315d22ca444087150eda471c23186450c590c7608e80e1063a2d34605899514e625ac6bb4a7394864f8c5d8496b953e2b94592831f1b3a355478c87fd1e5639740ef851502c222cc4b58e411106221c3f3937b20fa101c1f0499598163d945398a43132a35de42d8c1a9ae3440c0d586b094e719cc41d883d0bd20e1c5c18f4325de31a4a7e49958f0e2a7c5928d9d1aaa236478c87fd1e56397414f81d90a2a05844698061125e26a41d68ca10ef21fa413c83c717610eb629c936e863b047407087630fc60c741d6888310b619cc57c8a7316aa12fc41d883d0bd20dec3bd8a03166e12242e185df168912fe5218a491b3a35545038f190ffa3cac72e8b371d8a115c14f851502c2471a1d6cf65096a0eb442d8387071e0dec5dc8b75097e1dee6ce8d5527d10eb642d83ac888b217458243ad907a115c5248a07166e290c3f194bb0412083c1068883063e1ebc0c6853b11b2355401f8b2f11b624a44ca8445130e0eb43bd805f04f2446a222c53b0b92111424c47af96123c2c4318b04875b0eac1d68e5d2c851dee4d389290ef50c7642d80e116961f8c08e8f650ec60c74a34883d1106292450387af29d210fe30b864d27650c7618f84b528d22f546098ae116422a6c3f18f65107a220c5218a491a1a281c59b87e51ea2492c22b853b165e06344c6918f11b6261c4ca8d71063a39bc1d6843f115935c65ea8c13001a02dc24c85c126b63d143228466993b0f5421949759b46326c45ac85d1735229659b853b1c9620f45218d9d1b461fec72d8457031a0b248e3808918a244b406a8975002e104c8c7830b130d047642d811c8ef70c7400684f70ee61dec3c582c28fab193492247af91061c5424486730f5d1db641e8a49140e290c68688830e2a492c442853b031a16be8d188ac897f280c5218e4b107a115c102837b1e4112f60f08f18823b03847b2876d216e290c5248d9d11b2281c08e8b351836304c610964317722d54a94959516e2392c59b95db075610143fd8e450a762cbc37a87891252269c21d82c309ee327208ec0e1216e29245038a431b4635546ce876d208e3d943b185af023a)))) (q (q (ReplayFast.packedGroup 6 0x1f6452184411aaa2f946d0860b0c72468a637c0e1023a1d746378895289d31be36995810c722a4414792ef26d6161474f95f114862924017846308b63434503935b0ec635543699013130e2cd45b8830f18dd4bbeac092ef107a441cb2252ef8b821b4c34c8a431492355450387632026309459a87d91b9e370c44294e31105404e25c886f176a0f5c5b642678d32047444a80e12b021d7425a8267182e302c60d8bd71762404c31c8645289e1db63c88bd7153e2b9459292ef17ce290c5248a410b0a17bc6868d551e2a35fc8c0886d2386202440887e1084a1db44435013989e4edc1c285ef1706441c5f34267823a03844318267181e2ebcb258b9894671b4c5218a491b3a34346aa8a071bb21d8c27384b91e423b145968b9f176a0b3c1968f0b1ad21fac31c876d289e4daa273cc251772592c5d14267823a4f5436988630d32225407095810eba1d7ca24936b0b0a3a7c2f78a43149229045198d9d1a1a35545038d7f1bb21d8ca3184e704ce15cc8094267a7aa518c133549582d605b41a442678bde1614312804f036a06cc36380750ada0a3c0fb834706960abc066826726b616a410289b90a2a370c15d8223165a30943b69010a8c718e4548935b03ee3982a24c8632891513e30591a38d8e135c2ef4a3384760dec1ca9011234630943ec8a32a3471b4c5248a070ec6290c6ce8dd909722cb48d18bb4a8930474883963c88832f542c28e9f0bde290c5248a411e2a35fc9ec8883110a101422053d597b612e45ef536b97d612e45f7533b81720362978c58901ad49a65218d9d14e626ea2dbcda10c7216da92dc61f2765031ea0c80c6a3cb390487794ad18e1473e2448dc8a1ff0c344c050a98b0a2de251ac01d146941de6ce8da321fe261a08ec85b02393cd6462946c9ceb0cac7174e7187820e2c2184e6797260c345b04e33972e0c345b24c33977a19dc5e04afbac762e6a08ec11d10be218c40048f382b63d623dec79d1d1e19c614f886c8683124c3698de51106221c806935d0fda0d0446889c511e641da1a0cd9d1aaa39d41a045cba1522d62271c0a701422c5424984c8890f0f5c24344bf9cea20c422e44879b42101c8f6808902b65252221c32b0b510d061968afa8587191c934411d823a110a15cc7fb189a3d5a149c5ed0b5107962d685a501aa399a0ddc30b230d047633980e1023a1d6411d885f1eca06ec0f28b2115c2302ca858bc3181a304c149883b107a17d42fe8be505722ffa149ca43149223645038e4b166e385c22b82c90a762cbc246818d11b624a44d388ad19d639542fe81c3042e10241a982c30f1e0a547fa41e58376217c0708f650ce604743ac823b03ca2bd459a8c1b18422f34aca8293107620f42fa85fd17de302415ccc691fae5912149ca431492367446c8a071c962cdc22b82c90a762cbc246818d11b624a44d38ceb1caa070c10b840905861e2c14986f283cb06ec42f80e1023a07941a094330572031c29487ca868320ec2f480e11eca19cc08e875900e60d0406392cd14e649243bf88191912296c435863910c6443c2ef954c868320ec3398759294e0ae4326954d1fae473a15cc83b0bd216d20f2cf650ce6290c6ce8d5514e607943bf92f110d618e415c87cb0a3e18dc43190dd0b7a55540cd8f3509c50ae65218d550efe21b415c834110c612fa1a0c86316d60f345ce42b990c6121a0f2ca431b3a29cc6aa886305720d040f28787097f51245218d9d0f0e45a46aa8e5d11b21f8c25f84570eea0ebc58241e5948635543ac8b9d03ca0cb63ce925a85731d645218d9d10c623646aa8d95051e0c0424381e50f0e3c6472e81d5077e0ae4138877527f22204af141e59492281c5218d5516522ba45518c15178e2dac7908ec5065a0792243c28f148635540fb84870f0e39741df968509c74cec27192c72b61121e5248a07148635545948ae9154630545ce8f211d8a31a4a5b867b0cfa49ac63d432d95462ba45948a431aaa164434c944f17650796a5b867b0cfa4f520ddc85f01c23d9408e875903762a6c5908ae11816542c5e18c0d18262f542fd883b148629246aa88d9140e392c59b8e1908ae0b2429d848d031a2cbc4568929134e18f4738886f0f1e1e3461987bc8377217c0708f650ce604743ac81bb0efe205c40c85cb03ca20ec2f488230d8e2a44327848710c60cb22e5cbcd17be518c2fd8e3283cb290ca838d9d0b9506ee070885f1eca04743ac806910c619c45218a4903ca36745038aaf15ea2cd460d8c21179a2f7c5d194631c962cdc22b8e5108c2396c2fd878b037519c641d883d23ca208c88396450ce250a4452cba50bf62e9a0f2cf650476200c5218a492a0e36746aa8e11114a3d945218d9d2a0e25ac5248a071aaa343418f81e510464daca5b867b0cfa49aca098e711aba2ca45748c150f3a556a0f2c31f148635546ce95071eca08ec34c94cd1e323974795829f03c9533634c8a431b3a541c7b28bc71ca238dc1509510914b5334452863d178e2dac71b8f5729b952de6008c03152e2c7425f48a58f0e45a471b8b0d097e2f120ddc2c9037614ec8e394f3214d0cb61478f65065a208c41d8a431492281c45294eb1802300c5e98b1d29a92296411883b1492281c5218d55051e0c7c9b5951129fe49ac31e94b6865b0a3c7b286730476200c34c951329a6290c52494d71b3a) (ReplayFast.packedGroup 6 0x34444c28e91173a2a8c5748b2917d2300c2f8867706813a4607081210e921d5c1ff8dfd1eca3444712c7e32d25388e3bd8a031c96115c10283f923e1344630391d1091234445ce81c71b5a5112688c7870fc62cdc7a08a0308a2355468892fc9bfb30345cc9539038e36b430394e91f7d0ffe09080e10e921d541ff8c0b180230545eb8bc518361e1c2308c4da826313480743ff82420194610964308ad019607087490eaa388c7b283ff23f6296476f8a051c4a1d8c238951500ca2e745948f81180658fc8f24471981a530c22b40658f0e1f8c032928287ff0ffc2388985aa222066619888288e32a147b2847117ca542ca748dfc88e311842388be9180649a433b8a4688e31e1c3f18f5f23c62964319886a87ff2f4c5e795070e31048607081210c9a186436385b5103201a2090c0e10e921d540908b9b181630545eb8bc518362ec423083c71cfd048607087491eca1d5c3aa8985240e18349568dad091221441bd8e2302422e8c5e68c1316aa2ee479d8b7082433d9409083ff1d2254521ffcc0d175e2d9ca618b37140a0ffa090c9f51dbe32d423881210e29481e34c8f651c46481c5f78c21155e2cd45e68c130b0a17b4249959508c23d0438a87890f16280ca79cd0d29e63a72903d515024e388c230920715462ba45948b4f17d22ecc7c0963f27ea22148db95130f36545c3138dacaa2f54849fc8389288d544e7af92e4a40f481c5d48b932a263c2a903c4610ffa27d465a951a9c472e9c5c895071e15261607087491eca1d5c3aa8985255a1224711920717462d545dc944f1715481e9039515974a2e3ca888f0aa40f049c7b2944508c2481aa22cb9d169e2e14a278bb2a40f1e1c9034e23974e2e445bc944f168526164c28e229d231184a8f4e23977a2fbc5f48bcf17ca544c2308e911c461ff2765d44525d926167b295232a2a159ca4f8e171406281c6ce8ecb2a4e161423095171309549e4108b90a9e753cc2d455239eca5454442456796822f1c5dd8b8f16ee16142b38f50aa2f2e041898b98aa2b541ca8887230fc616142498b4f237e2e12a89c7e317d154463f18bc6aa0f1f8c5ec546397462f345aa8bb928c62e2aa7fc5ef17b553ce0af864aa37f0c4c8df8e6aa31b18f48c6549986260f1c96383fb293144be8978beca9d72e6c5cf8b9d0fa2538e5cf8b3d12862e321d4c1fb075153765d983851709535e8fb8a3b1c86501a7c3c5151f0d53565b386d316d1534e7c095869f1b06d43644721ad1e3e343198721200649a280bc6db202d53365cc83c7175d52de54d8b21181e2e645d79211170152b60ca819f0261529ead7946790d621bc86f8791078e2ed2983c01900364c1c4f84f37982e302c3908f36a83354fca0c8b86a8cb2e7c9638bb4a8c7124ca27cf7d191e39aaa24c63d17ad207e5c8881f20722de28f2c6d30c7a21bc52c8edf12d6294c4af88b10bee1184659893f0b4a16b43ce88350b0e0ecc1d88153037a4792a0cc313130d4f661c68acaa79f2f7c2f78beea67f2c942718b0ca5df006c00e89f0a4d3205461051fbac521574a7388150f0e4b1c5d394131759477eb01886c9a6701bc69951d5979a3e34a3351a397de18cc5d490139ad22e4a761d467179938e65d68d69172d37663ee880523be3142691c835223d00c63698cb100621bc2651cbb107162da2637c625074203940da8ff281c3216c0704a339e8622dc860868f0d222a82243c63d090d1ef6a0c94328ebf217c80240c7a4b603a465180c728651d7631c925a88830cac37a426790be56120b9c85f2c4d04761c08e4c81c3047407095810eba1d7c0b982670882303c6058baf0fb2220c3ec8bff18262b845908a9b29d21814519883d1dde50a41bd8b670f7a2e02519ca431492355478a93d9110a1014936911a8edb190443544418882305c60d8bb118021db4519883b107a38e4a1485f306f60e2c5c18be70f7a2da2519c791148635548c0886b11064d4444386410c861f842038db68edb300460d8a9f15ca2c9433994fd0eda20eca148d2317051db63c88a431492355478a918110d61a7432088090fc2446a220c44109722cb45538aed176a30143b68b6d071620f45218a491b2a4f3c6aa8f21140e1a946f291811fd63b1499f476d89721db441d883d285217a42f9837b170e4dac3dec0e9009e47523b6c6d31d85099e0b9811d01c256041338c171816306c5eb8c010216121e2fc93b684cf099c54d8b2115c2303c6098bff175e2f54a7387d91d76290c5248d551e2a21ac9ec888511061e5c202911a84cf4f54133844190c6139a133c4b9165a2a9c5768bb5180a17e475d8a43279e37943de4173823a225407095810eba1d7c0b982670ce631a463784411bce303a220c5910d3208ec369844117722dc49348eee888312e45968aa715da2ed45b6838b107a220c5218a4d1b2a1fac3f68d551e4222fc3529181090d099e326961d137505ce34c811d01c256043ae84b504ce19cc3428441182e302c60d8bb102e61db2220ca33181e304c5d78be50fb21102519c6d327aa4dac74f85ef148629245038763092e1ef66ce8dd91aaa1b4c441888722921f643f68b2d184a1ef48fd4267823a0384ac08267146631be60b8c0b18362da4a5a8bb09467099c08e889501c256043ae901327aa218c6378a331d3e4daa809cc0f18262ebc5ea8b6728ca)) (q (ReplayFast.packedGroup 6 0x4aa22c0c0c318362f5c5cd806501c226ec5b4885f182a160460b83cd1fb2296476f92b515c61d6c5e245818b02302a4ddc0650186306c5cd8c1701c2217c60a96270f0627343a889ba939b03840618b9b00ca305c60d885f182a589c3c18bd7164a2b9454f8c0b1eca27243ad83a3178a1dec2308a271cfe36143c2880902c20f3c2ac907d110927260618b9b00ca305c60d885f182a589c3c189bb969a3eb45d8484b94a2401a093d0db0032550a061c0e1024e1d4406180652b92030c07081270ea2019442f8721a132160cb1380ff15c61e0c59c8fad16b516063a88ae288e355bc264412781c2049c06180650b02038409384710c0e01943b0885f0f8a01a440c8899263511c607081270186019423885818eb6556427ec9bb00d2217c3e2447181c2049c0328471184a304c5e68bef0da6124c6e78a031fa636746048a73103111c6070812701860194300885f0f8a559c03488192d4658d4aa88b1b14b2281425c8beb1792589c70c41278b021a6407084fd0eb6030c032885f1eca559c09392ad091211c46098bdf179a095c94144718c02477c52c8edf08e212e43788bdb08c22f22093c1270c02559cb138721181a303c5e18f3317c91c869b584b927aa2f24a7a92828b03019407084fd0eb6217c12dc25b2d1e299c25c94e68a5b118491d44fd80ca030c2c195c90c0212e4241425baace299c4358f5f14b6303c5e18bff204a303212bc7d91849052e3ec8c0e824f2abc59a8c2518262f7c5e68bef0fb23cea061c0e10186049c8c588191a661d3c12d806510be1c849eb85b51096095c03a84fd0c6e052c1fa8099068e160429644fd8a3e1c240fa84fd13da28e420489f28e43096c07081270ea20194061918b1032217caff943303fa1c243bf95d52c4e47449c484890e4256447698a0129d5049e032825b10be049cb13863109724e2212dc0c301c20e6412d918b04ae50cc422c6210b69096e07080c300ca096a2b3c23323e1096e42f87c500d2206412d856729f1206632686190b69096e12d85678c0e580212dcd112d45048600d95888187217c061825b2bfd030e061885f01c204843a8874f00ca096cb138567255a12249c487210f063b4c5028a291f4653aa390d4d31739159eb1393890ace2a1c5868bbb171e2f1c7988b770f060c4c80c4567ac4e4e242b38a172c4e1c846be8c5d16fd1c8662e8b788acf2e7462e8b8484b703848cd80c390be038409087510e9e01940618bdf17de2f34610960f0b0a17b424986db141226cc2e980ef04b6518a061c85f01c204843a8874f23160194061872110322ef45e386db0acd2066b138819108a2e7459e93610f06281451494e2908b589c40c8699108a272479994d2908b1e0ca694819973e307436d8e608e43380cb1396350db61e0c40c954b108a3ccc6be8bce8187589c76580c3150e2b345868b8f177a2f1c36d8885236e0fe498791f1140644fa061c2451d96589c1cc80c30d321c845c989c997d2220c4428d612456103493f47218732124c4e48b9d172254cc39049c989263c2c4e680ef1e662f642f689c89e671b6c8018a031aaa23647ec92bd0ee927265518ae916522f642c2934d0ba627144e48d0d1aaa3844958926110da48cc44249cd84b62eca061d6270efe1e643c187970e122e745518ae916522d3c5ec8be903ea56cc24985ed269a4cc407785d313922734503924b1c2e221441986dd0186429a765d62707322fac60e8bdb2a7e2f24a7a87218bda1b6c72f8e90848b589c701963504b603bc40c9627048a552a12dc4ed1ad509163c19627150a096c77e824514b2158c4e38a051f622f8a12dc6db2c4e2a1431987210e32096c5018a9715ba2c7433f930f08ad380e5428beb2a7e53ec79944db874a189c07281b5297d048603280e11c063b2c6128c1317be1f64090875b179a217cab3928309124ab453341219d96304c0328c251c061f645d180e10ec22d5430884db0bbe03bc2448dcd1416255c8cd812117153b2e03286012222303c3ec8ecaa2230194300885f09722ed4b208c1c9ebf12e49ea8bc9127e3012701ce0300ca309442f8c212c863ff279dc58508c217b478491e314061e543c994f29c07019442f86011c06542c765cf0b175d380e42f806501c2380c3ad84b927aa2f2423095049c070194300885f1eca380c07080651a213a466b580ef1d950916122886a9c0712e47014e6196a22e1ca0c92de9c4b00649774e0396a22e1ca0c8bb5129e3df26fec1d51cc118063008b9e9a230e646884dd3981e30345ff887717c9344625c8e231839019642f80649987374c19e4adf81d20e943109398930b189c839484596922f8c5e98b7f092616148df48179c062d12090c20f06cd019607087570e921d547b28121108a205c034806517362d346058c15178a306c5d88787078e330c73f8b6908c231045eb406580ca0d065d1959522210196090881700d2038444888450e923d943ab80650b6a18e41a083ff9c4a4f9a1a0d1d1091258a452c8a05166e3f5ca22412181c21d243ab812107fe0d045cd8b4d1816305460d8787130a53f483a94ec930b181c428837b1c562da41e68ade86830ffc09080e10eae0d045d18c212b2a2614a8090752cb126163038cad23a22144077848906f62cdc5058957211e2e2c6d681c6868303843aa87490eae04841ff8dfd1eca) (q (ReplayFast.packedGroup 6 0x1d2480c885f0841339e0b98b910ce6216c5cd8b99160a29fc5c98ac5174618046738b8f25be291c4e286451bca35548c085af110d339e3aa88910c46400a4f9c3a30ea250aa167c1730ce627cc1674afba0362eba4f9c1730ce622444c28fa0848b09145f68c0718323cfc67349598c7a34346aa8959011d27363a9942a847307ec903826f04d60b4411c46559162169a273cde716d90916b2386550db6273432a8ea915f627cc42d81730da619cc44c8edb27aa558c12284e7227e2eb2122d0190e9e217c12294f889cf1b6c8ae84e70bd61b7c36e86d310620f1c31e886f14b2297445889c713ce023c6b68e9325be4a8489886ab01664d648324afb8da605cc339900b1f1227ccab1874915f60e648f89207285608ca57dd04d208a2eb250bce2716fd19560b9867315f605cc754865516b23a441cc8b9317222e5c2f5953310b62e8c2ae900b1f1235ac0779197142e2712748c5db02e5195675486551db5377642d88988cab19540b98673059d285e6868d55130e377450b465582e6216c8058f890ce627cc32a8d6b01de0e649ea85851f8a2a142e889c51aaa47542498e908cab19cc32a83a51f8b1d547e251099b02302232ad3d50caa0c4c8268b7493e727cc5b24fc7a58e533c4354edb974e4c440b94ea987fe4eac5d086732b310ffe9d583ff1d522e6c36d89cc9d5319ccb1d86730db6217cb1f88869bd71c4473d43ffa75619cc1ff8afa93631d5c8df43ffa7560ffc34386890ce626c45c99533280e2e4442d8b8d05762c1453f8ac5174637ac5c784930bda4b7c75491b7138a0c3c1888d0d08ba221c7df840711c231444d488a309f2114c46f4debac6e188c5c68ba3063e22446f587550efe215c62c8a5913120e7c7b649b190b63b6a32ac585136226cc96f86549db74eac1ff86870d1219cc9b493d50b0a0c3418f9109136226044d98a5325be477cb43877f0caa0b3c6f5c8910eaa15e46f54655a09a2e921ffd3ab288a216c1ff8be717ae30042f58b9b106219cc18f810b1836195476d8ef11f8e29645e288b1138e023c25b85cea8c720b4292c525104d51169d5867307fe2b946008bd7153e2f9c5cd85eb0b0a0c3483189891362278c52c8d1d2732216c08591f9183550667078b509f8f18a4027875b206a1a540d081971f8d32362cc83368fa31f446464a1f8032007400d8a1ea7af0e9c7dd509991161d5c84c53d5a09a2ea29d5c17318324eac42d8173184e217c0b98bdd17420c345f685851302294c60c8af116622aac60f83cd10da0c7422b91b70f1e1e3483e4ffb8c4a15e47fd53ab8db6339a9ccc0d50c7e169a9b7c79503c632c2466c7e9119949d693092748cd7161433549bb803e26ea9b0c699000d4c3e1d094a8a3f341a48fc4557a0d2155a8e1c0a7238545e605291789f5345a47d4466b8bee19aa425c37d109525ce05289729c1b0e2470653078956585a694c5ef1a5126f600e89bca5eb4404a5f4009863e0022977c01d260d1f9636d87e493bb0c344ee4e638616398a519c39714654b7e2f696a6a57b0c34b304eff871a3bfa552c22f1549142632b85b4875b14241d64c3d863e30f22ecc54d0bb10ade284936e80c70adc03152b98146029421c52b18f5a1c12954c67903521ab2941c7dd057a1c5a93fc7db18a1492605a9678a3374bfca84417390b605ca878cc01182e30545e28c8d8f023372390c82f0a8e15ea0b9c0c302e63234306884d10a6224439083992c79380e7d195e88e4305cc0618c8d0c1a214c42688911c060e7442f87212b91380e0b98c8d0c1a178407780c3109a2244429885f074e57242c180ff2b221e0c5c68b591c8e2dca646ce03074a3232701cc8d21e2212470150f1818643c40b94e039c0632340b985e101de466c1d3930d038e15745c68f6716e5323664681729efb2dfc7be8b4888432e742108b9a84ef09dc72a4e698b1a39a2903c1f5265144fe33b95690e3134f631391be82e744fc0618f33227e34f4903817317362dcc919cb8d080633fc5cf4173a27e34f4903817316ea452462e4173a27e34f40b9920781864796448862720070e9442b4d3da27e030c69e8f338c4e4f7a69ec85f1e6634f489f80c320054736b138f0a9e673ccc89f51bf874e215a89fc3ff2c8d44464928a30a21f07d46535099874e213a822cba91b8e2dd2812c3a7220140661cc884ea007189c9d5417382e63c2a730ce6117ad3ec6244855509d13d7e4a886a49e67189c44880c310993cc6377833a9e534bd46044ecb9e5220c45154e61a7aa2f52701c3a72a9d35f64c486a49a6747343524d1186fa461a646c0c307212a1e159807487ff217c1ff4a518c2a4eaa50bc835191a0d224f9cb6121262d6a4e6c85f1739151636984610a8927262958523105d19ae24985630cd5270e5cc8b3d16b22e3495c8b9c8187216c06149bb821a4cc232ac1c71735160631490728a8b41142d244fd88c2270a061c0e10b02030c5cd84fd23161d4440c8545000e2da22a2c4fd01c2030c2c0918b103230040328b9b10be589c38c8c5d17ce2e0c97e83990caa51aca1944fd80ca030c60d8581182e2e6c0708c0b0f2213f460089bb16d22b8c58d875b14b62f1478a856302e6202227ec64d0c32206427e924900d214a42a2910e9377030c60d8065182e302c3c880e113921d6c1d1885f178a3054b1385630ef6) (ReplayFast.packedGroup 6 0x96c6004f8b80323e2a93ad261263e49d20e8c1d1046159561078250aca72e141898b9caca31b54b22c3812c8946f64678e41114e46f407991acac8f04ec1db42a980324b7a143c2a9050d35b691b8d6d101620249ac8d6eac8b0c2ca1e5641844e529275cc1031d714c06020803d26022b528dec8d718e203cc8de563d808200f42158ad4ac7711847175637979611846084c5597a631545ff563597722dd4189918d17515896b128b96ac632e9ca148b78ac5f2e442fc8b96ac4b30245bf8c03175a2ffc3c39498a823127ca084239809e08e29b6ca8103f201d233cc67926d930e61c28c38ac430f0c63c53ed85e64fb2b0ec7371d31347e8fb8d1f23ad586601e8e7c8a6318f42c28a41149636546a689e71f2e48a428392a10d561ab42989618a9270deca499046ac3305f471f56178c7a5422b0ac3c12231584e1cf8ab6ab7356e45cb55a58e8e5692b08cc0317fe2d947838b4895a748ec56989f4ac1f0ab4414560d809e29d2b05c04f04d157fe3e39258abf30e6c02782feabef290c85b55f595fa4acc57c55f3809e4eb2af7cb550f222d42af6cc131b9a306aaf4cc3d18622dbaa29c75328a532866108c25202e306a506ca0d194132ae5938cab056d578e28a850f0d55576661086d51825575611d9442aba318e497455cb860207dc13755c7974a0e2c5ae55c380a204a2adbd5b716e112ce259883aab830c0413782b51051489e1d0942a8a3f152c7a98703244e147a37dc6fb00d156f672e8b9caae7368c6aa96292ae6304aadccb7f1ef62eb2adbcba32b7e2ee2adac3df23d956ce60f8c110f0e309aad4c3d71d35569e25084e8ab4b089439655a3889a1ca27a5cbb916aa304c5d18f4b16e156860f083c1061a5182a9bca052cfd534e1eb94d287e754dc1f9559f836e05ac0b785b8ab3303742dd47bd8c424ecc07483a50f7a18841d28c4100d2214aacbc6212635564e1b08d912915326e64d8b9a99a31d3c6685591895e3a62ac6cca7219e07fc039847eab17089c1ce95899d7e3e9aac3c88d10994e9e3e98be9274e2f1aa51cb8d173e2cf45ce8ba329462d62ac1c54b089a3a62abdc77f0e06559aabac3a5156d55c6a4a81b6aadf25447264eb39246006a700ce011d6555b63bf9120aad32ee42018b8aaac715342a88728aac30b54168872a85b70b5c16d872aaa47548c5ed555988c2555e0f08b40aa5f3c64a97554baa962e2aaa9cbc90fa62f1aaa5cbb9080654527ffc0711ffd550674c8aa1193e1caaa9ecc0917de2ee44e78b8aaa77011c024872eaa73300c38c8be89f17007400d8f8aaa630bcc425552fa2962f1aa94cb6706162e026c2c8311b090b7e397872905be1ffa813d489204d548e3e98bd8aa430e747d3551f97aa2f94a7492289d331cbc74c87288a97152c2a48728a02b1cac2a7872e9a5b40546965511aa222f12696d0db1a5934f644887571a7940561ce901482e70914167868510c605caa8bc6db0ee953ae5dc94eb171554566128ffd1841544e12b88848c6b40bcb4f84030c69541e8fb91d71476007458b920b1c1a28b21ffc023219d0b3e122883910c60ffc167550597322e6c5cf84b91745540e313931b0ec22132696c39d1a5a2a841b9451fa9e61c0c28f8074a15342a45bd4e919d222f9a57dcafb176153d69538432a9e71c1c15a8702a9d7589c66a4ce799ce2e0aa69c30b06fa456a9eac3a720010fceab383f3181d4b9e5b48b7125ce2d9a976caa315d22ca463d47c995362b845908c7a8a5714ac3e44f8b809201142f34f7d820e0e7c97690c085ff0bfc111826c84b72e5c7be8bac848b218c0b986732022096c12294cf1f164f52a67c75714a14f5612280510c2a4f52a5fc82f104a0b5418154a98f0e2daaa35c10f21b55116437886d24d21e1ca734c8d86160f5c201837d230e35546d18987191a21ba79bc2372d22221a290c4f109de14842bf425b84b6218c0b986731e6d3e861bd88529d130d848478e889e6f55a47d0966511113b3e79b8c1a84b7091442d889904b63b3c3088107073e4f542f184dd10ad3b3e122861504b601449ea824484b7216c44c824521e23b3c42f825a9f171844083839f07223e2c9ea5407971e4e7c59e53d59466041c1cf89bb2a8543c61ce8fba9d9f0e747e0425b9cc23d94767825b2c4e43c280ac41520294eae1be8383167139361be8e4ca6d7540cb4895031f7e5a7a997c415082e26e41ba4355820e0d52976caa106e94b7e022804706e9091641c88630489456e8ad886ea553052c38c497f88063f947138c51223631e452f81ab07b625fa1f9cc0b175e2d2c60983f318193b3e6078c0b17fe304c7678bc29bdb105c0848d6a81fb036c07e80ca8f731ee46f6522780e201bc3e451d580de07f4540513f874a41a6995932f069207f40728074a0cb1c240348704a08b19dc31e85eb0b0a368452c8a5d1162271c4f391b32542465c71392a920d239f26f5c5631ade203a6b8c495244d07764618e41009a0774129442d86160df46f58d7c85d72794514880f05d610b433e867b18a235c46b7442d9452279421686aea03706a4357442d911210b4407500b808200f401f92eca00718a49df4d7d8616100c1be8d7c9db70e7c7e24ea9979e2f4c5d389cf16f13a469b58be499cf59445c5442181ea03cc62942cf82e619cc1678b9b16b22e34b1b8ce71122))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c40239273156617a49b58be51d52218ca5c84612aea2ef2754cba9209a2e4a749c93117dd2ace7328ab31772413465ccba310c62ff2559c07123ca011c93985e915fe3cf42e0870d1566296452e88b1138e279c8ab87191b02597c16683f91aa23aa46b58fa71971354664986ad0b8248a40478e9326023ddc0ab800d080638fa559c73d00e2479402392730bd22bfc73295751e7a4424b1490570912354476195af209a2e9c9148461156627126a8c5c117322e3c5c8953308c235447c25109808e01c4732886b1ef3218c43090389e7b2eb48268817902e2e5a506d43721b518ce11684f59d7e0dc208bc863172503f6ad1854b1e79011e7bc839915fe3de41cc8e650e7a4794038958b2d72218c1cc8df101fa045c1ba8d6b008e08bcabf40fdaaea37c430a839906965b4455f40479be2185431996b910c60e6431c83751ad608bc11683f91f12107431b80fd10be13d4023844d0e521f3c884926929ce28348fd4f798e7a3de45288f79074639948f2959d2a7956b6a80900cab3b1cf47bc8d0b0c4201c48f294e707463994b5c88630aba557c189959d28ea217c934966923f556767bc873d1a1618848f2863d1d51557e54e8b8a9ef3557c7bc45b197d21e1c2d84a8dab5a2a3404888632b39557e310820aa64f008c2249326a5f302ec8af420b8e7a24c41054a1790c2300a105d1e50416218c81e92f9142e2eb297cc20b10c6479481e8bab25f2389c5bd52f98416218c5d589cf16f9205e4318bf08417479440b95750415205e80e8817264a216c97c947597c616145e952f9a1523aa4a9988350b0a162458a8ad51752468c785904d0706296433d867d12a2457a105d1e500e20e9473288bb150a407497c8add163a2eb45a48bc116fe30245e98bff18aa2e5c1e383830626082c4b1897d07620ecc21996931b0e0b1c0a8420b96fe2e5c1898bad07062c7456e8a97116225444e389890b5256e4a1f908f273a1b5c059820b114e03d446d48bb950a2fbc5f2964d179e2ef445d91a2a3cb1cf48f253a196ea4e845c54147895e51d404d8146a5f71f3c701501da03a5992895cb992b7a2e8a817d02f171540e65f98bfd0f0e2fda6f6cbcd08c2304a0a3c7f3056101c6038873d074a481a038c73d00e200840a383992b1637b484293fd225612ac22484a9045e0144381966303621f1a6f6d03900e2204c97d414780e237b425580711bda11240a34f79874a49ca6f6c73d2cb23de46f64147a072224439e807100423c3438187c7102603949fe8231012e04440a35325ad822f42031c5bd00c60d2281cc73d08513e3e80e903880e31cf403884288bff55842ff4deda64a59620a3c3a52aea55c4ae140718e7a54ec0388147027e03f20a3c071012e0264445936b0e7a54ec4f991d50f8e01d438184790a3a12bc82b872f046237b40a3886480e34dac39e89f323aa176403887c700ea1c0c23c959b1f1e4e3e04d83028bb359643f9961c80e31cf4a9d936b074a037c038888b13e61cf48ea8d4b06924cac0b4941b011a12bc2ec809b0a9618dc18188650f4a3e3a9c6c68d271d4dae39e8930a5f71cf438187f50fe64b5c8ea844908de11cc00e872f00a201d411883990363040c0d880e50251051e08481471ad6032caaf80df0a4e01d27bccf7910264b5a899c7571a151a4e1858692a1d32774b3a938c9d13218c5d5487992fa254480890e91d11106e20d8a508d270f048998e488837565c44696d50c0e1d443ad88470e8a21e40838fd7113a32b42a68af30a124bec3498ed7083609741bb487990f2198c97e8f6b01ce01d4294806910b24daab6ed69111094daeb1396d690f3181c43c85df0ce621649b556dbad2a2ed45b68e4d170d5b6631c92fc90f301cc9668878adaf2214892cbab08062df243cc87925f932b6303912519595b563ab888b21c556663109598a7b71e4c9ed56d383fa01d2b68c023039a5142666c22719995b3e0f08791250d5b36246849118a5137626e8050a2634c84370879e9a670f5c6994e7d8e8a213a43ed2f301d221f400984770b7d37f63a2958a9973045c8f88cb9157d265e6fe85a88b632dec5c994991751133e267847f095e16c497b45038a96140a24dc1a10d29003647089970b0a44c42e78e7d001a126ab65c6d31d1d5b263a99226ad8b2ff45fa8bf309722fe2b61d6c12d72169ab60c58517c15ade01181ed240e0bf400d96b709463bdab5fcbfd217621bab5dcd4d232d5ae685d8bfcad6f011408896b583da087c13555b59f4e089c75f4f2b9b3a1fec6aa86d51e5639747c395b498db02dc0ae8c6cad6711ec57956afaac220a226fc0eb074a1884a18813285ab151c381809b05aa137c41245478e06151c41784df89be431ab54c17317294e561eb84031b421a949ca8a5ea48b223c92256a790b63092b52c73b28555a8e5d485ef174d58deb1b8bdcad3b4b1c7d68a59169e2d2c5a08edf256914b65ef87370e86559caec8c130a5a2f32090c01d0241347e86d89b91a3d05ee39d92d682a305ec0a8568d944e2042516c01d0032006c51653718f2e4dc28e1d1c31bd15a1e0d78436acff2f642f78be8acdf0c3c0f3833cacdb580c5ac56698daa4bfab31c01d2b213a563a28e94ac6b2e9c5d68bb3171a2ebc36a9634acc31eec41455b79aaa25848fd95b6acb31cd4394531f97622f149cf8b4c84b7) (ReplayFast.packedGroup 6 0xaa452688bf0a4228d40218cf914760e1420189e9162e115c51689ef02421e9c4f887cf1ede223c32880e110fe209c1df811a93e328ec00e801b00323c2c9c849efacb628ea4f4ca3b0806007400d8019137a009442c8ffd145926f600d801d003201244dc87411e461cb22ecc2a704d114862908a3b003a006c00c90db1372389c44387b51471148633986771f1628fa210c5790eb213c2154c04319f201ac41d412790b228b2021ca3b0036006400e8043004a436c4dc8127080601b4442412794720de40368e5e8087006c00e80190092010c0938a1f0a421d544de861d09de27a4acf82a910be2a32154c01d0036006402190db0b6629d2093c01d003600644de81271c4a0aa44a689ee855326f43108019003600744f88a3f0092049c71285d9162e124c3a482a9241628ec201820f0842513c73589ed1416255c80391f7188211f489f4421841e0e0c249806b003a006c00c89d112ee00e441888330dbe1b6c36e8e7b145a254c4aa87a51ace281c4d987050e3a174c9ce81d522da1082093c9bd14760aa4905801d003600643108a89147e28dc4488126946f26f43108db1162e1b4c00c801b003a26f43108a89147e36c458b84930552482c51d84032b2e38ac8eb91f7041e39ac647900693e3181c54449bd8036007400c804919921cf481345218c462baa154c39f055101ae00e801b003218bc035839f25bd01ae00c801b003a17a45448a3f241628ec0358127939e28d2035d20b0c5e049c1d291f706160e9c8eb837b1476100c00c801b003a17a4290812113a225dc01c88911b622c5ca83820f06be2544352806a824f28ec9058521024218bc09385e9003a006c00c804321b649cc098812f01d2395c0b58a37036e34f442c95068a43006400d801d0bd218bc5448a3f0a42287c4de89f10be228d44468f3914760aa49058e57824e17a400e801b0032274402189770072436c09780e9019a28f48fb42a9803a006c1544a3d88060df41858d3293e326f48dc862e937b007400d8019137a4eec51b49bd937a18bc00c801b003a28ec1d391d7074a47dc1bd880300920f5c51e8b172c3a27c49778adb83c23a4a51ec1270c5e148450f8019003600742f48a89147e17c451a884d10061c34a8186fb1edd26f62908a1f0bd2007400d8019151228fc2f88a350c5e211c00d801d003254ec58b8a3b1e66596c905458188060f5ca9845219006049c31785e90036007400c8049008628f42c0884709de1484ac3847b2a7626f22c0c5e90c5e41ac58b87d90b02597451d4a3d900618bc0938abb14d24eec4de41278c5e17a400d801d0032010c51e8adb147e17b450f8e57024e55d46644e578036006400e8043009217a43178a3d15b628fc2f58a350bda287c575802506f60e7c1d283a71476482c8fb91d706160bcc72b874f0e8627c458b81e1041e1b4c125891d1b3a368c7574e578c5e006c00e8019147a2b6c51f839f074e010c02485e90bda287c77b9109199305cc7b74aeb8eaa4b8a56dc01d0bd2006400d8a888c5f006c00c801d0bd22a2467c801b0032007451f8aeb0bde28f456d862f23ed2b6e6348f6e8c5f18bc9058a3b19f228fc00d801d003217bc51e8aeb199217a402190db061620f452688bf15b604ac0d392a31e72100ca454adb819a3a6cad493928c5f28ec67c8a3f0036007400c85ef147a2bac56d8cc90c5e009472b839b072e475c8fb883d148636746d195b913e2078478394d72b4721845164e5799f228fc00d801d003217bc51e8cc90bd2010c86d89b9026204bc1bb81a701d20fe48fb883d149a22fc219948b272533262f4801b003a0064024804321b60dec51d838b23ee178c0978a3f01d25772317ccf90bd2006c00e80190092436c31785e32b7918bead18cf91992007400d8019143e17f451a8adb0bd2395c3174cc999f217a400d801d0032012402190db09e215e451a8aeb0bf2332451e55bd8036007400c804900862b6c57585790e7e13c2adcd1ff1edd568e0708f6eab3b1ce4396557f8b161b844c35379a6f228b2ab8c3791471520e1d18234a8d721846105463874e503e98d88530eae22626cbc60b1b2d500e309804f0742041408096b7009138e61c291548563518c71c82b08bff04140808eb3008914962ff95610fea1492a00c5dd03423a629b5d5631d3206842f15323846a0e6410552e58c0e0e9426f80e9025e4c8c09951a3874a3b5c86081952ae136165e8846117fa5ae46c28a2a8a6f14dc8195109a10a412ea07872e9ef3349c8cf810529053dde7e484ab044e1cec80a9641280654ec7cf940128d53be677c8eba9e7b0e7480046fb8df62062337c62109be1ef48b193b30a4e19ba749d28725c9399630c92c89c7315ec039830298670e9411a4ab380de19ba11ad36b046922ee1e29620846b1cf403891e5008e49cc7328aff15663a4c71c82351d2639948f28ab32a021cf4038804724e62bfc71c85e9063e55d4a74867d0cf619dc6198b1515aa2ea48d18b931176118452c8a5307fa0f1c41a85891162257c78583b3076216b40a982c7209538e62f48c0917a638e452c88b112622f8c74e957518a93a4e559873d23ca218c498903c95672bfc39e8ab31d2624c45e74ea990c22e42749c73d23ca011c7328aff15663a4c75488b114b221ac79e893123453cf60388e651ef13b0e4308be89d53)) (q (ReplayFast.packedGroup 6 0xf6498950998ea22942845c17317a1321e5dc8ba72c2e2eb22a3c54710b6321c5e8488b89264bac6ff454790b642643aa8bbf10b6222c2a3885d289e3b1c830888b1f1f189c71545479116422c89d908b1f1e216c84c873d0eae151c4458bf317c22d1c5fa8b6308c20784678898513ea2fc481e8d4d2815422e42d90990e7a1d5c2a38bf3168e2df45fa8bab16c60c2c107908a9f1f216c84c87550e7a1d5c2a3888b106a321c9928b4717e62efc5fa8f8f16fa083c7638bab16c6422e1c194c71cf53e3e42d8c87264a222c89d4c87911641d484c87550eae01442a38f8f15be321a7c7c88b1d8e321e42d854717e6426439e885b17ea42643ab908b248e321c59f8b75041e0dfc7c7911590ba2e32643d08b248e216c5be90990eae4454185885b21321d5c2018c86a117216c5b190990eae1cf43aa908b2992254c5038d67129e36743698b3f16ea083c73581e106fe51e412754c9929e368c84c87570e7a1d5484594c916762ad442e8b72a993216c84c8757168e531e4a98a071ace253c6ce86d3041e39ac0f094bd28f312ec678508b96ba2d045d28b77178a3834845509991162134427885d10b6189c1d2909928f1523e36a8bf2a8f3071c5ca544f97560ff45ca529b97fe36045f251a9969e2d04a8d8b448197032c0484109a3522d9a022c1090089151e3a4888b109a4a6c2a387490f6e1c14445884f04bf097c16a529b8a8e1d243db8705055a1c0c44586192536213c12f81ff297e008ca6445478f6e1d24445884d0c4e151a16ac54705aa1c12911c6110e86129c91185511b614dae9b58b58a6672ebc5cc94c32b5e0f1c99947b98e961ee2a01cb4f0f0e2d2a6dac83b1b6a382a9ddc98113ea26dc65983310b51071636f8987038a1c6a9c9cb51167a3fb45a7539197922f1ca4b8ffca097412c394537981862d8a9b5c86316c54bbe33b8b60a3e703948f9510f8046443a971c47300e94b7e0b98bfc85ab0b54951c2ad06054a6e51687b711161d2442691d50aee151c16a83028cc3039494d4577911e1984a5f887f0aee004a94dc3970691037e06f8090a4fb2524a5f5279899a531a89cd0cf22724424ac684a92b3549ce1d286271a95492eb698346a1371e9484d520b8e8a29428ebc54d034200628dcc2270e8256228cec3951d7e51f289fc39b291d436e30c8cbca17f24d47ac505d8c3a5012814c85310a21d5444c43ffa02a1cbca28959b07fd37867ed8339002e0cf418883d52605006e1cf90c1116e378400d5027911a26127c5c19503260de222cc8a308b231e2643cc87168d3dbe31083a501d204ba7b4c86320793d3e5e48bcd178612e45e24f3997f236166c28bf29e0b0fe4a904eaf87f23e9a755d60506922afc0f883f48acf0e649988097033e159a744c7ed0816221272fcb7f201a2e5a635c85f02721df22ecc1eb0bb231aa171c4a108da13a2141c01904560a0c3fc82e29caf08ac814872a9c4b12ac6eac5df0d1636c62f194010bbd34eea0694789a3f1a342f08cf983261b2266fc0eb0cbe16e2664d36b0bbd080615a8200993f558c74c4c8fa2d22a6a58bd4ad15411ffe39590150ffd2c4e0d18f68812b1f4c611409397e62fdc7668bf88123024404a809300312bae5218d5510d62ff23d4c7f100e61ea4414851b10c21df45919152951b089c3a091529513185442b4a758c4e32fa3fac7f50fe6006251fc4a5204528ee6aa8c5111c231e4511879b1e421fbc4358a398a2237a2080c9210bbe178408081051d66523251bcd3b211d1086312804f084128d63a59404945b1edc70d4a1fa4f22ee24f8c0e90c364a8a4f7ce89171927b624f940293a3013c7a181071d56065c7a749bdac823ddc1138fc9193e067c1ba49b9820a337a4bbc39d0ea256d2421c03d007e3cb456047b591060b34443425d8ea63752035c3a514d100e63069586804b2eac93e8b46803b0e641a4401b926218548d188b7020e097426e85e4803300644dc801b003a436c0128b17147601ac01c441f8f1e0f7443643878c8a046e3c6886a80d71f3c58940439902221201cc11b1109009600e801b0032436c4dc802514721ed400e80190036115c9bc4025808633e401291d714760e3c0358843148231945248a070036007400c89d10072083c20183651cf620cc18b8e270242221438d85cd03161fb482e42a9870e083c04f4127841e04866f287eb0a761c72036c833061e0c444538e6d11b61fb438b40499482319410783871492281c38b883306c60d7c0c486dd0e3a492c6a68d671e0a03cc7378c71253642fa012ca3b003a006c00c90db1372046c00d801d00322214024806d0049012600e801b003200e44bb89d1008633e451d82a91b2a012479c85210242049c20f452187161a92093c23b1a3d04860218cf91476012479c8885137a2c5c3f682a91b0e293445f8a4312c2148400e801b0032274401c812724160e1409089ed06260f1c21989e982a20eca090c1212b45049e0248f390552365451d801d003600644e889770072436c4dc837706f60e5435291f68243049c7fe8457024226f458b41279476007400d801921b626e408dc3f9080655c2024d0db003a006c4dc8019023628e43da801b003200740938025147601244dc8f231ffa28b43998b170fb23c2c8ce41279476007400d8019024e0ff49c84127937a2c5c22b81268237) (ReplayFast.packedGroup 6 0x12de5a8928f015a13745b684b71e66303c0f08bb50712007c5fc8bb507ae05cc40c80690efe3a4a25bd28f10ce0e7c00f8bf9096e05ca26ec3a50c52007c6f880c797f2031c0b94267820e0e7c622942509ba0e4200fc26717d6324c00f875f184a223460285f10bd62f24a0b8ddc8ebf27041338beb003e2f6c2f68bc91bba0c7c3af89510e86324c43388991e665a54b6d8eab8b8a221a6eed57516d9270664988671132007c2f485b11382014495f8b6d074a22e435f93b2938316c4aba929a803f007c649889904ce007ca7d885d23f22ed200fc01f116226dc649826717d61a64313888d184a3aac5ed953f1afe1d7c939931716a24f344588a59176a303c8c08dd1138222fc5968aed154e2e7ca3383fd078e413432286811c8231e446b890305ce06bc21a475f976a29645b68c5917f237743af4eaba9ae523200fd0a316da535c8518b6d2aea0e94a888627272e01449398c0f192622345e4826717b654fc23085a9019a2fe4099812f10c606d40d98eab0222007c55f55119926487444c550397f2216cb4754d78f7a2fe2a64c083010a1fba6eecc9310c6160c1d390010c4e3772a46c5b1253550961b98131025e52b407381b6a82f2f6c95fc5b1063e4a6a851c267176a324c8518c25111a53ec5fc886323f341345cf50a3863e324c433889917f2189c43182250b05324e1338beb165a2a9c8518351073e41d49e891bb17b6303c5e48461243a30948fc8b6d011e2614602408f8bda19dc31e808f1a1a22c44f18a59110e1ed4869886f192625ba8fcd21d184a428c1cf93d1181e46ec5e4907517b611841338beb0bda2bb45538dad0c4e3014b4794fb011e34344588bf913c629647cb886323f22e7a851c2672146303ca0b837b074e0e945538aed165a2e1ca128bb516da0c2c5a881e1141e4afc6125417a51e099c5c38bb517d6505c31389cf1809505e1338b872146303ca128bb5165a2bb45538e2b10ae2db43a2830b06fa2d44a05c1e1141d44e639b905f2147335c9eb8737212e1884214913921460ffa770c3d706163b82133d21d04cd4b961d2861527664b9435f88b884cf502c4988737184a185498b8b5115de2e1c5da942507062fe44318b9f06260f1c8c38d5504cd502e905929aa79b218c5fc52bf90ba160a507c6a507ae283a94dcbf910c6160a911c02309564422577c39f0c2a3d0c622929b15de488a94dc615188a12b47a181a31ef94056aa090152ac60dbca3d5223a91a17747cf519b83465502899c7431b7543a630a93d52167217c650504f82e62fe2814c86301853d3e6508760964b03a498544b78c3a40a222fc0d10c3232841d1c757197906ee6508757231a034442d95950fc62a7c5928ae50376300430c8e65112203349bb885717622e0c1d18a3d27f106ee8c6950b10b656543c387e319421d5c0688bb108be2f9c3038f4f10a64fe41bd839d18b22e0cb488d550375117e8c680d1279a54448c687e310b619dcaca950b0f0e1fa43f380d10be2413c3de93f905720f5c62c88871cfe2974203845f096e279c6db81ab0d5d413e33b8787209e1ef45b4504f98b2221c52c83f92d22271c1ce904e9eff32843ab8a7d01a13d3e303913299434634068885b0f8a3dfc3ad806910b6206479495671942488c74892fd0c7221ac52c8a5b140a3c54ab396271e9e42cc48a8c1721c73efc8cd8b369eff216c0689567231a4afc1bd83a3073a4b9c673830b1efe399440c8a51019a1144748929b10c643a27bfc85b231a03448718f7ea57f216c068918d257e3ca487192231d21328642d8f292ace32827bfc85b1efd4afe068861910a54a6eab38f651842304c6129595183639e47a085c92475438e44c90e2a44719dca0b4ca19826216c9118ca12a01488e95f8c249943216c6128c1b2b2a30842c88673245647442448dcf1e82280c50288d91452328440485631955466e339848923a146362d880d09ba7414437c4a898fea1cb22edc40316b516c63108225874e4e5a068c173074e2adc0b98745231a03446e085b081a3089406845b18bb605cc3a280192ac605cc3a283a710c6176c00c8a851512520c42d8921202a152c2d88205233516c680e96250b624a6a542c3a71ba5176e1d381731ba605cc7ae918d074e1d14431885b1512520c2ed8099150a1cac3948205091212bc2269223233704d431b86391eda40749f3929b20221b54a8091fb23361e1c52c90a928ea58d44a8900725dd488e80e96252b6e2714a8f85b1a02236042d89500a31b05cc43187cf1bfa380a7aec615020a3d726e9c627272d2a26431885b11322a246e94dbba44636ea6e9ca671ba6559c8c686d5183a49a45ec93a72a714636a6b94c92816540c8c6918318ba2e5aa83c623197d540e5de8be517c62fa4b5e8beaa99353245c2540ba8162e42a6bd65329920c4c5c88b97173e2e64b5e8b8ea9932e045bc8b8716fe5af45bb5479873a4e5aa05cb792a4631721f7c4ab0e510d0e0b882b306860fba71dc3a71cf9270e3868b5b234e3352242c4851385212e20182f306fe0c2c2e083d726264d1ca05884b1b0e22144be81d5007e1f3c6f1894512a238ec9598337270a457c0698bd4a72b0c2c1c49394a8170c2c2019460a6270e2462d83d72d9e296257dcafb17712b6e8a191a507ae2b6a975c97b21292b0e5b6966d16722b0c5b352478f32))) (q (q (ReplayFast.packedGroup 6 0x29fc5828ac5173236bc4468ba30c8e191486f934d1da6322478a953929c631e43f08f9318a13b4e52d918129a536be5cb8f8f0ffb1f543fe8743171e1cdc5cc84610e7a2e7c3a28b3d16b22e349898ba31ce621645ce47fd972e189c5ac87d52b0e2e8c799901d1b5e1ff2131c4a704c536be1028f230e551f563ea96a898f7122438e47b38c2a1eca3eac7d518f648cc6d791a31da64ddc8328b94a6ef1bfc7994ed3a46620645ca4daf97361f549198619197a2e7c6d787d9111a2e8c5c69571167a0bcc5ce94a3161601ac5148ed32a6d36be91987d50c3236bc4264cbd8e9232f2919d23318f6548444c9074a46718843ea874927be31ee5cd8b7318f648ca6d7c6fb172931ee63d8b590faa01acab88c7b02222d6263dc54717462e6cab88b3d16e6083c3fecb7314fe2c145628b8d203a27023eac60126ee2e5c69e9377172e2cf43ea8b9b17325aa463d8b731b5e2e4c300854717461b4c5c784931cd6280c6ce8b951032114442f87fd17391f563009377172e2244b548c7b0faa40429bbcdaf172619dc8088c7bad52188463d4ec994b2460433b92631f26235a63dc6010a8e4ddc4489593172a18045cd96a91b5e2e4c9bb8891172e151c5d187bd171a2e649fa823b14fe2c145628b592b5653148a783890f3631ec4a292af1d920cf263dc67714b23fac8db8f930f6a31ea9bbc547171a2e8c5cc8dad26ee2d6459e914f0f0e56665ce885f172936be6d78b94ab272cf47a0c39d281d36beb548607173218042a38ba31736217c5ce87230f0e36bc97e84511e8212242ef86731f7d36be3c386d30c7221ac4418a590ce628146d791d08c032e6c3009530ab131d443825571972a0e9c5cd8a7f160a2b140b9955b0c422d645c6885b1746503c69e8e650c02033479e8a3d16e5556e3de81729a3b076ca05855e93fb17b44fe8d1d1d3941fe7c3907eaa8717bc5c9553b844e0de2450c4ad0bbd1e5629f82c111ad03c62fb84610f2a0bc40788a27114154e63ca81df229554c65d1952190b62e52a8fc859174532a645b928d044632a2a8dc68d020a365a21fd37514863554322843f1a5154466e883871c8216bc9bd88848fab2e5433987d4a17f056c85f54d79e42556aa69d4931f2631ea93dc79507a6078c93d4f93880e3e4aa49c7e1080a221210ec6730bba0872a46c6730cee3f5c5c941ada54e06b2a33c67d254e1ab2a12c39b0c262742a0bc31101a60ce2a05c831106a41da9e6d1990de61bc40ed845892cf2c6c4b39126a65b1814a025323894e182c6ea52e5808a04fe09f80caa57f186c2dc858f01b93b4e5148a051da639e47dec4891f794916896932c90f30d4443c47b395de1eca4e0c37d13813d3e4338f4ea2630014898522f8b225b0a90ec3511c0547ee1859592a3f3219c8fd4c6d805631b21f9c86707e536d62fe8db48d270df43494ef98c7a3be2105d48304151f4636a87d09c1717f47054c31a92630c20a6c65d2489038ea4193228123038c048413f827e02420a2c14501210436086809081bb037404840db81b60242058c0b101210086010814ca1f3069c36449a181ce197c4d04c47809e311a37ec85f0f4a1bf48f190f90ea2007c7998f5ea3c7426437e51a3929a1bf287ccbf121732fe45fa8fd317c1428e5b18ae317291bf642f86fd16c6217c3d28ae320bb21845ca504fa2922212803c01f1ebf2df47af8fcf99aa2eaa2edc5db16ad3f1e06680ef025d3dbe3a7905c909307d40e946cd8d92212436646fd90c21eb442f87a51ede1bf47b7884f1132189c4294f6f87322fd45fc90f917293d7e3ec8bf49e9f15749638fc7174d3b8644c8cd68287050c0484eb78b0a17bc6bf4d378c8a293445f8d95288e235c8c88f70992711bcad34a878c1634da4ddc8350bf2169a2cbc83110d6165c37845318d3253ea063c5f30f6a14c200fc01f018e413a3d9c107073e01444dd91a32a85031e063801f182e2cb45768aa70c42324c5c394d716da2a1c5da837d17f22b7cb4a8eb700d2462c6078f4f0da629cc3d98edf0d4a309275bc62119262e1c00f8c1729ae2db45da8bf91d6e5a541be8b2d15da2a9c90e8c251132270442b820f074e2d4275bcb2d15da2a9c96480cd147a5a9a56fc0e70cb216e2543c6210b6a16ec0668639150e3adc6124a87a9ae2db46498b8729a62ed2088c0e9074a014426f811103262b7c23e8f49150e0d2a0c9d2e51d8d04467b783a50c4222e40c9959922c60442649cc930c4241d4770881917f13b8644c8eb78a122fe2649c621073e214c00f8c9323162fe2656c0e92c09324e90e8c0f003e031c6568beb08a22f2460b8c932ace589c8f14cad820e32b26eec62110a5324e42f8bf892e70c2c369837f2171092e107891d129e280c1259385208204844b940c7803e031c6498b8728be413a649cbf9018e3f3c9478867176a18a400f8b2d15da2a9c0b9889918d24b245b680cd147929a61c18ee0896f1b4c107838310de296452f8edf140a22fc5278eb71b9210cc218853d035648ba063cb51003e305c25b8b87041e2ed41c1928f165a2bb45539695018e27045b683a514d2413a4e0cf5f200d031e25b9695251e2d4400f8b87176a2cb45768aa7181e13745b683a5018e2a9c5768b2d176a4a3c5a884b7170e5a54607886709ba2db400f862910ae22645fc8c6902e513761c1830b2815) (ReplayFast.packedGroup 6 0x3dc2c5837311de0e5c47388a32346036477f5593a00a1cfcac984a50942568aad5c8672b4f022ca8795a5a1a6011aad1c1031d66595aac9c103200a1fd4811419fa00a1dfc1cd819eaae34024802419f844e50dc39f8fa71a9e067c00c87f505a60bfcad284d9105154e64428bf310c6530aa9bd5390f0e2ba45948c152a6e2e72a9ccae11642302c5cc95379d1222b2a90c6910d1e0062a87d50f26c1547e60587871829543e802950f299e501aa87c699291a4134b1c54e3873208d26b2c83910ce543ca7183a71ac9543e433839f1ac9538ea0188672b66302c81794e3041e0e948d18baf10ce40bc5908a9b15c218d44e0523390ce48caa71c8672b663596919900515fe18846b28ddd11221d5ca85808b2a1e1c641338be4a9a705cc071886301a251b60e38046a1a7218c81c4da990c6219c81c45ff873606b2247c4ab095a17fa0d6c1071a9d02162fa948d011620fc5258d9513ce597c7cb90d3010a455ca69408ba8da2ffa042c867291a17d441f8a431aaa21a4a2285190c72292c4f3965f1482220c6a68a491c22368c32194d3010a36943f38d7f1b52123c5518c0d0b1a17543ce88cf11661304478890508a21bbc0d680f725d2022c8d154d38bea20fc44187b5110e3654802880329523e4c0c48f9d175e1e1c3ce8aa32d5552a6a518c0d0f3a4bb2a51c78f0f0e1f22a46c5c10cee53a4a36c787180550263c3879d1652535c60a4ed98d023b62a03cbe90f0e2f929efcbd90f0e2f529bbcbc70f0e2f0a99cc0e1207113b627693a4a5e70decab392f316aa2ee41c78383071256cc8178b71046a3f14028930525bd4bce1bd956728064bcc5d7838f07060e24ad9902f234608d47e28051260a48ca979d40306f6559c3c38bb3071e0e0c1c495b3205e468c11a8fc500a24bcc5ec930581d2188483a84df11224c2a979c591246705cc81c51a3a9522d9a86fca591b2a20fc5fd50a18bde30fa842d03f27fa58a2450c60311412c1e35586ad0a262c1a485cde50fd6242a835c74701c13cd602f85190a224f3488b8f34a03711842fd8831192e38dc0f081e303b643bc4618e410a2651b2765c73b01c13ad641d8d5706393ab63078c449adf0e04185938499e71fac6794a2b880614824f2c04717420e145c647d58dda4ce225dd35b0b4a46cc98241938312221a023c7d503262dccb09819316e61f545778b8f14d22e7c25d8b91008e1f545c985ed14562e5c33b8eb513ca22c44e38f85245211842448b9910e24212515c4bb17222e3c5c985ed032654cc5b98a69173e011c3ea8d6f111a2e8c5158b990e6e3cca6b7c193130a2dca0c9cb8d080629a40c949e392b2278a6a8c6272b0d32fe2fb8eca94d3011c3ea8a7f160a2b142a38ba3197e2e34534807116b235449ea9395167929a63ea8a6918662d62534c7d51aa22e645c68cbf0a8e2e8c0238a69044a2cf26a8ccbf0faa1cf49ef8b72997f17a42a38ba30faa12ec5c880470e1a2c143138615172e2e4ca998b8d197e29645298a5d1162271c4f38d811afe19dc2028d50997f151c5d180470faa30cca8447fd8c3232fa25dc7fd0faa16c43108d6f073e41d457f8d4b16b22e645cf8b3d171a3ab444684ba9d5b4c4c5d14d6f8faa16c459e87fd16b22dcc0238a7f160a2b145c68d6f272a2e8a6b7c547171a2dcc20188592bc91ff63ea87fd145f16c44f5d57502211ff63ea848587322aec2d8862120ea03a465692f300a204bc15984df1172040c03a81b7111a55aa023c0470ffa2e4430c89eb090a1f546f88737173232fc5cf9479167a2e3431c85b508a2437a242c7d50ffa2e44023861913d651e459e8a2f0faa1ff45c880470c3227aca3c8cbf173e223466b8859090928be3fe8b91008e1f5430c8cbf173e08ec5ca885f173a1f4ca5149eb8faa1ff45c880470c32407465f8193973e3ff4acc40478ffa2e4431089eb16e6064c5cf854717461ff45c887d5008e2d6431c8a7f160a2b142dc80cd147a2e324f5c7fd172218843ea8193173e1cf49ef4193972e27ac0c986412a6127ae321953090f318748354193971a1ff45c88193171e200c30e87d50e862134a908898897721648504193972e1ff45c887d5096a158c80d84bb0b62188402889eb145e37ac2f891a317262bbc0c98b731eda4eac43c4a2f8faa12d4a038563167a37a43bf87e10f9e29fc5828ac51b5e31445cc8c790e6e352c78f8705051e0e940e681fe93d712d45cb88030faa1ff45c885b10976501c3e98b9d167a0bcc4f588bf1d5a48ca25dd01b172e158c4018a7f160a2b145148a2f14623b7c6f18945138e279c45f91a31bd635bc25a8b970ffa2e443ea85b10c422cf40289233073e2bbca468d4b17261abc5cc81a7117204cc0988b592b560334077838904a64ebc25d85d4a4671f543fe8b910b622cf45b9901d02220e0c5ac95e5268e547a8d1c4b5172e1ff45c887d50d4e17c42d88b93167a0144577819305e62dcc80e93ab086d406e5cb87df0cf650245b987d515de4d345c947fd8b221ff434c855daa4215726f5c67d203536be2b18d6f1bd620443f088d727b51ff63ea87fd2aea1f545cb87fd1b5e49cc5cc4daf8faa1ff45cb8daf0c1a4c5c59e8b8d171e47945cf846121bf39ccacc4daf8faa2e5c3fe8daf1da7189c98b4daf971e1f545cb87fd24e62cf45c98b8d0faa2e5c3fe91e5173e)) (q (ReplayFast.packedGroup 6 0xcd419b891902be3682488c30b03c225cc12548a181ba04ba1acc359130d1c963c78fbf08ae471c59b45cf80023d942658763199611a4a5494090fca3032265c0012a3d09060009232810b218c023400190ce0004ad995a5200a219c00095b3010a29d4045408590ce401400095b32a1e30cc8d14001ac72219c000902f070a18d40428ea72851067e12091a2824b0bdc21b4085800218d42348d87010a01dc03c94a8810b000431a963910ce40bc1c28085187e049452688bf1e9902160008635110a1f3cb1c8867205e389c6c3808501160e142349005033e52a47c992a70316501c81c91fb233e468c9bb85fb23924f7a0cfc0010c6a22143e7963910ce40bc7138673010a022c6659005057601fc3f482cb1382468c0cf9377233e501c2f793df048331a481c419f810a022c41c84b5033e17d4abb862f1142501a092c4692c7202146658c791206219c000902f0c6a22141c28c3f149a22fc092808305825a1a092c867000240bcb1c8c3f149a22fc5208c651492384471386730c6a361c042808b070a1c346658469200a200ca548f93254e062c9c29407086e4f7418b8315024a315c9bb4125807e390463c891118e226b410c917f0482132421d84ca810b36a44338001205e58e40928699070a0212092d0050be617e42fe8125280e4f7c9bb836993721fd20cfc5e90bea501c346909c82934bcc41e4125a00a17cc2fe9407233e4dda042c867000240bc0a283130812022c386883f148629046aa8c65268a361c4438469200a200c33e94a900a649ac0928084828f218c0a2cb9d024b1e1c5cc408595d2341a000c125280e219c00084692c72067ca0192f3028a56cc41e8085149a1a6445f8f93028e468c0a4807905ce101421b8ea7110a0bb43f48aa318f90526042883d14820da47c98469029252a41ed8ee486d3219c1b4903888d31e6c3c68c0c829320f45208f931486355404288670a3240e41b494a91ba205221b4ceb7029331a49ef4147907a29047c98d4d149238446b38a431b46355404286990bea36849598519028e10140a48eb7273a32ec41a95a918ea3ee20a4c83d148635546d085191492359c95992b707ae293445f8e11200a200c46b94a9131626ac02c8dd11dd6056c8bf81e10872091c2344147948635546d085191b2a219c75383071b0e22143f494a8828b067c0a28001200a538c39e814724aa00646d48a690292071a0a3d0050e7a0514394900529c61cf40cf812510ce000425a84a9028e22440e395a4833f0514ab8412586d2067c0878379044e500c092900510ce173c087837306f6219cad9883d148635549d291a32c720f5c64090d32255067e1b48725033d04961b4819f024a1c96552810706f10496087900510ce04942e7d4e3271a569c8d1412590ce434c43395b306d2043c1bc822728060dcc1bd883d1b0e05e452688bf14863554b1c96291d4e21a428c812486d3067c2568145200a219c1fc9639147e006420b83690e7a1d0439295b328064bcc2e7883d05ce290c5268d55117e4214434843086d3067c43384ad147e006420b81a3028a000425a90051512089c946808b05620da444b4a89828a1caa51fc3f9028a0aec11784150e56173e80288670e82173c39e95b28b9f219c9799639028a20f45218a4d1d4e355445f90851b0e21a428c94f529510da6a718a692a1e468a157c68b0d1a00620cfc107028a179c43392012a4240e20a2c19f200a0514a7195ab2345067e80281450fea00044488149073a39f20a4c4b500a2040c313839f036604c20a2c867200a1fd43e795390f0e22141fc903910c62e740a28227227d05161fc940319023ae48d14001a00a4ddc00081238fe628fa000d3772b26067c802873f0002128474c812329c603dc0e38047082e0e7c1b9412390ce4014250873f0e521f3c74c917d280e067c97995b30e32022c2bc8625024613a417184511ea64f7c6948639029240e2091c867200a1cfc8be9407033e4bcc2bc862505c64f7c0a2937480034ddc0008122828b05e48be940710ce067c979940314863554b14851910d2293445f963910ce44ac82683fd0cfe3a9c092c43105ce52a2091d0050e7e3a1c0cf812301b60e5c55f4123a00a564c091873f1d0e45f4a038867033e4bcc8d1812506e60de41cf822f2b6600640a285790c4a06cc6c788672ae618e4364868920710516b1c8867011638d45218d5523f240e406e828b019504968be940707f2466c6c0808a8247048c997837282471cfc74382af06f208bc00c81450196049409180dd1ded0abe1b48417151100069bb959322fa501c433819f25e6500c802873f0efe1224000857901ee56cc2e783972346466c7cf8379016208bc393801910520b9418182a7055e44640a283bca23358e41eb91bb0f0e44645ce51bbac720f5c6068ae115362c845cc94c326661e34352830d268e2514a30897b1fc255fc48c519b90ce401407b95b30c4a15e40cf873f0efe466c3fa93fb0031466eb1c91a307ae219c97981b303461b2431c8ee48b9f219c8028489000203dcad986250af2564c0cf92f30e7e0dcc1ba822d1542466c0d984170d9204b431c80db298a3b9207bc891073e46ea000d59322fa501c433819f25e6500cb09808b06a2219cad985f3107e290c5208d951b463534a468d81117a3e5c2ea85cf07f200f405f80010312) (q (ReplayFast.packedGroup 6 0x235c62881511fda240449483b3076a06bc02d81c888d32b8c5ad42679b3a3554378886b08a25b6211bc8910c32215a0cfc001033e2e0411b8b751f8a0e9c59d83a504cd08de0cf8b81000208dc1a2c3a7074a2dd459d8267a29e2b3a11bc19f17022e140008aff17062dd4133889116fe1f8c38c8b7b299e08da133c19f17022dd43108001136208de0888b3b229e2d5a0cfc621073e41d457f88531f8a22443ab8051260a08dc0cf8bb117662eb43f1871904ce2ea211bc62127f22d9438c826716c1067e310800118b22964502819f181a302c86b951c833f316452c8a050c42453c5a68267235101f65e18b41174a453c5ae400190ce401403e9377028e56cc0008edb205d000643381472b6600046b2878716522ba403e93772c72332c201819f234613748019402833f219c0a395b300fa4ddc31490050eaa37ba0a4c3a11649051e41c800110ce4ce403e9377200a11a404585790292293445f8a49140e290cb1c84cb00023d943bf8867033e500c97981471216173c20392a7110a10dc3e78344828f219cb1c90390c6a0ff40a3419f88d2022c11b819e8c6b11a404581492c72219c753823725e511a6265963902924ef45218d5508d2171c31790ab295118be2038fe2833f08ec26581491492281c0008f651216067c265963902924ef452688bf199611a4802880326fe3a9c7a68c79295224dc092d2a70249067e0cf823b0c5e468c0a496391492281c0008f650996242c9de807d26ee11a48028635080e0834a54808b11170f6c3218ee48c5f0524b1c8a49140e00047b284cb12161d8c9de8a4d117e290c6aa8d95199611a4802880307ae368495c8521080e52a446b805b217d067e0a48d952c72132c433839b074240bc31a91a31c9e0c1a0a4c07d26ee401443381490eb2067c9ef883b0bf2022c11b883c85fb127c251804f0bd227b4097813101b606cc0f682fd0c5d08de03e93772c724014433837b070a0e2c81791a3041b013cb5a85790c4a3fec279844901b6595c09741c58d1a3a5a0cfd63900fa4ddc8028867107a20ec1bd92f3071617a43ac91a31fbe013c07494312b964c2c0a2d40d289501f6b1c8867041a56cc0e281450bd217ec9ef807d107a50a411b902e80fb219c10695b3028a17ec9ef85fd011658e46658d95111601dc03e84070a42067a0a2c1c510ce0514000820d2b6658e42658f65199620ec5218a49149a36546868a07117e1d8c4458077080e4a9c442852108ae221ca8591a30cfa40e4045910718d253749ef843308c221a42d2488b899658e443393bd00023d945248a0719e61d8c5218d55038a170423494a900a60f6c6e8886f27be190c81c808b115a1a143018f431e6d07164338145096a000410695b32c72132c7b28ccb08d2501c77685f50926402c5218a4914824d948db8e11140e353427181c50596547459b8f931e06314405e89a7114613e422a88d485971c6c1658714828b00047b284cb10ce0834ad99639146605142f4883b1492281c3b18a431aaa332c2348cf311164ef44bf886f05460f6ca548077080e221c339911b251a022a4bfc867041a56cc51981450bd220ec5218d5510d225fc34c8609288925fe4338a33207225fc4454a3f880e53d2519c00110ce0834ad9963909963d9466590051006501c77685f50926162c2c68a491b2a384450384e30ec6385c38d82cb2a1633cc7c98ec91cda236c7d588c7009505160a2888bac72219c10695b3000240bca148a4d117e29046328a49140e0e1441a84cb1eca11a431a8cf31c9e4e149a28ea71e9a4bb20a2c88b10ce05149ef863d207225fe883808a828b222c43485c1046e36a40a2963910ce0834ad98001107a293445f8f65099629245038cf310020ff435194f52a6d222e433897f205e222c81c49ad872e3d2211bc867041a56cc25a963900020e2c8d18f43046e458a445c867041a56ccb1c89ad1dca0e2c44549adac720f5c445497f906a0004433820d2b6658e42658f65199650a41c28a43149229047728a0718ca0f6c3b18e4f12164e14a048c0c841b219c10690388483362c4374237a1ee3112106c20d280e0004802877f02e626b411b9005299e181c1334237800205cc106940712fe4bf4a19828f200a1dfc4d6808b2c72132c66584690c6a090411b8457110a29645748b290fda446a4bfc77f200a0834a03800102e626b404588672c72132c2e38607199611a4034885306f628cc81786350482115c442897d15d22ca43f68f4d12fd28ce00081730c0e1dfc0349005135a219c7a08df11373071c04249ad9a56262e0348818911728cc8d14241841a501c80294cf10ce18d48178a0512a2132c1069407000205cc3038f6528064bcc1078e6b1a360d92106c867041a40bc81c86352c7200040b9877f139e221c04589ad10321864034884c841b219c81c820d23460004aad420d841a219c7bf9038841b500c265888b041a00fc000886725e658e41eb898b199640146b2878703c22ca41209075112226b40458de51d9225144e38335106a37fa445c001063e132c2498f650e36280c6ce888b135a41d46b293df08c254624d6d005112252324c5c98b2009222e802888b131717c4045897391222612445c00110ce4bcca0184cb09263d9438d8a0b124a4adc18f95f5141226cc5018da31aaa58e41eb8ccb08d2222c8e988350b1a) (ReplayFast.packedGroup 6 0x2fa4019899f063e25fc07f499f80d237bc8d2499780d2450c3e9884518422ca45518ae92c4e1f3c9398f1f1e6646941028b852d3e2702425c7d313162d3c2c888451842589c034893115de46945c2884b2285262e4c590e910c9262e3e98be900664f546508bf6806716443e98845184201a42f486290c4e554c8c192690ac632fc01989e3228925fe431886492930f6492f484590b6219240acd9d1a1a265c37a406980d2216c5fb806910b6432a366c6212b3e037409541df87825182034c0690fa6007a034d6270e6e21948a295670f8a1b343a28c1d18422f1c5a787e10fbe01a4601898b2a46218c230804700722fa49d386450c8e2ecc7c0904d1ba61a040ef92ec80d32194b138737228a30843a286cd178e1f140348699129218e442288149293307465f8bd90f7a218c07f486597f21f4c5fb46fd96922ffc5d6931316c9137e1d2862109be2c92366c7432c4d1afe30c898b10a51ae61cc8e228d671cdc911466988c2403a331c7370e05196e22d86f48bbb1f4c6b945438bea31846ff452b8e8e267a27fc40520cd13761a581fd155a0d2226dc0d900164922245c49317490b6e16d92d5105110d686787070e0607344098f1e87d7198c1f5866303fa0d3433181fd0cce1f042d98708820b349c30984a70b361ce408285df0aa25222064c2210bb101f6612938b184100e630680391c560e94498807d2766458c07486bf0d66196c97a92cd23a101f601c89310c1a38ac44683a5003e01f437393d524e6136c0288173086a011c245911302321bf46ba80c903ea07f4b33807509fe380c3e787d9228e1df45a68b83078e09c483740c9803e00e4306807d27aa49cc0b98051086a011c24580c9077e2d1c5d58bf514ae2df2245c3a5020e35ac45b9535162d10d6939860d27aa38ac44683a5003e10d40838d74886b05cc43094eb0233589c5a38bab17ea0bcc5be8bf7161628047a8407d82322bbc03e801f10c644947fe834590c22fda08cc07d10c600e43068e2b02322fcc431801f060f12e45fa407d808e01f430680391c5622340b9801f022a2bea15cc355195104664468bfc822b0ff4967407d807224c4577860d1c56011c1d2807d16ea31745d5885f228501f6577901d0e8a01444468047003e170434c807d022a2e045bb8b3b27422c045608b8b16f20bcc2be879108c23b5452c8a5314be1f7c3f08edf12be22fc3788435106627a208ac38316962be455c8b552bde52648268f0b030e1f7c3f088ac80fb2bbc3a28047111a007c306807d2a56304c5c09033022a25f203ec07d05e62d5459d857d14b204564a8811480fb40742e0869900fa0f1c9d083c515ea2cd408a895112fa10dc6c38d61254e464a08ad08f01de35d203ec43112fa25ec4a88d5512c215f457a8b3517160c4c8478fa5270a01f462e4039803e00e44469027263a217480e8ffd10b203fa03ecd8725f100e608a803900fa1d1457d81190572339c20192e706fa007c30683450bc203bc72689511ffa218418343458ce6436215cc60d038a4a343458d2c823300e403e87452226045401c807d0e8a4b9c306811919ce0714946868b1ef9046600f8351203a2bec1be84830f22302c0a5888480fb045403e80472b922b8c245407d807204543b08aef0c1a007c184811905722ebc5d28b3f16b61e441bf886100f90ae630693ab08062184ab384830a8504665c08b7501572cec9898b5680fb2c245418ac9167e2d6c8a18bb303c20c2c15c8f0701563a4a01cc1150c1a00e44298a511e66046403e8309aad22184a8a407d8c1a045401c88531e66007c5288119061213741bd8345061201f429585db10c2150e7fe8b6a8a570c24185848316122a0c5648b3f10c2078456d8bb31d263c6415c80ab87be367451391872d6220243c2840f0155120e185848289bb0dec5638b67175e304ca9484838806490462c430990c2559a08cc37b003e011c7b6901d2b9204648ef87910905046652c8d55128a461c57b41158c1a4f542a1884d1e6625246ea8e25095a137408a81190d6650342f081050612599a08cc60d10a638946ea84ad1ed6046407380dd0d1a34ec184c01903e6395a08ac5430c1a214c9ea8f33129238946ea84ad09ba0454426803900a256346538a6103e607341848f1f0a56347caa0828310ca046435c85dd025643b47e681710779046630685e102321b32295cca703e619a435a85e1213a1c0c2e782830a55045630686851b3e046408a86cd25922a4435a94f29293252443190068a8718349ea8051003e150c44688471aea03bc0838a690e6e1bec46a86e712fe45248758b3f16ea083c1bf830b146525fe31889c315122cec4bf8b829513100c9674a698e6e05cc8034a3386c643644a98673140e31ec95649c3808e572457196032b9d150e39b860d130a150c6cf90068a8718344288119138619cca1086cf0a864ab24e1c737130a43624bfd0d110c22e124a4c04715c623565b489c316ad18d63ee927e8b9f0b84af3457d8f224b1a26ec9490af908ae1ff84dd0136025c11595912c3a112486744dda14a0ffa245cb6716da1e448ef8a591b2a122c85b8b6e8917297c45f8b6d167213745ab848b16b5137657792e68393160c02395c909061e440e391df0d32011c2c18ae316c22ce457e8abd14a6297c4af88bf1ac211a4a628ac307fa0bcc7c987df086a))))) (q (q (q (ReplayFast.packedGroup 6 0xf3419d886f02be1464487802b1a1e002412c823712c20c7c26d8c1115c243f4b0f829721c2411c54683b7181602d436f86dd115622bc47d892f18e9136e6aa83cd10de057c58d8519005608dc4b0830d1eae157c45988d311f623ac49784db0d2659e2487c0091b4609646118e43176900266aa880316361e449be83cd1fb221bc4b08c870012243c0aa92bd148a06f489e892a921f00b46aa8b1b0f220f34437851926fa3f6411b8961061a22cc469851b11f6243c497898703ce291406081bd2cf91a4e6aa831d079a21bc58d8961061a16640698987027606143494c879aaa0f344378b1b0a324df47ec823712c2368c186833b0056057c45988d311f623ac49784db0b32034c4c3869318eb102c20688e32c8d1a4e89395490d26238a629c3cb224d29161e6830d07664af416283ca937b16648f647a98da62f922a5caf11556314a28dc2a12902086a167c3b1076e061489142718c3232f212cc2711aaa2c6c3bf851b0e9241e46aa83cd10de18e412c8da3061a0cec06682ce8a3700945d58d5516360f2642f800084e335541e68025176a09c45d542cf8c4216e212cc259004a3554433831f0756321c0b98d55079a29d45da82719fb2477212ccbab004b25846aa8c5907fa36843bf912704e20f2416786e7000226f412c908b1aaa316416786e70002217c01244af90a616e41bd8fd0804b0b3c25786e71b460092257c3c90eae533c86d903d20990966433873d0fe2454c82b877d10be1134635854b00e61ea428d82d1104a0c0c44882592d72533c55d84ae937b3554522885f1b46009469e8bf0859f0f244018d551b4225841fe954902aa316428c877f061a438411b8da3059e338465b88d303aa28643cf8769000244844de859102e6115c5fa49bd9aaa3164186896107fa43846d08519046e55240aa8da3059e33844698cb7224e243c0de81e7047601844ea896d9aaa36844b083fd2a92055462c8519000e1a6432442cf8792355462c877f1b420dec1c4896d059e2d0c5a586211eb50b3e6aa8da118b21dfc1e4896d06fa0dec43387571a7a0b3c6ee8b78859f0e448018ddd17aa5ae463a82ce92db0df41bd8d5510ce1644522896d1a7a5ae45ff955f02e602b44de8c759f9259043318449211925b61c48b4b1692189c65e43c99aaa36844b083fd2a92055462c8519224e0c3487082371b460f341e4802b016a234c4678e41125e23a447a80d90b3204ec04188e3130d1a4e041813a87930cdc19d8389005a06f400f88d318b625b211bcda31aaa0f3418683c9162231d45988b0918b20ff46d082370efe18e45968c5b1642332c066833706760e240ea958915f108de58483c9162231d459880a31b4635541e68867061a31641fe8da10efe18e465d8af90eae332c06683370d260dec58082370c423d02665cf6b162a360458e8e65163132ee1fe807b00f201dc02b805300aa2ad41c48b21196e075484d912125da115c6db4ca1a4622c6263ec85f163131d663a8b1898f71e4457b4c7598ea355458d885f028d31d61e48b111b4635541e6830d16322c6c437877f0c722f1c2de85b908a217a4630847b11fa20fa630c38b16112f1e066833b03aa4192496ccef267d23f65248e1111f90f266aa8ef10b2218f458e8b1907922cc40b98627125a2c8465e93d515c524b66d18d55063e24b457c8ab5161124b669e875f0f22477a1e4cb190c7a2c746d183cd061a0f242c28599162a0cdc883838116010f264968af9061a0f346aa8b1b0efe20e458c863d163a368c6868987178e034c19b833b070207543758b011642441c7658b150e1617bc1e44bc7861a261c6aa8b1b00f201dc0298961178e23e4495813b11c64af25e3c30d130e01546d1890d0436390c584421b8dd6086a496cd55163620e403c807700a625846d183cd061a0e346408337224e552406985990276261c47d892d11c52c9645b829921812c5e42f918c95ff0f1c77249bb865226ea57bc83b15b733d440843eb87d64ba2567c47b07d616f407587c11af621fa18cc6d9063226024b6c90f03cd10f636a88d3119e24bc453843d1ae61de43eb827887c7234c467896d118e4fb41f14ac7a8ae50d41b94ac381ba16ea392c78d0e4905c6159817100e92ac642f8032860f55d40b9830717f12ab63cd8d7912d50c1e0468173060d2a2625c8bfc860f2fcc1838bfc94d32184a3649c390c25722114cefd17d104662b9847909e5023604689c3156e0dec0568a690232007c1148f1f040a218402395c915c611a4b018b3916ae0bcc5588d911ef508a653481190f9e218411449c394d2046400f80ad10c2270a534c85d14d11aae7c285eb08a21aac7d8922894df1d3c6a44a69811a011c0e3874f14dd29869f0813e94671cf48a94a0185b627a6181807318d507ce0f9807493c7217c81e499f81d213724cbc89d1dae3d0c0cb854d1ef9262e430804692ff26bc2b240159122005234bc09b012e1a5a425c62319790466425859112fe00cc056811916fa2dd44318f0b008d046600f884b0b2200cc0569025023255d47e78863045308a4023411982e604624bfc62917fa05cc4319575277e5722425cf6f006602b45bc8cd5174d211630e94a081ff0e7c6ee4069819a3a02019c01f2c4e01a43e98845184200cca9185b10c4221345a7899f228622649898997228900ce3e9898b1096) (ReplayFast.packedGroup 6 0x7fa11bcc7d00aa015c03b807900f6014c09f87c90086075411b805500f6015c03c805300ee4bb405280a722e624746f18d9d14523c6459a8547165a00cc3c0880c846f015403d805700f2014c03b8c7d25da04fc3e4804303aa029405382370e7a2cb40198781101a28a476f8248846f015402b807700f201ec029813f0f92010c0ea8c7d25da08dc48e8d9d04933c6467442378086075405280a1049a08141bd88530bd2015402b807700f201ec029813f0f92010c0ea8c7d25da0284053872f0e5612243e7823709922adc5864237814a029c4cd899d1b3a28a478c880f166a151c596413f8086075463e80a50142029c09f8b0d04c62cc439b8249165a00cc11b9173049a0dec10288530e5e17a42448471246d09261318b3114ea098c59883ff008607540388afd027e0d7412443ff80e22bf41c48b0884932c740388737161a08ec05280a10492081478f83ff0e5e122430a87cf00e22bf42a38b350e6e0284053884d10262c2438183d708a24ae44be897b133a35542618ff11b410d762a38b35123a096428e42638086075447a896c827f04fc021826320461f3c3d78b1884c707545968739014a02843978729040a1f3c1268237a22248da09fc04303aa08ec2538b15027e08d4588808d16623a7c5248d6703ff23d48b9413f894e2c542508739008608ec09f8b312a0e01c458e884510e21cac86681cd0e0249e4b0781fe827f04fc11ac61f294104fe5888ce9094e2c542c285ef00861ee4250848903aa0294050823515fa07f40fa807501be23d49ba8a491482359c6a682490ba6081407784a127fa04fc3fa4235894e2c542c285ef0912010c0ea80a501420e3411a8a491482359c6a682490ba6081407793fd0f9e22141fc835d06f22c0211ac05500f6015c03c805300ee31f4976823716420e344de8b2d046a3f545864237871a078425e8dbf22e508d68aa8b1d26ea2c54a8d87f50b35010e1318b31046a2bf41c68043166a20f411b8a42937b029405387831379010e1318b31046a2bf456d8b2d00aa01ec02b807900a601dc63e92ed10ba2c143e9804295b70e3402a807b00ae01e402980771a0a1f240f0896c84c733a463e823515fa015403d805700f2014c03b92ed04c621ec5844237846e147243dc3d7071221ec95c426380f601e403b805700a61dfc92994a2846b098c59893a318fa098c598805500f6015c03c805300ee4bb405280a7074a2adc0748235161a2c445968033101e28a476f92b516421cdc9944a4581ca2a02131c8f504c620ec52688bf148a0d1c1cb8b091602100c9bf4a45877e4ae4584491988062c02131c26311eb0e3c5844263923223d458688f9162a17a40748b110bf22c741318b1891eb17ec47a4919869a0efc48c8b0893a702940538c7a8a3b147458249bd95b620f228ec863163104e63d292170fe2217c3be851d0272415a4b6c83d19da45ca4aec861160919be58e85f70be22c443378b149257043c3fb4919907a364c95c48f98bde23d60748b1085eb49c417a48afab2a57b2455c0b925091ab69b186ac8edf223442746ab90be117a26dd03d0d550b3e07188991d29075e3058262830b1f1c3dd968a82ab00b44698a191c82075c87780d3130e44c448c40c188a216fa05ccd55018208ec05c831d030903060608d55079a21bc6d1831f26c2411c00382cf09b502e60608d55079a09644378b1b0efe02e44b08da3061a0eac11d81850c8605547f083b3257a0dec61e838b17560fe40de8ba715922eb430d90c1175222ac45794c2830b355458d83cd10de146405c82a1005a08dc4b0830d1166146c47d81848183355412c8b1b079a21bc28c80b9054200b4004823712c20c345788bb707fa449caa481bd02aa234c4598e411432274c3b7898721de030411d896c8edf0a84375876f0f3d1a4e30d860f1a6106164c380c1001606f434983b0818302e46aa8b1b05420f344378519046e00b4469892f119e243445988fb12c20c340f38e5d2cf2030409d8083030a314a457cbc7259122ae150802d12c2355472e86eb2cf2261c497858d0b1622ba26dcfe1061a08dc05c802d1aaa0f344378b1b0a32146c4c382a10d32368c4de8336859f02e46aa8b1b05420f344378519005a002411b8da3061a4f641c683371fc243f44de88aa852f04a4096862500a102e66d1830d079a0cec0158009046e25846aa8b1b10de14640af84db0dce02e414b88b321fa23ec4c3876f059d22ae6aa8b1b04b22584186898719021dbc89342979b460c341e6833b1aaa21bc0af8b1b1a1e09644b0829721c20edc0c280b5027623e44ae88f508120ff445548f59b460c341e6833b1aaa21bc0af896116360a5c1db80b521c2061447a813b11ee1e3c4878d0f046e0c7c7218381208e24ac1d58a45175658fc5648f45151a429c5d491b725b9291631e859107f2219c6018add151a429c085942f236e5932495c38116e923d66d1830d079a0cec4b08d5516360a5c1db80b521c20614437815f212122ae64083928173368c18683cd06763554437815f163608dc4b08599017222ac14b90e1076e061484848ab817216640af8519005641c226dcda3061a0f3419d8d5510de057c01584db0b3202e406c8d55079a21bc58d8519046e258418688e511d623d4459829721c21a4e1db840d0275136e18689871aaa2c6c00087691b46)) (q (ReplayFast.packedGroup 6 0x2cc40108af91632556c57e8621253a11ac58a8b0901462c047a0945f11222c341248b2c81474a7459a83d701460df420184af246a0902257d29d166a0f5c1be92b91b5646aa235c02115f2028459883a701422cc40108af908d612bc262c41b0c0e503a257c0250142059c598446b88d60284598807700f2015403d805300ae00946db802115f22234448860d166a2cb480084b90f9111ae0508b31004a354c0b344458f9212e4596402580422be40508b3108d62c540128afd29062cb42228b1d0cee36041fc947d1cf22c04594840912b911160508b3100422be40128ed315f900960108af901422cc40128b0128f2189c0508b3100422be40128b0108d62c5458e8f051b0100965848445166a028459880a308060df4a45897b004a1472235c0a11662008457c846b163a1834a3c8b010e8a342c57e8445166a028c58c8d9f10c603bc80e8b0908e30df48fd446b9612111459a802115f202845988745014611aca3c8d0b16022bf4185840306fa11c41eb897d0482251431c863d095e2c42235c0a10c2a2cc2222c02115f202845988745088a1dbc58e8b0910ba2c141fe8d8124162c52222c02115f202841d38b3084c71814b5940a581de365a050cb09014a2c0420180a516020284a148d9326fd029658480a515fa028413180a11079098e52688bf257211c41e084451669029e05c8d24814b2c240108af9072a098c2358b1d0142131405280a3014e292c52689e7117e1abc21b83f9274a19dc58a44c584c6028441f43ff872a2732131c02115f2098c58a85f30bde2c740218b1084c717a40108af9072a0ae458e85fd04c502860108af906f60ffc58e8b09070a2c0405085e90be617f458a826393a22c32050c3ff163a028c05380a104c62c52050c07700f2015403d805300ae008457c8b09070a2c041c58afd116e089c6db820501410ffe1ff8b01070a2c221ffc37b07fe11ac6308afc88d7008457c82b9162a010c23584c5164250ac0108af90e7624b441d446b80422be4021846b019a0ae458a8b110b0a029403d807900ee015c02980a700aa18940278e2f08a2138c3e485670eb213aa2b3c05500ae01dc03c807b00a6008457c8625009e138c3e480a5014e0834275cb2d15ee274c3c08b3510b22ca2271c753023207eca2e870a88d72c440108af905722c5403d807900ee015c029805507521f24262846b2c0913165888b0d1dda118447e446b83ee07b4312804f18de04bc03a80ef2cae15cc23584eb091210aa021c0e900850ffe1bd802115f22c241c2838b16022bf415c8b150bde23e45888043986e07dca38402180422cc447a804284c719dc76086ae814320ec5248a071c963282021c07700f2015403d805300ae010c6db80a116321f8c91840a180ee01e402a807b00a6015c0218db7014a02840108b31253a2cd441e8a491ace09441078b01040a293445f888516120fe4238948715f900860108ce8846f014426f413f8c423f5c76b81972b3d008603b807900aa01ec0298057008636dc11d886700422cb409f8afd046e0c1c25c806b164108de11b8b1500422cb403b807900aa01ec0298057008636dc58682491fa62c72124c07700f2015403d805300ae36dc24980a1014e1f6491b8a29163226740b9881908a2131211bc021165a01dc03c805500f6014c02b80431b6e08dc6f18263049212e45908ebd0071092611b8de304c6267409f8afd00422cb403b807900aa01ec0298057008636dc433823b0142029c3ec84b916423af45868249110613243398b19091247440b94263827e2bf403b807900aa01ec0298057008636dc05280a106f60e64128820f1601092658680510cdd08de0108b2d00ee01e402a807b00a6015c0218db7014a029c11b413f80422cb403b807900aa01ec0298057008636dc05280a7027e08de5148c72827f08ec1318051161a008403b807900aa01ec0298057008636dc6f1899d046e2c041ff813f162205cc1248f4300723b5c8618c44827f0084596813f164201dc03c805500f6014c02b80431b6e378c11b8b0104c60ffc1cf8853133a2c342b38b150ba6138c2f88b1c8ba71bec58c45679bc608dc580826307fe08ec028899687ff267402185e90c2a4cfa131c62900422cb409f8b210e9e098c0ea83ff146222fc532837b161211c61eb92b887ff2cb405280a71de62042131c021165a04fc590874f014a029c131891d1bc6243c5148b05101e218401942639f4245ca09fc07700f2015403d805300ae010c6db80a5014e07843c8813f1b0500860108b08846f01dc03c805500f6014c02b80431b6e0294050837f2ca90086021823b046e2bf4010837b07062c047e28051260a059e0b98b18804308dc57e80430476098c95c937f077e0f1c1fc8b05123238a400e91f11ad607341198567018a0b5c1de886302ce0082131c23704c625f21aec3992651098e4ce8de315fa01dc03c805500f6014c02b80431b6e0294050917304a20754102820f16020e641a58fc501d222dc5868b1104932c542f684e2846f08ec18f838907ae4ae44be8de32bea08dc59483d707124ae44be8de3213607548b9423787ae0e2495c897d1bc601dc03c807b00a6015c43d877f29461d2483c917283ff11b42da413f9b3a5a32021cce900aa015c03b807900f6014c09f87c9046e2cc402181d518fa4bb478c89ff124a) (q (ReplayFast.packedGroup 6 0x2af4568813715aa0194572808100fe44e41288aed0a8e224457a904515b909460328ae504922af439b803f04a22b743138d511e664f5457a8ac10b022ae2128c80300ca2b9409b913915aa2b442f6803b00821a642b1825109861144331889910ee1eb45744251807a5aec4cc424980ca2b9409b8ad515a217b425a803f007601c49398aed15ba2b24124825f15720bcc1288cdb1125097e0328ae524e62b740388aed0e6e04dc56a8ad10bda12d401f803b04922ae417983831582224c1ae89a303aa249412642498e6e489a120c461098e26646a6835a826f0194572824904822b8401f803b007a2bbc30a8ec715822af4185825f15720dfc09b425f8e8a46fa09bc1e1026d092694f824115ea0194572824915da2b6412f8b171571097e564824115c201945728c33157a2b648a7885f09950926401889904822b840328ae5112222343068aed15ea2b243c8825f157209243a1803884bf0194572803d28f24c5c5608e47157909261208ae1262624c455e4241848201945778ae484832b64560806515ca090412488632439090642d8af504820dec55e8843129e0964042424980e22ac2120c06515ca1cdc1c8406584822b5423584450e1a00fc02080650db61b4c5748ae123c6136438e87cf0fb22bb43a4909b1a56209c427825f1099019601f803b0ec6282c49284d915c2019412480650ec613645708a0b12ae2824669846b088a090456a85d31f8215cc56645d386f60e74421457384822b542358445007601046a9885115a217a48d0406580ca11aa26cc24115aa11ac22284d91d8e2af226cca0b12ae11ac22284d91582210c1bd837f1f762ae226cc46b088a090489d8ad488d72bc42358ac109b219ba28ec36508062b2226cc3851591128e345928c88d7128c2358ab88947136456684a3088a00fc01d80410a3a2b7441d8a491c22281c26488930e3e372438e855515da2ba457087cf0f4a1d3441244d984822b5426c857286ab0e6c1aa457384822b54309846b15720e6c4e8446b894611ac283c38f1591128e1208ad50bd2128c283851d15ba17e45688fd7113a11ec339849f22c62b0c55e9453000e2b144308fbf15d1147612084d915a9141e1208ad5159a17f4275cadd09b3441c56c44a38bd2090456a803f00822b842518acd0bfa17ec56e8ad11fae0714345851d1f05128e020803f1b92281c52485e904822b54275837b09b22b7475d8ad11fae227425190c10346141a26cc37b04822b540838445150e14740d9868d02621b3c26c85e48a3b090456a81070032141c9d28c308a0f2a8456488b70a0d13ae020803f1f0511ae222803f007601044208a491ace384450382510ae61c7c6e4871d05ca2bb45748ae10f9e1e94413882b0e962b342aa84c8888b111457a84eb088a2bd456483fd08ae11aa222c8671592147455e844515e2090456a85d3088a2bc4337c03f008220f45248a070e3e2ba442f8ad88ba70dec1c7838515722b0415c88968a3b14745644573807e0104b35451d888a2bc41c5851d15ba174c576888f0ae5174e2228af1007e01043ec9165107915ce2228af107162bd42e98a43017215cc56245d3888a20f4578456787162b044218957149a50a228ec041007e1114578838b0d32225c2b388430a3a254a2b3c4450d32225c2b38ad108d60904a6c8ad48acf111434c8041007e2bc41c5889722aa292428eca070e3e11ae42c8ae8888b090456a803f007601042228ae100ca11ac57684b91b862bd45048a0b111a334c492895715922b74a5e855b15722b0420d839d15a23ed47888acc88d701942228ae10a8e2244564824115aa00fc01d80411b92282c4928957297a156c30a8ab91e822b02032c44515c200fc0208abd08d62bb4564851d0fc62ba46e4854704822b54386803f007a282c4ab8861158a41341b3867315b2185456080651be1147678585d288d711ac222c51d088a2af455c824115aa2b241c4856715da1d2469581c70ba7011c2b9c86315b1159e01f803b00821f6438e8c9913ed1476386955b15b11116120909915a9090656c803d00820904578844515ba17cc33b8f9889d72174562444584822bc401e8041088a10ac5684445888a1f8c27544458c9a0904578803f0082111456691ff15c23e0ca258ac90a0f0e2c55e4445807e01048b28eec848309043868173088a141c576824101fe2b04b2d8ac88a0f436c0b944eb90be2ba2257c0ff1582273c564444595ba19dc3868173048203fc5608e2715910906386803f007a01041208af1088a2b843698dc9140628246ce89b3095e2bb43aa8acd06b62b4456c8a7310322b742f884e38cee1752257c44508d711ac570444584822bc401f80410e921d3c5768acd095e2b742f88445133232d46a6871b10624a82257c24115e21d3c566874915da00fc02087d90e3a28244d9835b15a21bec56c446b89724a7c57a4445959a17c4449435b8b8217b49804249957252f456442418e1a20e40708ad882cf2de42f78b7a814700846a6850701e63adc44387b506b64b2a050c143019501eeaeb8bbd0bf62f3a03cd2ef16c901de5fc854717f5015e62e952d11050156b6b88631c05014e3838449194d00963229052804300940508b3102ce0284598862100422be41d3929d166a01dc03c805500f6014c02b80251b6e028c42b89b10ea21112051c0250142) (ReplayFast.packedGroup 6 0x11624abc03b00425b324aac021007637824a9c03b004228ea024c03b00420122496c03b004231b2036c021007601b2290c02100761482006c03b00420032492c03b00424c0a48dc03b004228f248cc03b004234ca487c0211e55054601d802102a123f6010964891f300ec01091bc91eb00ec6b648e1804249d246dc0212c31235e01d8e6891a7008463b42eb804200ec17548d18042439a0eec02103b9233e010803b1af910b601d8021085923360108f3a916700ec0108dd88c9700843254031804200ec01848ad80760084a2348a7804200ec45645af807600842d748a3804200ec88d489f804200ec7d541e5804200ec0f24893804200ec683487b804200eca2a46a5804200ec352487180764c8242bc03b00424dea427c02124212116010943a908700eca0a4813804225ba2abc03b0aad203601d9178804f00ec0108026839700ec0e547af80422cba3d6c02124c51dbe010926e8ec70084737472f8042471a383c03b231d1bee01d90ee8d9f0084881468f80764662345c02100764912337c03b004243ca2f8c021007645aa2ebc021007641f22e9c02123d9160601d80211b4d15ce01d8e3e8acf00ec010910a8a3b00ec8184507807600848af401180760042275c03b1145138e01d88a689b300ec63844d58076008462844cb8076008446d44c9804200ec46b44c38076008447044af8076008446840898076008404444a3804222ca238c02111a50186010806088d700844674445804231e220ac0211c810ee60108e6c86c700ec44f435d804200ec4664215804208521adcbad0cee2ea212fcf4f10d5094678c8c1317be57646f686f4849f30e457f42498e7e4c8a120d40d25ed0656b168ba082272e845c988bd172103de87d8bf48177036cb33812c80ff008401d8961062631748068409211e4d149c2853f22be022405f80bb125e261c7d283b9052a46c2032d4ff17d501062888564807f21745ca403da58a2e2a01dcac900fe2bc401d8ac1032a01fc578803d12ae29349f1403d9572010456e807f15e200ec560803f007a100c9ee8957149a019457289cf187e2b542fe80811599010607b804100862af2020c07f15e2159c01dc07f15e2044c55c838f04822b5401d8add01ee180c0e28ab900ca2b9444e84a3049e041c5528019116e0de455e9015082a1cd45718ac4807701fc578824115aa0194572803b0bfa45f4566403b80fe2bc41208ad502262ae41c7806515ca00fc01d8041049e45f4566884106b6097a120c07f15e2044c55c838f04822b742f98f170491090603f8af102262ae41c782510482093a1adca4903aa359c70889f7098e2bb422884d4848303dc0328ae500fe2bc41c7803f0076010430d8241159a210412f8a4903aa359c70889f7098e2bb4228873515e62a0212fc07f15e200fc01d8cc684a3044c1288ab8849f03dc03f8af1007e00ec41e8a491ace4adc1278abd03aa32b2128c07f15e20e3c07b8251107a29246b392b715b231a455e425180fe2bc42fa8acd0483090407b411380ca2b94089839b1a9d044e1288acd01ee01fc578803b007a01040838ad50bea3bb45248a411c22353426384c904921754228855515ba19cc56c861b0c9a1b2408985be84a3019457282270e8e0944252839b1d7e2b1a128c06515ca1d1c6214195807e00f412f40f784a203dc55c8ad100fe2bc40328ae5007e00f45208c651a9a06542ff8ac91582097e20193dc84a303dc55c8ad100fe2bc40328ae5284e2b34040963c832b01fc5788ad50bde4c0209bc7f528ed03de568807f15e258f403f8af10a0e01fc578883d15a20194572803f0076290c5248d551ace093c0ea80f7158204dc55e92b7159227dc5768d0515ea48b42754137959204dc56280f715820ff4443867300ca2b9411d88b7020e4e941cb917d045a179ca3d819500a212ac06d8128826f03dc5608a491ace4e940328ae5007e00ec20a8417159200644fb84ad15da1fd4a4e85e70d1e2b6207bc03f1482319401e851c81031d1c2538613199101fe01e813715aa02046a680f715ba01fc8cb8ad080ff01fc566806515ca2aec1bd80f715ba02046a68c650e8604dc56a803f007a010433b85d7106a0d8c07f8ac0848347fc56c40f780ca2b9403f8acd0c460204632803f15b255d44318abd15922b142ad8ac128f203dc5714081959204dc56a8081158209044e78adc849300f402084e284830204560806515ca01fc5668743026e1a64311958715ea09040108403128225e4529803f007a298c2ad8da118b20c2c1be83d708e225540ad8f4d0a320cdc4d991ed0b3e4c02120d5751579020603f8acd00ca584c572407f80ca2b9401f803b00fe02042d88ac915720bcc120891b13ee09341c4838303aa2af46568ac0848304dc56a824900fe019457285f115ba2b242f4803f18ca2b643de8abd0ab62b041cf90270d7e352c1204249826e2b5404084b5007a01041248add0cee487a124c08100fe019457285b11572188401f803b007a2b2412487371a9649cc799837b157a2b044fb8d9b1e59092694f8af5010201fc0328ae5159216c455c8ae126262af43de8ad884832b8425a807f00ca2b942d88ab90102200c57a87c526262af408888610909020609b8ad500fe01945728aed0ffa2b7439e84ae80ff04dc56a803b00822b442f6807f04822b8203fcac90492)))) (q (q (ReplayFast.packedGroup 6 0x136e6f49299222d023e4ac8bf308c217ac2c8869915262ff4b5c8a47011e3ce45fa80e316c507965f0961317ea3cfc6c08bf702ab2184a2740f18cd605543a28a5103ca2f445748bf10bee20e426d80770ac625645f98bab01e218ec31f81550e8a2a4c5f0903d0c52449430689e1144a37ac9a689bc8c5337f40aa460d9a9a22247e5922882ab20e426d807710ce07945e8895917ea1d6c31486992b0e188c3068155177d18a65f8866b0c522fd23adcbf50eb62efc3e8862917e11f465fa87d109b620e403b888d10a21f641ce96d68fa31d6c5df883909b601dc43381e517a225643148bf10c1a05565f087d902a918a626d883912b22fcc0f28bd10fa201da26dc1e501e22b94b5c41e592b22fccacb85b114fa2fd43ab8bf903ca2fc44468a8883cb29f43ab8bf90b622fd44ac8bf31fa612e45f0841b17f903c60788bd12b2e03c45e881e505d71d5c53e41e581e22f445fc81e517fa223420d8bf117c216c47e98bf483cb03c45e881e50b622fd20f2cbf912b212e45f940f181e22ff45748bf105d62fe43ab8bab03ca2fd4a418b631b42296452e88b1138e279c4ce8bbf0c52020426d499d81e22ff41758bf9175607945fa948316c6368452c88b115d22fc44ac8bf30bee1184a5c85a50c2a2bbc418899c83cb0bac5fc8bab0eae03c45fe8ae917e225645f98a930da62c045df85f711961e743cd81e516c624c45f0903d148d07962308da114b23b7c4588cb303b60792580c2eb17f20e9c7e244db89b62f824cecc8d16f90bae0788bfd15d22fc44ac8bf30f220bac5fa893f0cd50bae3a282eb14a22f82175c2eb0cd7400c5df42eb95d22fc42f580f10b2225646c240f195d22fc44ac8bf3107201dc8018bbf0bee11845d580f117ea482c5f094b9207a3802078c95917e603c42b185f715261b4c33587d917c2337430a879305d626747888fbd1bcd2ba63138ae5111a4c6a572cd3d17f2189c1d3895917e62ff425c939717e91f463e8905894774ad482c495981ee2eaa21ac0ad0c2a3cf4028813f0f6503de07b8a9314762ff45748b0117f21d244488bf112b22b940388b63086a11445828b7d015a03fc5778bbf17a2023c5f04b059332221457ac2050f9e4ff2572cb0117f21d245748b4714762ff45fa8ae512620e445b1839f15e92b9607b8a3b17fa2c045fc874911222fc4572895987f244941cf80ff07222f441b98be101de465c4ac89c496032c0407b8a3b100622645fe8a930f9e1f645fa873724e61cac7998b63040a2df48928998960303dc51d880311322c045028b0517ea3d7c056839f177e00e45f08493238a1c72582c7371e665b5a580ca3b15d22d1c1798bfd14522c2c5fb8f0b13152bf6448808c95eb2a4c5be9125041e2662574cae913e62d8a574c94d17a21d4451d8bfd27aa29442f4862717c24c945f896b9207a36845298d7f0f6a4112572cd8117c128ee42e80471e16151c42c803281ef03dc5728bf481ef4f5c5a38bab15d2100c549820f01ee2ff44cc8b6308521d2467f8bf881ef1c3441c807701ee28ea574cb7d21e22ba45fe854715ea2fd439b901915b92bd65748bfd15ea513c57cc45720b12bd65748af190ba2ff2574cb7d21e22d1c5d5913717f22ba430a8cd71b5a2fd45b190d1068a428a574cb7d226e2ba41cc93d121723e3c5f84ae996fa44dc5fc8ae917552bb6b39834495d32d8c5be907517c2524c9a68bd1208a26145f84ae599ae185489c4ae197ee2fc45fc80330f06245256ec85d21452b6e2658ceb042d2b660d9937302552b5639a813895a31e5420a436986d2467a4c6c98d09a92b360308990959328a450290e2958b18841d2899e95873f1411b4a19934a10523d1c47114321e8a559c07315652b0604885b894c7026c04b95909423269c26a46a1a97e1c849c7857a89bb1f3cb20436d811224f417b435386da032a14ac0e9072e182426e423f8e9a0e54a15404192421fd492a8018800b08fc36d87d9008239e40028a1111b228146ca8a2726bd08fe3ec922b110501063ec8ac11cf200145088a1311b2365452d8a27107621ac40486a1008100165318cff031a132c67584c3135213543ec90172a2e001452c8a5b140a365478a8e4b107a202c1a981c3047e085a002c86d10d6058414a850b088a001427b4ac194c61f644d588830992063422b4a638db61f647fe9271058a298c5854abd8fb2292478a927110152ae642f80958066025255bca9f0fc62a8a558c515150d2a9614f8a8782c2174a539c00110d5025604a8c1e94cb1e3c3c6841494c75a0c51340f381e628f627184ca947721740234a3197ea37fc5df47a98f522f9a515c4d9082923362308cb30de20a8447e4155952623345f940a38992105201dc03b0145008601d802102a9152e010854a8a37008428d4a0f804243f221ec021007610f21f1c02107c5282e01d80212035282601d8021145527de01d80211e69274e01092888e4b008439249d1807600849a049cd8076008458349118076244225dc021007612ea31ac03b004218d24e0c021007634da4dec03b004236ba4d9c02100764f323cac02100761e52125c03b049526c601d80211c3d268e010803b29ad266601d80211381265e010803b141d25be01d8021272912de010803b096d023e010808e92db00ec01095109177008445d495d80424f6a22cc0210076) (ReplayFast.packedGroup 6 0x11dc5bd830b070216dc03a81b708da045cb198be0894b12942b784f0822f18e41858bef1566456c1e681168b6f2b7c5f0457f86160e0411484770afe183403a80e70b72199c5f795a9175115fe1858381036e2f942288beb107a290c6ce90bd0f22148e9528bee845320e4114450196f60c2c1c081b717ca16ec06685b7009e16d4579850109e62c7c29180750afe1836180804f07020c2c41e8a431482368c632833903aa09a45d482050ab516de5a2856b83c23482280c5bb019a2dec1858381036e2f9441c883d1486368c19c81e1168a08a68358be0832306440cc8130836f11ec4c185bb15e618e406694050e962fac41e8a431aaa368c1148c8a825f20e46148c350bd204bc0ba8ae7036e28d45a28be30a0221749b08b928a032f941c68bef093722ac41e8b931486367425e8ec283e30f5c19e9243019a1bd422885b6836f2fac0978b4517520e3c41c8c35185205d4573883d1486368c6aa8a8f0bd207c42dd8af30b6a06dc31c8be50452140424d41f1825e2d145d4838f107230d4614817515ce20f45218da31b3a114423d94df17ca2ad41f141758bd24ecc1cb899f01d23d24b028abf0b7605d40f8847700e9126e6aa863917de002477e849a84531f0462f822917dd140638481d51c8621745c9449b97d20f8e4308b92836f4f8c5248d671486368c6ce838f107230d425a8c29019a03a4573931303c22ad493d8339067a20cc1ea83e30f263912097cbe1107230d4027839b185217a456f906b036e10f409780190206311a21ec04f073610f403a8b1f08da09ac10f9657114109ae13582ad04d910f623b856b09e506de111826d05a60dc2097c8390bd230a456f81b70bd230d441c839b009e30a456f8a8f10c6040c5c9812f1752052442d83fd019a2b9c7338bef071624620cbd03509361a540cb813086cb19cc81d8bd11fae2df21a1c34300ee2fec1c7883f149a22fc5208c65080e3e4c953843d110e221421b843310d2062c3e7850106ca0d84102820f047a20cc5fa8e8f27fa2fca280c4071f26221c339860d17c110f603b8bfb071e20fc52688bf080e0bb45498a431aaa37445f08d950d4a221c0c592a708660f1c5ca843d094623ac20a86730a0218369468b7c8a030e3c41f8a4118ca50fc1b086fb062e035c6e5443d80ee2fec41f8a431aaa0fc21a1c07717f60e3c41f8a431aaa374434c8a4d117e0d0c34188a713be0b9c20289072d0d0d0e03b8bfb071e20fc5218d55209a221c5ca834307e30e1c1a2434380ee2fec41f8a431aaa2a4c2d783d91fea1e3c1a2420d87b23dc47fa420ba6ea29047c98a431aaa37442c285ef1afe365471e852118b210144e040f18eb2083203bc20b008e03c45a3895917e620e4549834300ee2ff45d5944f07e22d8c0f0830d0712265a1f8c11517e214041a1c43d07e20d0a21ec95917e61e443c090e487e3200c10580f112b22fcca278ffd17ee21645fe84b921462fd4aba84b68687200c1a1820b008e04545f880f112b22fcc5e890a307e22efc2308f8f074a22345d58bfd078e374c99e843c87e3200c10580f1060e513c0474343841620e4a278343011e01da1a1c0f1168e2eac1a18b7d0706082ca2783bf022a2fc44ac8bf317fa0fc42f585018c1a2fe21a1c3bf041603c44ac850107e20d0c31491f105664f92280c115204e2fc21a1c20b2a6a2eac1df8047022a2fc4078895907e255ac1cc8629132a0d0c1598abf27ca008c66085010b9e25cc4ac8bf317fa03c45a38bf90f9a1e443be80331f5918a61cc834b019a03a421e460d91223e3a125c1e106160dfc19a8f611b461e74125420b90c2082a2f5c7911fd110f65e8895917e62ff408a8bf101e23e3c4488bf9060e00e43c88bbf17c24c9443684610bda3c4c52c420b975617ac5b1895917e62fdc36a885d20722ff41d5811517e203c45a38a9304162fd48f28bf900660bcc73989431daa28a451383d907b63b7c6aa88d90ef63c64435839903b23e1c5be8a87127210f22f5c85d12b240e45fb8bfd01e22d1c5f984bd1912296c62c8baa822b1a6407885eb008e071c08a8bf900362f4434c80f1074a2b0a2f5c839022a01dc5fe895917e603c45a38bab0bd62d8c4309039229d17ae5d58839022a01dc5fe8bf918662fd41a2820b92b22fcc3f186b919aa2df208ac01b17a21a640788b4712b22fcc401811517fa12e45fa8bab11324c4c43c8b63177e082c43080f112b22fcc08a8bfd09722fd400d8bd1096f12140884267944e35543b7935d099108de3ef84d4841725645f9879110061a645fb8ae110ee1b54513826717c1045600d8bd10d322eac1058b7d046e217408a423781e22d1c1c48b630c4241d443e8236822b011c1058b7d17560454a27804701e22d1c5d582f312b22fcc25b95a116c512de00d848517a1082e5d58403011f3ff482c401b811e006c5be885d008e102442c883900ee3ff45fb41e596fa389c5d5408f97fa164434c96b900362df44ac8bf301e22d1c5498bab224a25bc5b1808f04162fd43698cd528461f8c25b8bf7078e262a047cbfd0b221a64b5c80f112b22fcc5fc8307197e2efa00dc6990b22023c00d81e517f9099630a960083cb03c44ac8bf315de0e7c1c88bf509722fe43aa87b28037023c34c81e510ba006a0f2c54701e22b72047c3510d3220e45f0903d03ca2efc047826500ed)) (q (ReplayFast.packedGroup 6 0x74616b81d083e3073411941eb9452296458587851dfa3f6414d8a86837724a426a417589ca16fa02bc05700ed04be06980d51455015e097835b10ce2264431804702ea54b40f5875703e230cc03c8259129e156c02b82050f9e454ca5281bb2c3507c60978867113207ac3ab8a7d02e507ae4318047025e219c44c81c71866556a0bac8630ce605d406180ff02e505d60ba8863008e04bc433889929c6001c03c417582ea37f41224175825e219c1758898825f05d403b812f2a5a07ac1ad840303e201e4619845729f907c60f8831f137104be097901903e2087e4dc807683e301dc0f587692b2e4f5ca6941eb82ea1da4019816f008e3c2c1ad417593c6586a0b7c86300ed04be339812f207a19dc0b7853102ea1e0c3c88be929d21cdc43080c282eb14c433b903d06b619cc7b4804701861d143a18b45177a0bcca2c416fa07a19cc39e9028825f3da41ad8673008e40f4061873d29f63fb48ae40c9976a0e145c340c1940e2924776408b9eaa129c3488c9e80e717a441c8c35185203242f980c117fe01cc1ab8bf080e720e46148c35019217cc0608bff025e3014039808b15ce0e342f495fb107a290c6aa89830c723bf482d40c1819217cc0978c0500e620e40458ae7071a30a42f481e114d605bc0ba95fb0f22313c11486f90c7203340604175819217cc41c808b15ce01cc0b78c290bd208a40668cd917e105be06485f3025e3014039808b107230a4573838d14d607842f488330de61bd43c8845103d504be61a80c90be620e409785e9185211b40b780731072022c57380c90be617a461a8c29043e49645ff81e110060e3454b84b52bf620f45218a491b3a35546d18d6703e23d5c9c08ea308e211140ba421f907230a40978c3508da17a4579877f00e620e40458ae7019217cc3e387ab17fe53bc601412f907230a410f812f044257ec3bf863901162b9c039838d1dcd088633387be825f087c31c8839011603242f98c29186a04bc719925910ba01cc41c808b15ce03242f98bff03c2200c1c68a97186a12d4afd8ee51dce20f41ef83dd07ae1e6c5248471088a359c0bac93d118a4a5a097c21f100601cc41c808b15ce03242f98a97186a12d46158c29025e300c0ba95fb044249645ff42218daa12f44fa89ff1302252c2c68220825f087c41c80c90be630a40ba80731072022c57380c90be630a461a812f2bf508860f0838d06720cd40ae83dd07ae036447288eb10e224ec46484a3009a1e6c94a8dbf0de504be1c6925917fe377c565812e843f20e4614821f01ba20e461480e7019a01cc0458ae7019217cc61a822116fe0c2c11495ff17fd08a61c6856a844320e40458ae700e60e3406485f3186a08ec1108c01107a292450381c7172e08a41fc94e1040a392c50b422988ae285a110c22d29c250dc7508730843f20e406485f3185230d42f485bf08f62ffc10f86d500e608ec06485f31806022c0e3812e843f01cc41c808b15ce03242f98c29186a17a42df847b17fe0784228969a83d705bcafd41d38eb215d4279416f8a122fc2039c0c90be617a441c8c29169201cc0b785b4836f0e6cb2b837482df20e4614816f186a11dc03a80e7019217cc2f48b4900e616e20b7c5e9186a20e461480c90be62d240398983009e022c573816f2bf616e42da845108da03740f581b710be218413f903d03a6087c72f41b797fe2d2441c8c03028e1b540db824f0bb106de1028221043e30045bf90bd06160e04569416f90b603242f98bf080e720e406485f3185201cc1cd8b7f02de05d632b8bf082df03242f98bad0c7220e40458ae72bf6100c7558f6680e720e461a804f0bd230a40b7930b0b6605d403980cd019217cc5d68639036e08a490c824fa0d62fc2114c759060209ba0dbc83901162b9c06485f303aa06dc82195fa836f0e2c1eb8cc31b4105d641c80c90be630a4a198bf082df039c0b78ff2811703242f98839185230d42f4808b1692052602783a10292496a045c839185230d411d8175107230a40748c3527e220e461485e9188218e406485f3107230d45d6823b187630a4074845108f611dc5ff808b2bf6004c1a681d52d321b54882408b84763b9c127808b025f21845cb40c9907230a461a85e9025e032457393b301d216ec31c8ba908a211ec23b81b717de09a4aae8229148607546aa95eb202509a602783a1029347cc0a4422997ca2dec5d48385107a290c6ce8d550dea35a41f19140836f2f9407485bb08a2004c1a6958f03aa55745218d9d09361bd2064cb7b06160e040db8be501922d140f0826917de08a424dc859228109a65bd830b070206dc0648b4509362f9208bc471127903262808b7b06160e040db8be50192045c2bf8bea8193033406441178eb211445bd830b070206dc5f2811717ce1ea441e8a431b3a1bd40ea80c90b7214f4102960b060209a229ec381107a29046328a49140e0c2c38d94bb06be3cb47f3853d0312465415ac8f10995045e2dc811704d350cc5f041178e8e013c5bd830b070206dc5f28117175215fc5f5830104d20ad469f8829099a1cb22bfcba908a22dec1c09021107a2fa45208a4d18ca22fc2bf960d01de398c1f1457f9752069c72483e2822f0c2c1c08205107a29046328116845341b441e41179cf62ea2064cb7b0afe2f9c114804f08da11dc2db8075022e16e406480dc822f) (q (ReplayFast.packedGroup 6 0x5ce433831f0756071c7a09010811b219c0468619002a063c1158afb1e7a05ca125c6191e7a2bf4668422b831e0234448861920e5063e00a8bb1011a18645ba818f167e0dfc115880304e22ebc12583dd122108ae00a818f10ce05cc57d418f802a023430c88670746253457d401584fe063c046861910ce00541d1845f2d890056115818f0002316452c8a051dbe023418f8251002a0fcc25c941884a309447078b4f21c646a2128cc0d21c65472115c18f0002316452c8c0b1d0a063c22f8076831f02344a6818e84430964975418f811a09c40b9cae3008e218c4ac40d188062662046c009211501a61789246801308ac0468009007208ac0348beb06ae2ea2034c077045601a45da8863008e217c1fe826680d316140c78251073208840468591059e0fe48f8807702e6218c0688307045a530c42f949717662afc3c885ed0daa01a21abc077060f0884115808d0b22218c068804710be0004019969c859f01dc42f82678456099a02ac83915720152059c0b306c108860c78591001249cc11941318366040c098418f831e16441ab808d001209444c288910072063c433822084a309fc128426780662212128c22b00660152115c0090b2229d4119418f80ee164400481730e6e3ccc004808d0b2205cc0c78737045634ac01c422b8e6e08aa0c7c0090b2205cc53a859110c6217c0b9803312ee380a046c0090c46063c65e808c831f002400a88670b220024311818f02de011ca62825125ce2d9c5b68b5b0e860ff4429837b0bd601dc0688b3884a30024311816f277e075e5718046831f362418340e38616100c688401b804612c2004c1d7031e00242c8801b02e6218c0718047038e25dc068422182de07220ebc1d700ae220c13f803283af16441198aef031f1644004801b10c6011c0b9818f01c6071c80894cf00ad063e2c881d70442002400d885f10c6011c0b987370c7a219c01982510cc655ec4fc888514b6102478a8b77170e063c5c24251859e015c2c882210012006c0b9873710c6011c1288009059e19ec02b86730b22075c110801b10be00cc0b9873710ce147c431804713e6443c35991090d6a12b431b828b00320aec9c48c5d14f62ddc5c295bb04ce063a167c0090036217c43195fc8443075c00488670b2218f400d817310c60884023901d1aaa36041f1839117022ebc5f283130c2a461c1c1837d16960b3c5b343e390c64074023817310ce2ddc5d28bbd062618548c3838306fa2d041678b5c8723002431e801b044229744f38a5312be29644588863203a011c65f85f708c2455c701935d0b4a16b441a858907220f1c1d983b102a60b1c09dc13b11ee13521c8c0090b22006c431901d110e015c0238173176a1cf4071825194a2071a110c59110de05cc43194c501c6529a0ebc5910466164480181d710ce0c1c10f41d7a0061644071821e801300242c881d700ee44cc0b940719ac22742004c59110ce075c30a800916fe3d043d9400980e22d945d68a9708060c2c1be8c8d1332265c24187110dd630045ff8071001230145b28bad152e075c21a8b7f08062c120ebcbad00ae03de03b8863209a011a038c86701ee075c0388737113210a207bc5910466164462a8bff175a219c07182cf180a2d24739915d00ed00265d6880310ce2d940048bff26262d2444c8e3b1e5100265b28bad1006219c0eb80f710c6226402393d1001225ec84a83a71691075e2c88232822b02b442d8076815b02b412881152a0e02b480182510442045407181d686af034403b4251844201dc43180ad06ae0c1cae440ad815a01da112cf9b10e102b61128221015a304c0b98863008e0e445b8830d01a2576c42f8aef2a1a09421c8c225044205cca7194c0844b2e2c11286270c2a01dc43195ad008d0d5e056822117fa034642f80d0844b04541ab822516a90d5e0b7835684a3304c61095d9257609421abc357022a2e2c0238bb9015a304c0f0837f06162f341108bdf1bda0f0455a8eb1255e2504aec897d18ca425404f8c25040a28ca1abc115171608840568b71074a038c4298bfd06ae543442f803914cd0d5e1108863008e0c4c071885f0a590c2618481ae868321c437a4309895e241213fc85f00ed09be2b28061135d09a630e8fb2844302b41108a7d0eae093e85980768443088483a824f02de5724448954e8347068c550424f8f7a01da110c24f044209a408887550c6109a65dc8b551716306c10780ad18262dc4318855b0eaa531c5e6424f93d6088439e89c32a9508866ee83a50c4221341bd8221184a2244122c1c719710886056956910060c247a540ad97fa218c1108115015a49cc31393d52b91088608a8a7501590456927816f068102b608a80ad1716417c07f88990466038cac581d7838e05bc5d140ad815a54047138bb8822b02b43a4873729f102b60eb8245015a08843a48d2b1812045457786b30c2a1d24490807100a234ac7ae8db11d66123c366958c848b08845aa81d70e92306c498839116e20e7c5dc8b8b1c1a4972110d4cf03af088496f81d70c2a3b82119c17300ed08863038c25015a2f345dc81d7181222644268cd70ea2306c8868b551e164e7c5d18ac928d5075e01c80ad8e9e02b43089405015a29bc1108899177203dc0eb8172844302b43a78d2b1ede2ff43a78dbb048902b6046884b015a54f2046d0250119) (ReplayFast.packedGroup 6 0x14263a9932c82a72fc403b8bfb0bfa2efc03b8bfb284a01ca09dc3c1061a0eac03b8bfb0716513c785904d1b0e02d42198431254e1e5416088e5095e276c2968a430a12368c4b08683066e1a2cadf81ab23cd02d61e0830d12fa25ec4a28961066e0ec4adf82c7030e02d40a9813a8a5b01dc7778bfa8a3b02e46c7450982ae136a280c93505ed055e03b8bfb07162e5418683c11486368c19b8a4d117e2584a278681086210ccadf8157101a02d466744dba09a2e52263ca930542128c475841500ee2fec37786eb107e290c68686fb0b52261c05b8476885b28244a289512356165421644b180ee2fec41e807717f60dec1c78385168e0ae45be43f180ee2fec6a386451ad20fc45ca43338f2201dc5fd8d9d1aaa165c6868591152617ec22e886d08c245dc71b829f0b4a366419986d911fa0e8c5d5449b80ee2fec5f08e9f1486355468685ef09365b040128a930962105403b8bfb1d3e2904a498f931d6e1322258c07717f63a7c5218d552301126e323935510e9120e03b8bfb107620f4a14837b07162df45b1804305722f442f78be087930f1c03b8bfb15260bcc1c78ee5107a0e8c5218a49149a16446aa8f15117e49841e483d30ba50d8607a8361031a033a23bc5a91b32035a236c83f148235fc21f80a2889f2f7c5ee8e3d174d106e30f9404874f1fd49fe436f86de3afa134c739094e043c086846f2b06113a110c7f11051077e0d08cf8833f1b4c6e482cb15b502ae0048114810b02ac5ab808516e902ae1d387bd16f902160cf8085108e0e9c31081df0ea21d5c134939717022e1c5c1801516fe02ac5c5841b1fa62dea0efc19f010a211c1d3862103be1d246a58015113201dc8c5850883bf2cec18f819f17024b145c5914f262640bc5c3889114d102161d38621010a214a0cfc3a70c42565c715884d16ea2cec5ab819f16ee1d5484b8b8717024c4c5c5885d074e18840cf8b77212e2e047158b572b2e2cec0f08b75109a1d545c382f310a20dec0ef419f807a0e9c3108e2b16ae565c59d8b75109a11b45c1819f0e922e1c8688b850442262a0cfc3a70c422134715959708da12d43b0819f08ee29a2236c3a70c4238ac5ab959716762dd4236884c88ef0e9c3108e2b16ae565c59d8b75109a045400a846d8e7a1d7c39b931317010e9e5bc80090079077e5ba8b5716e640747b681de810b0e9c59d8b75074a2d5c310884d258a2e2c5be8085074a0e9c4dc408591222e1c110808481571b9c433880319ce2dd40048b790b62044405543eb88fa0faa22fc7b71a0a1cd40fe857684172a4c5e881e98c8a1112025c07717f60e8c5a38bd10c8e191454988672d721dfc43487830f321e440f4804b17ee11142358bf317ea244c486883d148629346868da3117e117c236820b16c607ec384845108ee2df4427905c88ef0e541d480cd0b520ae4992420b907a293445f8a49140e290c6d186b7066a490c1879283042e1c5a025c1e917a2191c54986450f3211ac4868445118a1e445f9877f00ee2fec1d18b4722e21cec96b8b63107a1adc5218a4916fa368c7088fc90416117c19e8489177e012c2d184c6841701dc5fd8a93199a082c5f041e997a2191c54986450f3211ac486879100ee2fec1d181e90a36079c18795a90b324d9a236c80702fe18d222fcbf3168e01dc5fd85fb0b3e2efc3a992d716c659bc19b417f886205fc21c443597a2191c3228d551526261c28d886c885317ec3bf87a70f6e2fdc5f986d5118221021c4c60b071104e609c87f105b50fce52688bf148635542d78415088a22143ca89032d0d0f8e1c7820f107a319c9ee43a3871e45c441e82f31492293478a8d67117e00a41e483d307464fac21b844512064a9c0d743a3871e0bcc41e8a4d117e0f4c5248f150792359c0149171074648f44a1844510d2240c21c817f035d0f4e1ed93a887470e3c41e8a491e2a0f241798d670052101c1d143c98f2e28e2014c029005a094a1d1c2cd071e20f45218d550fbe13244a484148723201429a886d09920f6420a4389894e1cfc7438e25021a178a1bfc385080646bc713437d86fe0df460c437f84760c7c1bf8da32bed0dfe11d837f18160c7c64d83910a320e2441e8a431b4636740f08a9f07ae1e7419a9243067a0c3c18886f502be24941ccd1eb08d50df61be8547183601dc1cc894514b20f2462c439980ee08ec18f886319350dfe1be8c0b03c20e2411d831f06fe4a1c52c83a31b46290c43690b707310e8e0f08389248639148a783999832151c60d437f87ae0f0445a8c1a86fb302c1c4823b063e305c1be837f183220f49898a4312ea306a1bfcc17002a30041cc87910f020dfa1ccc5630d52144417981e1071208ec54f839902c20f4c0308991074625f4514843712860b34203851c874707841c48edf128a3ea488b85a312a90e667b1928712f90df660b8c0b06fa305c1798c0b047607841c4831f0c72326c1cc881109b628a42288edf1b2a1bcc41e88330faa306419c8bd7019a18842df43998f220e421bec94719123c547838de9182a1e441be439190ba306a1bfd08718350df642c8c1a802b005408a4357861646b2183c08912790bc630b82cfa81a260a13fc43d2bf20062138ca4b13ce519a133c1e11d19081e5208c651486027c103807e84a33d349a196ca845707e48ec411b8c82046a0c7cf570829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec8ce8b6283cb01dc5fd8bab17f208d45f980dd1eaa2f8430b84b50d322a4c5fe889506961e441c8883d2966313c78a8a4316c618e46aa81ff0d961b1c2be934d045a15b45ca91c31f1615fc140419d97a208d45f9870d17562df40ce873f17f20c540f28bfc833b01dc5fd8bab16fa0e145e8823517e603747aa8be10d322a4c0ce81e517fa0c5c41e8bf9148629342bc8d55117e44947ca888523023a9c3e7821d0efe1e6c41484a305ca2414b43421d80ee2fec5d58b7d070a2ff441e8d95152628245b18a431aaa46046ce8bd10d322bac4368a87077e1454af0944283cb03740f2419d81ba06745fe81e5829a2fe4892808e833b2eac5be807717f62a4c892819d1b2a28240218b62833b221c03b8bfb17560e1406e8f5517c22a4c41f85c500862d8cab78a0881bb2eac03b8bfb0ce621cc10e822f0d2e0ee42978bf50e7e03749f18b471ff6475ca9d81e481bb2eac3398623043a08bc26d83b90a5e2fd431f8bf30e7e15e434b8be110e6290c6aa91811c4e3e4c3da8b7d0cae2f4430b82e3204615348eb80191f3e0de41b9819d01ba0d4a32bc34b00ee2fec5f08a932d8217bc6e8846c8c7f0d2c03b8bfb17c208d45e89083117914be5d58673209a3efc2ec41ff83fe2b021dcc4db069601dc5fd8bab043a2f843398a93177e17d441f8a43149229046d18a071a9a389c7c987b523a614bc5b183d70c7e2fd451884931bca20c42c6871b077219d456d463f8ce62eac03b8bfb045e136c1a5821d17c22efc2fa883f1482389c2978b631486355462c904d172a220c3da8f931a9a188c31f87e7068918fe38688030996130c4788a2325161fbc24487692cb2051a297c673175601dc5fd822f09b60d2c10e8be1177e17d441f8a411c4e2df444187b51f2635345248a07148635546ce880310e6188c31a870d072e2b1c297854d098659645118bf327d21fba31acbbf00ee2fec2fa91d315262fd45188f9d09263794418858d01de1c6c10283b906ee0e545a3463189362d8a26dc4db17f908be5d58bf90ce6413473c85d8843b0abc43986731106221c892944f10c22fdc3f18bf5045e08741bc44db975619cc42e84da81272eac03b8bfb06f60d2c1c7838b17fa2d1c5b183e9068e126c0ea81fb17a217bc42c80928c5321745b1813b1729189e1eb899906164fba311c6731b8918762c689868c230c2c9a2460d831a0b2445346078fca1b6c4858f5108ae3efc0c689b08bc73b6442b84d511062214162850a8bb30d145ca450b8eea1ddc370850b0a72286427b45bb869610022d9c5b3172916de8fe8bfc8b67221443088648b633d445fa45978f3611122bfc1ed168d15de75b8ed907fd14f61df847d2ba23b9225cc15b0ba50d2e25c853d06962f4424d8baa8acb358c560449b80ee2fec1c78043168d0ffe6b084c911c10d2e2c8853d09720dec03b8bfb0aee126c5f981fb06962eac066838516fa0ae41ff8be1264a01ec5df942b0e9a1cec7178bf917ea114453c8ad717ed126e03b8bfb09361592199ca430f220ccc6ce914a893712e429e85770476164434c837b00ee2fec54982b917c24c942f78bab09362fe40788bbf08c23bb4af88d99148629243228d551c22460422294da8aef01dc2bb8bfa8a7b01dc5fd853d0aef2d1c1c78baa8ad717e431e8d348a7b01dc5fd8565097215ac5f981fb00ee2fec5f8853d17a217e443396b91a725a122b5c07717f62fc429e8bd10bf2219cb5c883b14863554a098bf7175635a482e453d80ee2fec29e856596fa0e145d5453d8aca2efc03b8bf117f614f45fc80a91486355425c837b1a863d249558bf28a7b0dec25c8565177e01dc5fd823f17e62fc40548a430ef62fdc2fe853d20b915960a484b88a7b12e403b8bf106f62fec549883b148629246aa877b140e49ac1968bf726ba2a345fa85358da6242c4d141498c3e052225cc4b916c514c67768a49140e4d343ec8de7110a385c38e86810dbe14b61648ada897301dc5fd838b1755120e157928c880301dc96c42cf80ee2fec16793e3168d0b3e03b8bfb17c2100425c883f26ea0b3c2fa8bd10f76120a25cc07717f60e2c1c28b6316fa07ec52283a8859f01dc5fd8be1107e4dd42f480730bea2f441678bbe890749645df440180ee2fec3a58eed177d0e4603b8bfb149220eca1493e316fa2d1c2418152862f12e418ac07717f61e44a148a491e2a0e4418a9185070a313c2888316862b01dc5fd9429148231945218d9d070a3c6c18a8e7a87231f7c2964317952601dc5fd9429148635543c88c5916c621b41ec83bf070a313c0b08a491e2a29046328317269e36741a88445122614c4658853504320d7c212840110160e44408453580ee2feca148a491e2a1e444a18de90a6a14b218bc07717f650a45218d551b3a0e141a88791152620cc1858c4f10da1bcc7c38b6302c20efc1ec81d5062e23f4aea8e8a8a5b01dc5fd9429148231945248f15148623646aa8d9d1526213c1c283510f2214b41ed83d90a7a524c8928e2710d615942b588330de63e1c45183168ad70e141af938512a6396426545659e360c541af453d8f223bf478c900f0daa1f5c28a8415124e269415b8779037a09e2298c8fd03aa08eca2183a2862f01dc5fd883d1486367414f8791152620cc0df8317189e1bc44928f87150d14b65218d551f6d08e61d087530471) (ReplayFast.packedGroup 6 0x20ec36a88151485019e033814790ba513a092c5ef26b63f6c2d4851508b610542718311223d019e34c88850f9e019c5f090f513a24a9c0928af917e904960108b7d17f2223c03b8bfb00de2eac1c48bbf0bf610a47ea8a43149229346ce8d0d1c2222fc21b843305ca0efc415882710fe155439a87410c722fcc5a3916f08c24fda041c10f0bcd019e44290f5175601bc03b8bfb17f200845be85ef26ea290c6868a4d117e4d5c6ce8a491f2622143e78d8715261324033885d10b22e545fb87e317ea40245a3845f17e60a9472d841480cf2eac037807717f64dd44438b6310ba055a010cbf900ee2fec0378bab0d320d441c2802116c6019c41f8a4118ca100c0418bfd10ba21645ca8e0317ee0c4c7bd87cf1c9e1fa49c2820517ea27449fe948f2879020e5d58bf900422d8c201807717f60e140378067107e293445f8a431aaa164434c8a931ba2389c6c380a507b2020c7ca843f07e5020e5d5807717f601bc2c8838517f200845b18067107e290c6aa8a4d117e100c6e880a507b2361c713869915260d0c1f88415088a275c49b868301060492052c43310da10c44378f4d04162032033c06f00ee2fec2fd8bbf0bde2f845d584b1149a22fc5208c65070a1a6420188851c4e1f3c8cf8bf5277a2744953818b086e0f8c9ee82e5168e08141d08ea480432eac09d8b9515e22eac03b8bfb070a01bc06e8a93004217bc2fd8be1177e100c504842d12a22fd40528e4c80432eac1eb830b00ee2fec1c2806f0b2220fc71e8ff51486191c3228da32356019c2cc82a1004210d2037cbd100de2eac03b8bfb071618c2037cbd1028e2fcc0378b7d033a2eac09d8b95029a2bc20c0c7d9269a124c70b871d0dbe2b6a0a6c07717f6053441e8a431aaa2eac09d8aed172905365fc8bd1028e2fcc5d5807717f601bc5be8181168e08fc5b1813b172a21745fe814d177e037434c8a931fae0e6c5f082cf0bea3e4c5248d951c221a941fc84051f4e2fd48db822f892608ae2649315113d06065fc814717e601bc5be8bd1030206765b1861b072e267a0c0c07717f605345df814717e62eac34c8a93027620f45ca8a43149a365442e8d55117e2ff46d08c590d4a1dfc28c8405080e06042e986491ee2275448381ae83030f5c03b8bfb107a293445f8a49140e290c6d18a9307a6057cad4833d1dfe20cc18881d5047a44845fa89570e35051e0c08b95033a1b9c0a3419d83022bc45ca418180ee2fec0378b7d17562f4434c813b16c6126c41e8a4d117e06740c083bf135907fe42b905883030ff441e8d87209a3c2c52688bf086610c40c082c10611079636a8e76833b01bc5be8bab02762d8c5e8849b07fa05341e28433034e186c1cb804300a222e2037c07717f601bc5d58403070a2a4c0ce8b63107a365429085b6833b01dc5fd806f10062eac2018a93033a213c2d9419d97a227c45fe406f97562f440378bfd10ba2e5409d89f116c501be5d5807717f62f441c28bf900de06742008a431aaa100c7538d9d149238445208c651c4e2a4c6ca852116c622143e781e503fe21ac1ec8a07028e1dfc5fc8a930dce51c407580751c36141454a8b470b62283a0ffcbab07b20efc5e8940d029a2efc34c807717f62a4c4348a8713a6141428a807501d64bdc1a68be103aa17d437c84c117e6122424985cd17ea4f7439a8d5e83cb01dc5fd8bab08060e1434c8a9303ca290c526822b1aaa22fc7a6886c833b01dc5fd8bab08060e1434c8a93172a067418983c7107a290c1158d5512c24382037cbab03fe0f1c0378b9483ff07fc147807717f62eac20183850d322a4c41e822b94863a9c6aa96c70ba501be03b8bab06a201bc5e841ff80ee2eac1a88bd1033a0794037c3bf07ae2d8c037814790c2051a037c06f0f8e07f470d944283cb01dc5fd83851dc9067603b8bfb17560e1457f8b94829b06745fa8699029a2fe40ff8bf30da608bc11581e517f908be5f98bf517f22164544422b90ba513c67f41ff833a2fd403b8bfb029a2fe45e881ff0efe08ac3e187b117fa00145fb422b85e22f420ffc2f108f62eac03b8bfb02aa2d1c1c787090c2e2eac03b8bfb03aa07f45b19281195e3bbc5fe80cd14860f5c38941558ea608aa0a6c19d17ea2f440aa8bf30e9611ec90b8bf70af2185c274848901ba05345fe834b00ee2fec41e8a49140e2cda0aac0dd17a205345fe834b00ee2fec0ce8bf517561a6454986d3107a290c6aa81e503fe21b4772879d0f36174c0aa8ea683ff1a6406e8bd1029a2ff40ce8bf50da607945d583c720b9079603b8bfb069620f45218d551b3a1b9c5498bf714e63c6472e8f87154906760ce81e503fe08761cd91b8828f0d2c03b8bfb17e62eac34c883d148636746aa9181028d07fe0f280dd17a205345fe834b0e7e15e403b819d046a2fcc5d5869917f620f45218d9d1aaa46040a387f120ae49540ff877f140220a20ffc07717f60d2c41e8a431aaa4b1c82e414780ee2fec5f98a9317ee051c5398e5d1562403a0f2c19d17a208d45f9861701ba2eac03b8bfb17f2079432e821d168e0e3c41e82f3149a22fc0ff822f10ba2e54a278f0b086e1f3c0d3873309ae1b220ffc07717f60e3c11a8bf3107a29246b38205045a4c640ff81e116c508be03b8bfb17562fe41c7883d14923c5469789431e161e042ec421d97561d1c113885d172a)) (q (ReplayFast.packedGroup 6 0x45541388be11486292c52693a51aaa279c45f83f91ba2455c1768887027725b44519493141d02ee0098b9510ba01bc5a38bab00ee2fec5f993e3148635546ce839700262e545fe93e9068901be1cb8351063e01dc5fd802117e22eac0a9806f03f62fcc01f8bfd069620fc5218a49148235545038d4d0c5e023c2c8814906ca221c1fc93a51f4e18d45f0408f97fa008405d403f802600fa037c02102a60e5c0098b9500de29646ca808f17fa0fa4b42406f986e01bc1a340bbad7202ec437406f80262e5401083bf07d25afa009c07717f600845d5813b16c60c5c5fe8013070a0e3c5be8b4700de2924503904d0ce640f408388b70bce36e4102885909122fd438f8bf680df00840a9806e80270c5c5fe8bab00ee2fec0108bf102762d8c0ff85f90bfa17cc5e88bbf0292496c5a3866500264f8c4d6820716f907fe1a18bab00ee2fec0108bf102762d8c18b8bfd07fa2a4c1a68bd1107e290c5208a4b149a09c4686896118ca279c45f8f0b209a36041a9807f16fa0e5c1a481ab071214141488431078607fc20a429187fa203421788f7088a0a448f04389872e004c330924a869310cc21b86b1077e0f0c1e2879506921054066850f0b590d4e5f9802100ee2fec5d58bf1107e2904826903d0ce60ff46c08f0b18ca0d0c1388a4302762d8c18b8bfd00fe2df408388b706a60e5c57c8bf5045a2afc6ac80da86a722dc102810700ee2fec6dc8bf51a023e0a03fcd87062601fc0058506869b0c5c5fe8bab00ee2fec0108bf102762d8c1fe8591107e41346c0903d06ca4c3c1038b4686872eac1fe8887175601dc5fd802117e20ccc1e1863902762d8c1fe8a93207a19f433d869b0d3e20fc52688bf1e1610dc16084d50d9e52ac5e8433387fa46bc826431797560ff403b8bfb00422fc41a58315878e1a8c443425390621bb471741d988d624944748476817701dc5fd802117e22f442fc8bab15260d2c85d915507b20f6c5218d0d1aaa21ac3cd846b11d202ec0dcc5a525e216b205dcb63069601dc5fd8c4f00422fc45d591551486355443581d9168e0e841ec8a9307b61e6c03089af08d623a420a8a4b13ce34345fc88670bf21144230845b177e1ab40278759034e094c0dc800b01ae48bc30980bb093e13ba129cd5510d61e6c37d86e9125a372a0eccbab07b22a4c1ed879b00c226bc23588c700ee2fec1a5802117e2455452589e71492359c5218d0d1b3a17e412981d9098d094e8b786ad009a10bc12942f181d2563a171d5e308c90b5e1508a431b46290488f84150f461b4c0ed86fb13010b3e18884e2815f219c03b8bfb00422fc45d58bd12d7202ba152c2a50cf6135215cc67d2992220a152ca431aaa0d7444142858e2e1c7436e849885030b244d8423d80422fc403b8bfb0bfa01cc8e58bbe83cf5044b33418187ba1e6477c415b8fb622ca0acc5612471055e1518969135628541f0805d02ba05643cf85ad08c21ab20a6c6791dce3fd4321829f11f103763c783cf1fe9023e03b8bfb069620fa037c07721a9019e0109060809701cc41d4021811e01dc5fd8bab004201bc0338b63071620f45218d550b2236840258c58814b17ec1c5883d149a22fc5218da300b60f5488f80d51d0620d418783111c5e372c230845302b6136421c890905e6079a047cbfd1756019c31440718bf611845058e2f1e1e034c4fb864a80cf01dc5fd806f1756023c5a3838f004220f45218d550b221a640338bfd07920e8c0528b9480cf023c5a3885d172a01dc5fd8bab071e008441e8a4d117e0bcc03385c10d32513c03892a7086d023e03380dd251a00847af806700de164406e8c57177e023c5fe814d17e63c340bd8529260e11fa0a6c02100ee2fec0378333284d023e03380dd18ae2efc0478bf300de008403b8bfb284e290c6ce8a3a811f008440181fb1e1a1cec38292b10a522194a2e885d1c05019e010814d17fa019c047414d8042019c1a58bab00ee2fec0378be10bde20fc52688bf27d6290c6aa8f932926195a049ca49140e0602033cbe10042200c0338093289d051e6cc80d50dde2552033c067028e2ff2033c06f00ee2fec5d5802117c24dd45218d550b222a4c03383d9078e10945ca814d009619140ab87df0b5d055e5248f15101600820a6c06f00ee2fec010937514863554052cefd0689019e037807717f62f849ba8a431aaa21bc010806f17561644025886c804300845be8157014a2fdc0a68bf317f2019c03b8bfb00de2eac5498be1059e290c5208d551d6e3e4c4b683d924ad0296033834b00ee2fec771807717f6019c1a5883d10c2293445f8067175601bc6e8834b0b222e54a2783c7014906763d287f127fa2b5416b8861050a44820a6c067069601dc5fd806f17561a64549814d107e290c5208d0d1aaa37440ce8585004a460475b8f930b5e0fcc443420b80024b1a0cecbe100422df40abc0dd251905360a68b6300ce0d2c03b8bf900422df403780dd17f617a42f785fb17c22efc45b8107071208142f283f717e9053603b802116fa01bc06e8bfb029a17bc9468be0829b2eac03383d7069601dc5fd806f152620fc71e8ff51486191c322879d1b3a368c20a902b1a3a1bec9b28311124a1104717406797fa019c03b8bf900422df45fd806f0b222eac1bd838f07162d1c5b18a2d01e20ae45f98859177e01ecb608bf708c2) (ReplayFast.packedGroup 6 0x306009885f018109ae113852b04d60c147d34165a51a0abc11184348183004c5b58439194603045b693ff000903065b584391946411c200837b27f2113c5b0845302ca2d740608e1882cb2d84070804f1ff615e431293ad09e604c434385490a9e1144ae08a910c6e1b240b2827f00ea2d7c23c85ef000212cc5b3445396c23cfc5b2444f820e441ca128b6516ba17f441d8a49140e37dc59b443996e208cc1c58bb8886b041c1cd8374885f093c1529225043d10b612588248013002437244298012113a200c0092bd10fde00494f0832b00240ca43f38012152a1f8c0090d25044e004811287d3002490642fd80120bf21f0c00926110f260048c8487870024b1b43b9801256ca1d2c00928590e8e004912e81c3002407042d980120b621cfc0092d590a36004828c873b002461e4391801256021b2c00922e90d4e0049544869b0024a21434b801257321a4c0092a990d1e0048b0e868b002444d43438012320a18bc00915cd0bc6004862a85d700245a942a58012301a143c009155509e60048bb684cb002460f425980122e22127c0091845092e004889684670024613421f80122f2a0f5c00917d9075e0048c28839300245ee417580122dba0b9c0090ec905be0048c18827f0024608411580121d9a088d04d01ff01dc01f40f78c5e1ed426440e38b0a18f44378edd14b2294c0d488b1138e35fc2d385d11f36389c3da88da81870f6c0d58edc815b16f492d848081575094411408d8012309c5d18c132c2a2d52019c033295502163ac95f280d71d6402786252759015e0048c27183e30441468e7e80ab0024b048c1e808f130c51140398012309c5f780732a02318a019d1630a4e0bc461b930f2656507200fcb8d16b22e8c71e803e802b0c4c41b8e3080130054042816f008e403401c80550012426412740158156005400f805715de2f5a00fc055073a0054386801f0465005602b8233002a00cc0b780471bfa001a019c015006601e407b8b5a80af015400480152b2e00760a98898801305bc0238033002a071c00a8547015a00240b78047006600741758b5f174e02e41fe904d1b0219cc02b91db0c2a038a02ac0150066087a01cc01d002a015c035903a806700ccaad80128067054c01c816f015a002402a8033179d0156619801504ca30cc02a80128073004c01c801d0cee216c0b78047015a00249b4406b90b602b201cc16f00671214517401f802a131200ec153002a02b40048bd30066007c600821f2aea00740884033802a02b40048bd30c42518a00fc015015a00245e986210e1a05bc0238033129e096c1cf80ff003a2d9400f8051027e015c0b9401f802a1d5488086fd003d007607f8621002a05bc26f80e9195a014400e941d02e900ce00a800917a618845d6816f008e355405c8b65074a137c562885300a22ffc3aa857d003d005608a800902de011c41c8033174e00545af823318663c2c7fb8094802b00e408a800900662e9c5428014807305bc0238115001200cc5d38b4300722d7c00a825912f6425453a8bda807300cc08a800916862e9c0b7804700720e0c035808480730454004803316862e9c01c8085022a00240b7804700d726144488bdb1fda3fe201cc033022a00240b78047174e0f1c1fe8f8f11222f6c2f58a5717aa49cc5eb40338c3200cc4488851074a18640198891109a04543fe808d02de011c5ad83fd110e19cc9bc4033806600e4355801280732534019c16f008e00e457180330b063fb49324033958a00ca01cc03302de011c5718ac516b500ce035801f007204545d78791174a2a0c004869900262064228885f176600cc8078edf03d500e6009816f008e045401c801f078e186443392c9019a217c00087c513ba1afc1d2824a807301ac30c837b10a61d840b78047007212dc234403980d605bc023883900723c2c55c8b46807305bc08a861906f6214c3b0803910ce0e0c0428485039101ae035861902de011c08a886703ae2aec4298afb07fa221c33980c32d89075e1d281d6847b217c00941d780d604540b78047298a160c11e8abb06f6075c125cb3916b62d9c1fe85ea847b0454433808d25cd01ae08a806b046a023412588d4839f073c14341bb837609e2103c6590025054e42d8012815f2d6c5ae939f167101de431801280cf00ac016833c807f011c5d0402187164d22009c02100262fda010c06716c600fc5fe80af17560f5c03b8bfb00422fc4549876903fe081c31c837f047a2df45f9903902a6453c5a3420780ee2fec0338b63007e2ff4a588baa83ff0f5c1c58e3d107e3fd432186411b2a1e3c35284450c5e10141524013802641720e1c7630622187209dc51711a102fe05f85068177392c059c2170386003c72a408f9e5e1db2033c013172a2174033406f816e02ca033c07717f62eac0378b7d070a449418f802117e22a4c5fe806717a25ae42fc8e391656437c1f882711d4e023c43783d91c4e361c09d406780ee2fec0108bf1175601bc8928bfd00ce2df41c28013172a2a4c07494ab22c618e4293932b2bd60bc40ea8b470b76221c7728a4314920f646aa8d67057e228c08d834480df004c5ca807717f62eac1cb806f168e0e3c05d9069007e2ff40ff853d135907fe03b8bfb007e2ff41cb8013172a02ec83485050dce2eac0378b47071e00845f88a9317a25ae42fc84231656))) (q (q (ReplayFast.packedGroup 6 0x22dc16e93a48023012c2008011175203862b7928c8023012c2009047035a2d6c008837b0b8203845d28759009e10843128579275a127480f8191177215e43ac85c10576126c18242cb836a154c36442bb8c4a10f427d8f8c81c3012c2008b5b068a06b45d88011208e03842fa88030d323bb45248a411c22281c6a682bb1062242c165822b03271a040c98f9c857717d46ff8f03273a062c538822a82631c6c1658adb0016236a070c4891d5a10842458ba8802306b45d88401009600445d280e10912124c7568ba881c3411c200804b01c205945d440e196b6012c2008c2f068a06b45d88011174a04c415d8bb51dda29245208a071a9a03842a18f030316024a098cbb5090614c45d440e190623c92008cb5b208e10040d6804b06f60044070813109062ea2098c625009e04c400c85c108ce1144278836f08f6126c5d3842b1f8e38ba278c5c1106220d417d847b092b054c57d44678b8215b45d884f30ea62ebc369836f106a0bec27d85b486df2ec45d786d3176a2bec6e78a0320c64452008c4010096189482381ad17622ed42448ead1752004424a846722f60dba24ac5c91bcd119e0d68bb1002211ec5d786d308a22d6c23390bd13ea322452d90ff171a21745dc8981064221b2233cbb50f221e042d94011835a2ec4200904700962d6c2448ead17521254312804f176a126c5d3883b0b0a290c5248d0d1e2a0044369870f0dbe2ebc3a9917b09e211442aa85a51c5e2024b3d8519025d00465da8401009600442448ead05f500460d68bb10802012c5ad84891d5a126c41d8a431a1a36745d48ba70b0a125425a8a8306220c3c19183250022169c71789910a2a119c6c18ecd0b6742bc21c436f9a062bea17dcba909362e9c2c2936485eb0bd417d40c38c86030a09cc7350271031e33b80c686d70dac1b740058f060012145c043029106c61cb81b080270a2c00941438286004a0a0c141002516c634880128b071a24009457f8d0e004a2b7c6850025154e32980128a97194400945258c9e004a27dc64d0025077627d8012805300a40ee42fd87420bf21c0c3810c2104e63d28138814b45a44d9409b8136149202cc0590149022e04590ac887b187c21e4549871649ea2a3c6090201133e22484ce8a7b1e1c626452fac620722295d4b7027d149e0eb96808a37075c2a940ab8156075a287c5fb27a514163a6936c825f00ac09744ef872e2c92078c39701e11166017845889d300bc49244e7805a23f226fd5790465136eaae81ea89af55f411944a58e7e1292263c02d0a350d561aa8ca8898b187c4d044b78e72324a259c7592bf112c66fc828681930324127416782ce096210dc2a10435127e624828689375a8c13c4499ac5e00fa242cca302dd11de9e7823288d336cc1434203840600fa229d57704c9113eb15803e886b40b417543719be60a1a169ccf7050d0ad6224927884db411c17542239c5a0a1a070c401208e088c02781ad06f60dc416980e104d906b6025904708020dec03c81ad174901e60278625026201e20d6c37b0802411c5ad81ad056a3abc44243758fea402215ac4010f9e40248a141ad86f606b45d48eed14860ad417fc86117190ad605c8859177101e6113804f05fd012e823840106f601e41c58bad00962ec415a8bb504d62e942fe80a9148235340d6835b035a2ea411388771766353c07781030fee37d42ea426b809e1d1c135432f81523b446da8a431496190c3208d5513ce4df43da92a70b010ad6200904700f20e2c0258bb1044e40242ff87f506b6381c89f41a3a85e068c21a404b856a01e41c5804b17723efc857404b80f20e2c5d6804b174a17f4182c83b0183030452142b580f20e2c5d6804b174a17f441d8a49140e290c686840106f619cc1ad8fd7020e2e9c2f3848904fe0ad421c8d35065e169c1ba88311e390ad6025867300f20e2c1ad8401020e179c2448bad174a17f441d8a49140e2cdc857427f974e2eb431e8a1e832f18dc009417d975a17f441d8a4b13ce29046a68a49140e2ea41ad8f9d24ee482470587dd0fb605f42b940e181c2004a025d047080201e41c5942506b6012c6f38bb48097411c2008079071650945d48197009609fc521404ba84a012a13fc439018302e44f740a18142004a03cd04708020dec5ad844f16c201e415a827f060a2d7402782ff0182328a17fc7471a9e09ac17f8a0c860b113c5b082b50609113e8238401285e411c200837b020e353c65183f908ae49921bbd52100250c165b2840106f6170403c830516d2411c200837b1d5e221a182cf9d01de382215acb650b8201e48238401040a089c65182b516ba124c7768a491482281cb5042b5a08e10041138ca30b8201e4060c0c109cd09fe200810306f60ddc1c58401082e172a0cbd04708020dec1c5819723722ec20cbc38b032e2eb20d2ceed092629046a68a1b25161fac3f682b4832f3cfc85741918eb257e4027827f175a50940398ba9032e0d6c41d8a41149635344f383050aaa15bc3578019034e040ca56819103490c160278759010a13c404c84891dea462213fc7592bf2013c09885791ff6223c22780188183100482387592bf2013c651837b018209fc18281310af23fec44791f7089f153c2a688252192570436387a711d90c16200904701822174a128b6525de172a13fc6130c4a01e442c8fbf16d5) (ReplayFast.packedGroup 6 0x133a022cf01056603ec04c8f53008a11cc03a81690b06065a022c2b31e0203ec04c80c30e6a01142bc87b902e201d40b692e51d0e133c26981df0255011604c96d108fe01140d4d56b1ffe0e9419f837281f71cd43fa90092cb2495407d959b095251ca061c73507062a540619121056605c403a82412da2514453192e5044e0c0c00c87f50ae220a2088c279035219cc08841a98352092413b825d046607ac0e4863904f2001c07782ad1ad203fa156c2650b0a294c03b803f07c21dac00490ff0e6a47540ba427784ee001a124c007049209de2a583b884bb152c0034249802a06a4003877f01de092408781c50bce1af435d860b03ce1cd4255882f0d6a0ab438542498082079a107c07707c106a627d800680831cd402041459e02566cb2c40ef8a4a154c03a401580ee0052068c40f099102860a081968123113490d4015802a10040ba8259007e09e41fd826502a60ee411986e7017225ec00ec23304f2096414386a508ae25143134015891600fc132877f002a144c890801c802b096401f827907f6099400a8ffd049d005601f8265002a007612c827907f606a200ac27903f60dbc0fa81fd04b200fc04881c9000e099400e80d1043e1ee403a80df049207ac2c2801501de0282068c2650122072401f819503f6001c22f801d04f208cc1e3878d0f1e0dbc17581f504b20a1c06d80d103d6599c30781058ade1782068c3fb0b0a17b400a80ef01ea032c09a8fa512c625844588951138e44d44bd943f26ae23e200ec77f0039005600a876b18b90246003877f0916144c06881050e6a448406191d503ea0244a38410581a2144c24580070efe04140ca820f03fa0512107ce1b069a0f941f38a98820b03443bf848b0a2605bc13c82591c360bac1b7820f02de0964132839f00123242068c2650916144c0a9823304f205d4200825906160a1c3bf8403132e075489081a88037006c2f340b1913a45847eb401d8e6a4c9c3814007893a079c00381750efe04fc00e81fd2242144a00ec513093a007413280b10392079c13b877f027e041406887350e0611440a982d507ee097216ac73512421c0c12594bf05aa0ad46d8425d83d6161474e825d136d09de152863d0aa904160e482a50bee075c082821e800f001c07f425d93021dac4414007800e034606885128423089c3ff41b787ee221a068c1e7093a04fc3bf817b02ea1cec1438279036e084480482590e56081412a80d11a0a08ca108c7cf0fea1fcc2d98279054a089c108803f074a44fa108c3fd1b0217fc0f541b78efe127409f80b103ce1cec10887cf1ee61c0c2d982271f9211240db42118e7620a438182b52cb107be3a68f7283cf01dc01f8009039b3c2c13c41bb8816130c1f989a904ed02ce36d8e4b1f86125c10880b2827b0b140dd40c388ea1c0a058c555093a1dfc1d380b10c7209e4132813f054a030c0e6816e81874964433824b152a1cd489087030e4211d415686a100ea09540738f9128a102c6132878d0f1e0e9c13c849d027e164400e82a5050e1dfc0618175051a368452c8945027a0bac3a681cd02de2a5489085050e0607540f7814f08ea0cec0588398839b115c7df8403068504f613c8287068a25bc6ed834303aa3efc890816e8187219c1258279054a09946a180c305d605bc004871903d60a5412c839f06de3dd2061c23502f6448454a873503cd00760e6849d027e04f40e4801d01860a540b1401d827a072424e813f0efe49641d3801d0466217412e8acf0695030e0e6813d0392127409f80c310ba00fc186817507d60e22061c34903d60a940e68351027a07241a1849d027e09e441a8265050e1dfc119824b074e1e3c3c680c3082a14c452981631a8626b46568397077e267c43782d50c721bfc97441cd827a072413c849d027e1dfc12c8195061605d46a180e910ba08cc1d3925904960f248b181cc879311f4af586ff03cf07f435041cd854a273c0f5413d893a04fc09e85e90b22075c15285f7043e041400481cd1ab6079c2f041cd8efe127409f813d0b22075c15285f7043e04140b7826509da0734382870909a23efc33983c889db127409f877f027a16440eb82a50bee087c276874b0a270e9c2aa44ed8e0a07bc0fa8175038e0c2c01f8259020e0de43628ea0827b15542898279106a12741528265050e1dfc43383a70f1e1e3431e85a5075613b418783111b42296452e88b113ce4e64317813d22ae10142b344ed90ce092c09f826502ea169c0b7800909da16ce1cf88848b4f05ec39a91d5124252fc08290c68b4b092c09f83e10f9e00242cd8735104a248486345138a2615560a982328a6335fc07b451387ee07ac13c82a504ca0a1c0618a6504ca1c643f380f68353115c0b7416382ea0c3407f413d863e09e41438457110a18bc6c385130a8605bc3f481a9082a23dc367853101aa0f5409e816312f5150e44287e90c5e361c26a453184f205d414388851b0e144c3e787e9035210542338c9c8a2718bc27ac857110913c615285f71ef2087a262d47d1b721d041139535021e173c759948502191276373848b82a60ee20d4c1ab0352028a233c175073a0d1480482ea874f09943c1824e87071314aff431796ca05d418b85f9265a2d7a1b7cc3904b20e0c175430595420e9a16ec73f09e90aee41d8a431a1a14cc9ac88a6835b202c289880e8323)) (q (ReplayFast.packedGroup 6 0x290c05c863a8c7f054c31f41098212134c5ae464d9486243c05c8ea917b112ce2598cb88213054c5b38b710002042471b463f97aa2f645ef8787269618ee7d78b908c6f14845c646359d6e25b2318d34b0c5701dc5cc4629864a3a02259c6d51082290c6ce8da31a3a12cc8314565a7321592311c677216222f2310c13f03920f0ca7b41f1832207c445b421586261b4c74493651272161c10a41458ac6051230ec83d148623645a48b4f0fa61774810878126a20664655403b8b0a3f9401d445f948636743c087fb08bd18665cc8b911c6e2e3a2e6c5c118ba10242e6408b8e8e022a268c5e917b617ec2688bc88c2f2d7c2c28b608c2b110c521435791de135407c8356872b0e54b5246138c220e142d345f38fe24ff22f8c5bb0da620fc5248a07148636744858d1d0be6132c33782cf03c6196a169c4c911ca17e441f8a431a1a367416986d30be21054978907e8c232de42fc8b7e878b06ac1e284328be71b4c41f8a430b8e34749b2870709a914be5e98ba716f214bc2018385148629046328b91276a371c03fd35d00fd13c627881d68bd717fc0e345d99ef219a410f45659b3a15943fd8d0d0daa34742ec45df8baa06441bb45d98df6261c18884e90b520caca7240bd8c5e261c05e88da86b321141ac45d5916e041c10291cf0bcd159672d85648b9b290c5208c6500fd17263c593430de516ee69193988ac318ec2b093528b6f1f7c07b402f805e00ac01693af14ed12c62588a768447088c54745a5975a50a441d93e30b4a2dfa2d3cba70bf22eb22d2c0ab16910ade46c8d9d056e22a21d3d52327690ade15b85dc87330e9c9f385a510ee0e622d2d4fb074a2e7a2b8cd9d1b46152468694930c5e4d4468e84d50cde1c1c9cc445f94923c5452188d908bd15b68a1964e8acf0c341e088551c8512ce72d87fb225a1bec20a448397ce12cc24145658ff610522a5c84114820c646c38885149a22fc5218d9d0daa1fa442b93650996135418d84e31176116c2188d99201e0a7420a453186f646e48234525a68a224a289cc651c062bd41af44ed86f61004a15836689cf2e9c5d98baf17522dd4b288b5a89a7182c268c4a708fd047eb4a8b8716a2047c60b426fa6b209ba267ca43110e3c2c6d189610d1512b626582cf289912ae1a2816505d512760b2904685030634140447f8ade177a157c47f093a1fe4157449d88fe24ac6cb447f894e480423f448b886e4124219439d873a0d14245441ba23e344c9ab41ad835a106a224c4d5099211144ae8463217900de36980370b0a220ca49934d0992132c24e8a03144e37346b885c3059e26044db8941223e112224ec4d5134e132c36985851b3a157c4c381c3059e116c46f86f10a1a13e2245c26b05d50b5e2f7883f1492281c6b88a41006e3c545218da31a1a161475b949309aa132c1679365223e1b7c47a84eb282e46cc28c82d688ff0abc62b447d88b628f222fcd1d0279051e0a384ba824b3a7c5218d9d1b46152468685850fc21f7c68e8f93046e132c264812501aa034c05244439b3a34344c38443196511362308585269a3664264844992ba23d220dc26f101d104634c89d0819f1a0407a80ce86c30d847f38047808e1fba1e5c313270a2742170c4611b0e524c2c28f931b3238bc04484d509922574497914b1c6e0f2c41992210d1d084639d96411eee0b841084147828e192a09ece791ffa1f4c844818d02790b3e18782ce8817076c64b43fb8912067a1f5d33716d10f261e48bac87cf0e6c8a6426b873609aa1f2c83d1dda571a1c5c38b002104f609e8ca487930ff45cb41bf837e139a1dec3fd173d0ee653586f8874f2e5c8c18f0a874b41348a1888287333fb45c9438d8aca01d21c4c38f16922d148498b3c86df407444383f706b60e14a96436786de30ec13c434d80123c240b7434b800e099410f813f03920f0c4fe8668869352543e3433f847a002210ac21509960d9c47880f886771e740f186f2860f12b439442d5a796220c0e58884855b021c3414277847a025211bc7e1046d09b69e58fe5046e220a12ed2671109092637886f90db20a7c2734241881e10442c041f990c200fa0f3c86116b1077e2b181990bfa02a457b87e1276e290c32186411aaa234c14d886c839f19cc16541a9847a09920cdc175017203fa0ccc0a919ea24520b8c04f0ea615b43128ff3206a3f720a2c67d0cf62204407967b24e204ae18382f48223054caaf410f94923c5452188d91b3a164425a87d3110a39e4339818d1eaa53a436a87810de217746529089164e0b144c640c3863e0e3413640998ea6106a022c5e90b1e02c2003c0070a25010685a8216802b16bc442400783ce054c1dc80c30e6a1dfc003801501f6160c3bf8007002a04440a983b90e6a030c07d804123aa07e413c823301323c047a982eb02ea0d140ea8077007e0ff465b8197128204d44af95be80831dfc003801502a60ee439a80c301f602640208097039e043c7808f530222011474380138b06065c0a092e30025011604c8f530e4e04ac20b8045077904ae2c18197028243740cd8378821f1cd407d8097013240241818827105215e436081c5028903ee3fa900924aa00642b892a31051030e0a9956d077101160cc83788083054c1dc877f2242054c1dc80150222001c3bf87351e0201144908041021e1a340e285e70352) (q (ReplayFast.packedGroup 6 0xfce0a98835064a0fcc11943fb80da04240e4816f027e0fec22044558b121bec27484150b5a34544b5444182a605d4119844102a608cc369846502ea114c1438279051a11542c4858708d6138c68e81db14060cd44858945115911963228aac88ab1b4c4c389811312280c4fa8a530d4a242c4b585ae88a70f7c32380d522b50fee0a98175027e08cc1fd84418f3a102e1ee81e31d250fee0a9813f02de1b4c1198175106a099c501890b06220c3c143827907f6116c23184e9025e22b4323865487f7054c0ba830d007e218402b43f3863a191c6eb438187be191c06a91c086af2cdc725845705921d8a133cd9d1a1a355468e89871eae0c7418884e9088216a210ec061082a26bc26c856908aa1234260406d80da2d7c10e8bd502a62f7c54586990701063e2c5858d031d08761c58b5e842f0f7c8b38ee4831f018420a899109b21194205406d843a01b40c7815318262f0c2fd8216831f01b410e815318262a6c0c78be5071620f46ca856f24a2099c5c04217818620ea0c7c15318263a7c061ca43017218aa036c8030d32042410e806d06ae085c061838b1079030e369818f148629245208d9d140e319470280c308a617a42fd8d55063a3d5c6ce8e050da6242c4d18d6f07e62dda061cd1d080205940614217953e2f142fd84611076085c52188310db21b5c6ce8d0d1aaa58ec25f8f57025d0d5e0a9869910062abc5e68ded18361b4c10bc5fb107639445218a4903c2076c6ce84431c22282c37d805d118626ac9dc418f80f6085c0c786d310763ad45218a491b3a384470284530abe16145058bbc831f2f9c54f8bc50b0a118474f8eb50a1e58ec521864501a635542218871031d085e0a9950d179a37b460d86d30886290c26f406d8212087403683570716042441e8a43149229046ca8d9d1aaa34745038c651c0a3d5c18e834107f61b4c7908ec5121611c445689a3122e35bc10b8f830912108459f43fb8b822d342418b8314122ec21abc1531836054c3698aaf0b820e2c41e8a431492290468e8a0718ca242c1fd89870b121c1c2b79251171635bc1ab43fb82a6189418583f3171501b610e838b02120fec03644bb9082290c68e845287f720f45218a49148236546ce8d551a3a281c7028f5707f61b4c790890b08a622b424d43fb97ce10fc75b88ad176101b60a9843902a6042460d86d317de543423b821d1082290c5248a411b3a34744c38a071a9a125c76c830b00da08ec1fd842080db054c3698aaf16aa576c32d806c88a720ec5218d551eae367475a896b082a1bec9b2831109d239d464b421d821208745ae85fb097508765b3810916d208742738401107a290c11e81531aaa36745b894d516ce000453984530b3a1bc2273c60b07e512ee11e8452837f325c85e82a1037d114e0a98b6716d22dc441d8a49140e3b145218f211aaa535453b800127f229ccb65886d110a220c67d8647053e1cba10ec15316e229dc5b086170bde3a7c8db8a43149229046868d55140e35343168ed913461e7433896ca821304240e48175043a038420082590616114a259cd091965114e307845309660baa229cf79043e08f40a9813f02ea08cc132828d25850fce0838104843b04240e4817503d6161410e8259047a054c119828707d2114a10ec109039207ac10e85ed043e08f40a9810902ea04fc25d82eb03c20724119800707d20fcc146886d14b23b7c4a286f70b4227ea10ec23d021207240f5858502ea04fc00383e9043a10041f9821f0c5218821f9c37b00f20d14175421d82a604241f48265000e07240f5858502ea04fc119828707e613fc175821d09cd13fe0a9821f07d2001c0e48585027e08cc0f08d170c420ca474943f382a607ac2c28233050e0fcc25d84e784b2114e467827887e707ac1758453138a09e40a981e10b0a08cc76c84ff18b229645298edf128a48546bf86f7282e116c1f9445382a608cc6aa8c5904f104260a9869902122a2c5af8bd517be0e2c1c0c64d10790d060f0907b148636746aa8da31a3a3d5c18e9381282e10542748340813b054c6d18d0d1b3a304c5e68ded1a3a054c5aa95db123e445c659916f013a490c28c82a3025d0dd641f8a411a9a3b64236426794122eba084c23d02110926124886c8213054c08482670bd217ec1ba8f79179a2f0c22980010daa39142598b4086eb054c2f7869900f659fc23b8be522821e1c7228b450936316452c89510976059c6b7838108062742133c10907160dd4000863102120e2c13383750c1e12cc30a437582a60dd461044b38e82123e664848f02090dd60a98c13155e12ca133c267000204241ba8a9b181a2f942c2843f107e3fd45218a4107ba0f7c6aa88d91a9a3adc22284150bc629ca1bac26700020424325864f06ea00047fa83d709cd0dd611383751fea44fc20b94c48c9f00044208a431b3a54bcaac827c8c97000430a8ff507ae12ec2734615800220fc7fa8a4307ae36745d984bd167d099e0a9810917de3084aec950d02a610e40a98c130d32099c3258ded179a18547ea464b82a659145c584bb873601e2133c15318262abc5aa95db1082099c6258a430f121e2c1878d9d1a1a368c25d86f50c96168c0b089fa821304242f785fb16c23de45ae41099076290c6ce810916c2185c0a98b7116d62d9c53b8a43148235546a68eb71db22d6c8c0896c8c77) (ReplayFast.packedGroup 6 0x204084409d806e012c0a9800d006e135c5218c090bf2309455780790ae22ee203cc15316e22d942438b6c806f054c01b8bdf17aa2d7c006807197b652d45d34037806e2d9c1c58070808316bc222890b1b4a048448986df008101c60a9806d98260166061883c806f003434c805902a64b9c1c5883d148629246ca8d9d140e381401b806d296a2bea036cd551eae2ed460b8f210da6242c456403782a64b9c1c5883d148636747028a49140e44346128c1b00da3c2c441888508be1b4c9de890b080e00dc4534059801a01e402c838b004a17ec03894b5174a134c24d40718bde13445f5405982a601e41c5870d001a2abc6128bb9107a290c5208d9d1b4634746328549292601645c595690616156c6b78d87223e13240448415122e4a4410c405982a600341c58c25177220f405e8c21148636746d18549149238445578699013a038c1578bcd00b201c2071c153107a2904a498a491e2a290c6868aaf17de11dc0928eb71f26113444192db09860aec4bf409d82a600341c5883d148636745dc8c251b46152434c879301c60abc2ff8bcd0bf60272071c153107a290c68e8da31a1a2abc5f784772a1a051a05ecfed08bd01e60a9800d16e22db45ad8791017a0dec2009047071e01e42ff8b5d2a4a01ec30b84610a1e290c6cc86451b3a355412440bd82a62dc40068b6d0f2220f45218d5523be4daa043c08724e206b2036c153107a290c6ce8e051492281c6d1910d184a306ca5d88852bda220c369936f1d8a063429d844906b244b44d84057847a0002018c83f14923c545218d0d1482161475b826f21020dd2006c153001a09e401882a5046605d40e4863d1b42296476f823d04ca001c09f805702de002449f8e0f1e7e16cc10f82eb284a07aa02bc153001a09e401882a5046605d40e4863d1b42296476f823d04ca001c146813f00ae087c2fb85d9004d015e0e484f104f23de4013c153054a08cc1fb80e303d500360a98031001a009c5e98b5f17be2eec31d80a8804f00c402581530062003441180271826539c5ff8b67107e484c0364027806200344118027004a054c41f8a491c22290c6d18d0d1b3a2abc5e68ded18122ee42dd8d1d141658ec82a844310661b5c010812e804b20fc5218d0d1b4635547ab80251b3a00bc25d402590660092013c15316e229dc5b28b5d0c7a455459584610a1e290c5248a41149609c4000879d0f363b9441888350b12161c6868a0718ca279c72885ad22ae05744d18445004e2da426a8b39268a2a345ab400d8062012c018800d16be2f5402b815317be2f4c54580bd17ae20f45218a491aaa281c7ab8feb0b8e268c3178ba6817b3de40eb4057801a2d7c11e863e801b054c0188057001a304ca738bff24264554036cb99148635544308a72801b00c402b800d02a617e454b8c090b4e075c1a08b49010202ac60086110da60c2c026891a801b00c441f8a431b4635546868057001a055c0a9883f1486368c6868aaf183630245dc93bd0c5e17c2006c031107e290c6d18d551a1a015c00694d11eae000499b822302c620fc5218d0d266e088c41984ba801b054c386803100ae12d45578bb900da003407c406d907e290c5208833106a0c2c036815318123534a808bef03821ed475b80bc82af3d5c0ab967102c7009425d4157907e290c419883504cd042654b83411691009641886d9004900ee11e8a72801b02040a98c09107e29046a695012a1a2fbc3da803b1d6e3b6400640258dae00940978253067103e60a9883f1486368cb388a491ace34346048b552bb63474114833520ee502ca0b80d50dae41544388029053604ba036d33702a620d4419883f1486368c6868d9d005e099c60485651841015e0a98b7114ee2d945b38b2b0c7a45542fc827100021e745218a491496355450389e710de455c02b83db0846268c1f58b6080af054c5b8863d1496279c2fc9157148635544378a49140e34345b3879d0f0e00041388a771006031c5b0933716d23b144d184c924d6055a026c59f0b2a4bfc6d0403182a601340368109006204fc0b786d3039205d411980570b2616744c08a531b4209e202bc153021201b411e8056809b01b40b1403180da04fc084816f0da607240ba8031043e0f0c02680f908024eec2c280e103d503e60a9816f0da608cc1438699100608242c4858701f212cc0ed84e30426078c22a864508d5084e1ef8647137d03e60a988030d320a1c11982090b0a07ac2b785870b1216641f88f4304b2232c06a879d0f36111409788ef1a3a084c4a78f2d06be062407c42098da6110c2a28381130248ec969899b140619144fa879d01a633cc65981db0439013636981c9009a20d419183251a3101360a986d3039220d42218a0319e6266c11982871006013474085a90f3a1e6c45888ad04f101360a98311061e20d436981c904660a1c34c80d506560ca427e92af0c8a29647ab821c80630424036816f039205d409f83fb080200c4026858509ce07aa026c1530da605d4119898113ea0cec0a9823303921b4c4c089b7004a250452989f5130e280c48e840106a212d40ba8803009a4b4c1468f3110d901360a986d304660a1c06a80d30662111437a88c5126e256c2d184e9009a36841c9904104120be4126403182de054c190832506460c4418788350da607241198d1907e613a43ce90510061))))) (q (q (q (ReplayFast.packedGroup 6 0x143424488dc81f3054cb21845702b502f640180f9107a290c6d18d551fd60f7c5d68ee500fa078405e40f9907a290c6aa86d31b3a01845248a071b2a14d407c8bad080e148207cc83d148635543698d9d00c229245038535017219f43178fbf05fe2eca071c79b0c823b9a05dc86127f102ce54f8c0129fa01cc5f3883f148629046ca8d551f2e394c7ab87b5016620d441f8a431b4636547cb8d551eae394c20a88d703b60cd4418847114421ed452589e71b3a063c0718f19057221a42ab40b39a9a3b64270408da41e067a045c1531836242c2658ceb098626a46109595017500e636989870abe0c440a98aaf17de01cc01c8ed90ec501f641e8a49140e3b145218f210da636746aa8061149a22fc03e92a7080e3a9c08b848a80fb1b4c4858ec50a6a02241ed893d11e63b92030c79d10da0a7c3794059847a0164000802f1eca1a64006859100c23b9c41e8a431b3a35547028cb11f0e2a94436406180b200bc0068591153e2da460a883d14861a64487405982a600bc60d86d316e2023411d8699107a292450380588043054c3698aaf061e076c00b8021066a32c437a815d02750166762823d02a6306c41e8a49140e242c5218aaf2b2a30844578883110a06343d789a7114e242c2658ceb11b202cc0e14037906a0c6c76c8763098613544d484eb09f2111a017c02500fa01640068025005e01f403080f9047652d43c88c4f107a290c5248a411b3a355478a8d4d191e00dc04581df1749022ea5a8bac806f1e4443683df26fa52d411d8591096a1d1c0458073006e394c238846b088a105449e898f05ea3ea4408880b03b61a743e78237110e09b46e0818916f6235c2e840378f2200dc4e98be310624614408934d1db21f8409540f9847a1a6403e802f10060094006859101f22a6c8a281531006559c41e8ee725b6290c2888d5526fa2a1cac240f982a6200cab394b5107a290c6ce8c8f121e2eca030c02f10060094571862b00c2058c012802f00fa20f45218d5526fa36744018ae3001a1644a5a8791189e03e48b4886d150e0f7c2358445131e043c09085fd033208dc33e832e821f20f45218d9d1aaa03e40068591096a3ea4430915080c3054c0b18025005e01f441e8a431aaa4df45248f151b3a200c00685912ace58445398c8f1fd619042358061131e26a40c08c0d021e112a0c0c83d26a2290c6aa8feb26fa292c4f38a491ace367430e82b703c20afc7d492ed0ac617f433e8d7682c701f401780250d3208f40a9883d148635549be8d9d100600342c895672b0a29cc64783df150e274c28a92db04fa451203ec02f107a290c6ce88d9047a054c60988031842551c03e85dd1cf23ff41628539075a0634508415b82a62ee45d196430acd04966328409146e221a017c125005d055e41f84b11486365405c8636829b2eb45bf84030d49051e0398b9719c62e34b4481ff20222a349f3412580ee0492097c4031c4e22146c3818b0b8a141a092d4c5047a00047f7402f805e08ec012806d80ee017e0a98bb9155e2e8cb21830d07823c2c8268d87016a39c451f843305821e5449a82f700b6017c9cd91ef052100be0a98025005e01b2084c4030c4d00be94d800d004a1c342c8808d028e015c017883d025e04947738a431492292c7fa86410c8636746b389e707ae0f748b48b3f082a078425e82bf143a0422017c073107e290c6aa802f18b221ac5418ba9175a1904071414782a60914046c699004a00342c8808d00ae04be41e8ee7148636746aa916918b23d5c4368b3f27022a1a046c153004a2ee403b808c824b164441e8ee7148636746aa91691eae21b41b480f907be10d42e9846b03c217f44c78fa88243555c7d441098572160207cce5327022d22071c83f14863554436886b02c23d5c5208d4d18ca368c6ce8a87082a11ac33b91d3059e038c37982250671038e38c8d81059a076c46b814d1db2204a017c073107e290c6aa886d10d605847ab8da31b3a00bc0718b4503c24e045668fa881c720fc5218d5510da21ac0b08f571496279c5208d4d18ca367407183b9222e1bc40ed8327169220c436b8e531b021c6476c88f9059a204a071c1610a2a2a1c2358677131e0fb417140d5974a28245bb40bd82be058419e409d88124e14292402582a620f45218d5516e200944368077298901e62bc873f05b500de0b086f31f0e0a7c2e9402582a6015c5b8400d82a6003401280370721009e0eb8026806f00dc0a98401004a04fc119800d049e1e440e4817504f20a341a2839d18b60bac10f83c314b2374c76f88b10bfe0cc437881eb10620a4a01bc153004a04fc119800d049e1e440e48175050e00dc4bd8a2704f20a3462d8e9314b2076c0f18edf116201e4038d493147e01c203cc70700f2191c06a84530b560c4422d84ea80f307a422280a508c6034c2d5407189aa08dc6d29184806f054c012819b046500960a9800d00e239840a9800d00e200dc0128c1329ce2ffc5b38c0f181617e475d81811d6a290c6aa937102a6303c52589e71826290c6aa886b153611140ad89931492281c78a92a904e233fc9a887c9059249c49128284804b00340388037013a012c0a98079004a17e4794407182a6003405e8b5f17aa01c45ef40bd82a600dc05e8c1329ce2ffc5b385f91c7a2eba05ec03700960274006803700f200940eb88230bf2) (ReplayFast.packedGroup 6 0x22fc0848259004e17ac07f4027804e0722026c06f008b01148ac8b65006a0134022808d006a02ec0388a9522b22d945d683d70a0a051c1038071046a2d9439a892101360ddc00c8141032e08f403b8f531c663312022c06d025600d407c804482bb38f411480c7175103e6036812b00e200d411a806d038e01dc0e9930c80db00d40ae8045249a200c11d806c808b011441f8a4300ee3554a8480f90c7a046a0aec23b10060574036924c82bb00d40ae814780ee01cc41f8a431b46355407c80b9028d0576038873516660ddc2a3404d808a013205dc1c7102d013641f8a430172205a022c1d71ef2208a01ac035038e03fc01a81c7102e200c03886e7008a00d402681c7017604ae03b812a82af07a40ae40bb8bf218f405d801e809b2d7c64a8a8b17a62f5c5d3815716860f5c9f18a43149a3b946aa88bf0c86190434d86a729a23efc7b88a0e806b011402681c900ee0a942aa863d02de05d4038874d007e0d4c18683cd006a296452d915b03aa284c069935d0b8e384c13280090db6115c89a81ba809b200c03880450e9a01dc02640bb907e292c4f38a431aaa343403886e7100618f45958d5d04e221bc8ab82a301762da45ad8dd1277a25b42648a0f11ca145c0dc40bb9486355431e886f1496279c8ab82711a1a357446c83ab245a26ec5d888610cda56c436d87e30175055e41f8a431b4635545af8c9515162f5c5d3822929a23fac2e383d703fe4ef431786410992283c47282a114d905562fc85a701562d7c64a83d716f20dfc772404d847605546008b6517a6456454b83c9172e38cc5d689190172265c069897b14864d0c1b1804d107d055611d81550bf2169c41180ab09320c5c64a882107ae1a8c8084155907e290c6aa80f90236585c02f411b992a02e45c840bba52602ec08d89b10b0e26941628e54808b0114037c175054a09e407f83fd1b0201ba08dcfeb0236076a05dca431aaa3fac05d40d19e7e06a2022c045038e01dca9894c5171a29fc5cd8b97167a4f8c7728a431492190c52a8a07277a1c94acc40bb883e046c0688414808b0114039883f148635540aa8b6516c203e405d871882ab011411d880302ae0554430805e82af0114039883f148602e403b823d0d85055602e813b1f7e0292022c08d00e205540228b5d16ca02a45218d5500ee03e65ad8b65249a2d64a6283332a110116038808d02aa01148ac805d143e016c0548a431b4625842e393bd0c5e0224497807701f10116038808d02aa011428e8077203a113c0ab404580e202340aa804500ee074e5c68a7f172e113c0ff959882ab1d3423d86052396098c3e3815523b201d40e982611391078611e80a483b7107c20a4045861a0f3405c8a43107e17a403981db008a041c0588639206e03348ad41db995e260c066863922b504f622b8fbf0502392a038c1e1001615540ba8279049e04fc3c8840b051a3a4c0ed8c5b14be22fc52d8f1500e224a40f18a130279078ea4983fd12ce3ff413d40858af21d640278085087a40d47c641e1801615540ba8279051a0a1c2aa813f100603fc18680b907fa25ec4439347110a265c51f8795058207840f18500827b04f40d4406f8c5e1554143830d01723c2c1fe904d129e14fc48c834300de141a0a9c85727921322068cfe506ba220c442867b01a100760a9801c848b054c21c423782a6427a119c1530859007e0a9801e8453054c214422582a63ba210ec153283908660a996968427054c886420982a6544a0f4c1532ad1077e0a98dec8387054ca8641c182a64e820d5c1531d21067e0a995d88337054c28f419982a655ea0c7c1532835062e0a98e608313054c794418182a611da0b1c1531d9d05760a982d882b7054c144413b82a65402095c1532a9d04860a99594823b054c293411782a60d92087c153293d042e0a982aa81b3054c08540c382a6146a05fc1532c8502f60a9956a8167054cae440a582a63082046c153049501760a98c1a80b7054c5e6405982a60fd201cc1530f9500be0a98c1280431e742cb40179aaa368462c8519236e3e4c9de84d5136a272c3cf805b0c91002e0a9800b182620f40618b668017054c017800b25ce20f45218017183602e403b9504802f054c017800b00b220f45218d9d1c0a292450392e71e520034369890b15f618bc00b82571106221433995011fae55a200bcd551eae3fac4d1400b82a60164017800d0b22200c0058c1b16d202cc0a98c1b17620f5c54f8c01107a3b946ca837d06fe14845a68b8307f250ba005c059005e003441e8a431b3a38140a9883d1492281c5218d551b3a1b4c0058b7116ca2d6c030862f111614d2005c153107a29045248a071d8a1b4c4858d4d1486368c6ce8803017a30245dc862f09aa005c0058bef00723cfc2c5858d004213aa00bc83d1492281c76286d3121618bc264893509aa272c2658a4d117e290c6d18d9d00b601741ea81ab1eb207847078cf1066a1e84167843b166d002e41e8a49140e3b14369890b0c5e13544738a431b4636742c8800b287224cc7ed400b907a29245038ec50da6242c31784d511ce290c6d18591011a002c06c8016811b170441e8a411492281c76286d31216135447384cb18ca292c5218591014a20d499d8229011a100c44280bf023902360a9808d171502960a984451b3a261c1858311059e2e2c0528459113a)) (q (ReplayFast.packedGroup 6 0x1b622288d305aa203a02fc83f148635547f58a4b13ce4df49a8805f17064f2c7f28573011e36da02fc83f1496279c5248f150fb233fc6f38159028a09045bb40358412017200ec13b046d00360048073107e290c68682231aaa0c745248f151a8a2f8c602947526fa021c1ba4009803a1004004870d001a05d413c8467068a1f3c3fa82eb068e44fc20b8f0b007d003600e84010a620026004808503d605bc0ba8555016a00742008351068a09e4175800d006a087c249805f039216148db823d04ca001c36d8c5914b2271c50283a3247e1c7c187852d08ad017e27d806c801b02140ba801d068a0bac00481eb050e155405a86990802003409f859100be087c11e8265069a243c501408581a200245b08b69016a1a6400e840106a2200c0089047071e021401a8b5d09263bb42fa819301ea292433f8e11277a08aa042c01d00220e3c82380d100122d845b480b50d3210041a88803001a2d9c02f8b5d07ca124c2fa819301ea292433f8e11140e3b14115405f8c36017c3ac843d0cbe021207ac5f501e903461c5801c816b002405a816f03d60344152410d80e604ec291805d00b603d60c981a480130074200800901ea12ac0ba40f580120074073c49d0801002605a801d08020dec11e800905d22212062cd5524d64d7429a40b580960072023cb75153a184471e40358e9615e4312805f0842013c1cd854f0232570403a81b502e1007e6aa88bf021a4b1a00ec077016a01c401a801f02ea0074023821f02f2155401f80b912f60c3439a8699022e039c0f581c90bda16141c0827907fa4d1c82680f51e15011e2aa803f017225ec39a8579018a03bc13c83e107fa4d1c3e782e52cc1007605a8175007e01c400f801d008d03d6a4587952321011e05a801f02ea01c439a8035022e039c0e481eb0b0a155405c89c5043e17b49ce897b0d3208f4132800704f20ff4785948b29361fa40a8401d8fea155401f80b912f6253c1e687350e1a1b9c401859b03d651dc12c8409211e027c07a82791c0600746c382bd008d03162bc8555017225ec312827907fa4134a45867321f102d603b801f006a01c43738803016a49345ac812b16b6531407383fd16c2493453b8b5f087e17bc9ba8ff5148629045268ea71a1a355445f80c51e9a283a062cd4d249a03745b08a7716be185c21f8eb70c5a3b6423685d720cd02d600f803500e204f40628a1f0a4654c405f83c1209a3c2c7c9830d1b0e02d473884330f2a2404291869901ce06bc64a81810835031609e8035003e01c4a62814701ce01ec41f8a43017208f406240e7952a13ec30d81850b72448495f80e703e5051e39a86990af208d411e80c5017225ec521883f093659fc1fe8e7108663c2c3f48d8705ca05443e78efb2935031653f8b9117262e340628b9c82833adc456413d806a007c095c07102371cd408bc60f091d03e62f4848e803f01dc00f40c5887e17bc9ba8ff5148629046ca878f1aaa3adc2d7852080d70f5c5218a491aaa368c5038c591b42107c7c985190ba6057c19b830f06220d5a022c0451765017e2bc806a802f005c52140458db6242c09e401f808a00d434c801f02ea05bc0e4805f007d02ee62e93851fce274202fc555017225ec1e6830d04f2114c1fe8f0b147e10cc6c387ed0611007e02280350d32200c02f80c500f620fc5218a49149a368c70888bf003e02ec926401f907e293445f8a431aaa3434a628ff5003e29dc5af8b6916b62d645b086170c5a4ef41fe80f8803f02e400f40c580be011401a80710af21d2c062924d143e32542919531017e4dd41e084ce818b53140628a7716be2da45ad8b5916c2185c1fe85ef26ea3a9c7fa8a4d117e3a2407ccf4d06e90316a62869900e2007c05c897b148620fc2f4849b07fa413478584310ce61f3c17282cb28fd007ea628b8d173629fc5c98b91087e17bc9ba801f236e3fd45268d950c8e22b414e88bf041a05fc9de830880bf011401a80710dce200c02f94c5018a03e453b8b5f16d22d6c5ac8b5d07fa3f542fd8ea715fe29347fa8645117e04367a68457141d03e64018035008a017c062823d0a3a53145c68203173629fc5c78b910e462e7400f883f1fea1b6c3228d950f1e33ec24888ac80bf15bc926805f04764a340ab40c5818a2d6c5ac823d27f23c2a062d4c5008a08f407c883d148629240628d551b46046c05c8a55140e0c746718b9b173a4ef439240f9847a00d42b7883d298a00d430580710e96290c05c8a550bc21c8c3bf870303de380c237810c818b290c52480b9140e2e6c59e8607173901160228077009b09e401f833f1e15011603b803500e20e0c2c886990dce200c026883d148629346aa8961117e011453b924d16b62d645b08b5d298a54244368f9307fa17d490285191d4e01be1488430808b293445f8a491c22290c6d180bb008a1da403740bb80ba287c02d85232a6202fc02f82251d123e4c73885f5236e390c123889e80df290c05c8b8d1736005c5c9406d830a07bc95f404d806a13ec038860325ee15bc066928d1eda4074026806d03de01bc5b48b3922522d5a037c117298a3db474d406d8f8e05ac40d404d89f6180c2c7856f25ee03142f040459486292405c8a0717362e3c5c987231c322e7201ac045054a05d41438555006a1c3403886e7009a072431e8279051a368452c8a5f128a) (q (ReplayFast.packedGroup 6 0x1a640088017153e2e0c6c68a08802f0f5c2008eef00d233fc7728a43149229342018d55140e22fc53d80450f2e316200ac00d080200b402f8009154e36340494011801a00b40048bb1176a413c002823d2d3d00360018009001a00446a08245249a287c02e928f042632547778cff110629240c68405140e00540e18523236e0b5c6b884ac802b00249478cff143e49347778a49140e19cc1fc81070c1e0de470e85e4802300340018009002e039c242838b00222d8453b8b6d234e2d7c74f8069236e290c6aa93710029005e0068351002e20f4015803500061a645218a411b2a35549be8029153e2ec45eb8be726e20502014ca431aaa4df452688bf1492281c78a8da31b2a1f6467f888300820f5c6d08c59277a019c28c80451ba204ac45681cb0051010667f8a43017235546868a831752126c5d3862d010d00d600186990012305c5538bb517b62fac03291b726ea10fc71e8a4d1b2a191c45f88ad1f264ef4184820c8057002453b8b6916b62db48d38b5f107a01a467f8405148629246aa8f15140e4dc46e880408053242c85a84c72485005e0708002801b00240148009001a03445b6400d8b220d4400186990716003401a802b07ae005c41e8a43149229346aa8da3140e22fc9be8da118b2019c28c804509723d8a022c3d7147e524c3ec80450ba60bcc1e940178716002c3738009182e2a9c5f5883d00d6005a015c009006a2b8c1c5802a806b0e2c0058003107a290c6ca8d551b4602e401583d71b42019c31c86a507f200d2022c5d3042e20cc187871712162b6a01ac3e7257d00ae41e8a49140e0d445d8823d008900361c581590161000e0048003049e05bc3ec85b30012000c127816f0fb20a942aa828d04f205d400681c9004e18f46d088851106296c1fc86731e2a50bc928842f05e60baa006c3510012093c0b787d9028a0a92001c04b001a017c016802b00062a5c2d28d950299000e025800d00be00b40158047000608ec0aa883f0962029c6ca8093141202145d8402d801207a401a402b8012012c006805f000600b403980f7107e12c46ca814d0cee4362001c0090096003402f811f107a290c6ca8d551b464df400190d9029a3fac33e802b2796524c5ba402d8096003402f800b04761424016405f80122352016c00d0012012c41e90d91486368c6aa8d950006053406a867d0bfa024c016805e81270024b4a86a51769021667f8de7031a20fc5218d5526fa3fac042802da92600b2014c05d251e33fc03b80be803b300c3c18c04801b0d44004809900520074049800d096a03d4aa88009009601cc41f8a431aaa365407b94d126fa05f49a684690f2e2eb44568bd2803b002400e4093801255442c8804b001201cc41f8a4d117e29247088f15148635546ca80f7015e03d4049817926fa051c54b8bad1a8a0bcc85a8e3d07a6274a0a3c0090e3219dc1b891490b6e1eb2057c04b001220fc52688bf14923c545218d55001612d40578a97180230145d68d45169246dc91e82f31c7a0f4c0d640af80121c640a38da1229100a604c804b001202c40578d41249a287c8ac805d251e084c64a911d22aa33fc44185f9148629242b08405080e19ec6868da31e2a359c26a84c90b764e7c01440af820e012c004816b107a292478a815116ca2db48d380ae82a3012c004883d1486292478a8d551b2a0544a6881730f2e1e640ae8a97175a35145e08bd3216a1564456415d907a29245038f15148635540ae931f110a220c1fc867306f238742f3416b801205c48d3816a82e305440258009107a290c5248d951aaa3c54a68817326fa1e5c0b88a97175a35145e990b5110614cc4564171907a290c6aa815d02d7220c339925082bb00240b5914882a32cfc5a48b4307ae15aa058c00b00123f5c33980b102ba08da058cfd7113a15340588dfb004605420aec00b0012472c31c88831dca45241eb91a681330d44025800b001208ec0b88093096a026400e800d80125544025800900e620fc07b800d02ba1c6431e91e8801b012c0068bd282fb1c6442191e882e700246028bb5245a2f6a07bc00902e62faa049c009021a554407a804b00e620fc5218d551b2a4df40b9934d02f2024c54f8bb1180253f407b87ac8127012c039883f032605f4a49809282f32f047e98bc482e7012c039883f148635549be8be3151e2ea47f594930c5e00aa07ac009182e53ec5e480f517d505c60258009107a290c6aa8159285e0fe444282131a8a45248d3816ba45a47a20accfd7113a15340d141578952595a0a8c00902e6433a0a3c63923e905161a18882805300a41778444827b2ddc2fd8b788233129c39c8e8704d2179a016d37d1fd600ae9a884d524da1112001c02b005a000a043c7d9110606345218d5526fa29245038f15010e04ac2228bcf0f2e46dc55e89b0810f1f64441818d12e2046420982c92cee021a093c83d148635549be8a491e2a368c0a2406d99fe1f64441818d107a290c6aa937d1492281c78a8da326e20c7409e830b081e3384453812700d905161858ce100d904f653d811902574df49b8831d088904660c6897113b20ab420940d196d20014932406d8fb24f2c03640b58d0210344434085907e292478a87d919fe02140ac840f00d9023e0f38b6a810b20fc9a88a49140e3c543ec8de702b21c6433e8145088a26c44c982c90509) (ReplayFast.packedGroup 6 0xc14a800a80c3088c545405f97ae549c40f40478fb24f12005c00b005b54c40168a1e8017002c6058baf17322a6ca61804199fe20f457f8a43149a012c6aa88bf258e115c7a680378a32283a005c00b153e2e6c5d892dd078e20f457f80471486012c1998d55065a4b1c3cd85d28017002c369883d148629245268d9d1aaa281c45f8e0500c23b1401b8049018a010405a85350586012c5d3404997262e34a998b911ba23e4c2f7846c806f000c41e86d31492281c7628a431b3a35540308e05149a22fc0058037018a010405a853507a23b9431c944b0091012e1fe8ea680932eb41e48ea680832ea45f183c707fa28fc2084037800620f43698a49140e290c6ce8d5500c238140058b93171a3e4c29a83db1dca18e4321944b172d00ae6ce89871a9a007e18c86d3140e125c18d8ed920fe3a241ab847d006d005e27d944a8017010400b802b203a002c6058baf17322a6c00f400b808200ac80e80170016012c54f80491761012e020802b0016407400b85c1107a290c5248a411b3a35545038c651c0a0cb476280c5009601540238b74801740745cd8a7f171a2dcc005883d27ea0f8c5218a491d4e281c9c18534805701042e09531005600f434c883d14820156204831318ca02ea022cb9b170610241898c6529da4d146c3804480972de4a9383ca805b00b4785401f97aa33fc41e8aff148629347538645003d01265eb8047878e20f457f8a43149a3a9c3228d55117e0cb48268f0b147e2b44218404181c2002400b804100ba54c40179159192a17e475d8a4d117e3a249ae85c7143e02fc1e2825105a5010600b883d1486355401480350006292450385de8077097c5cb855d171a126445189cc806b539cad7402998025124a344017802e00a401d805d2a62447401a803d021e46d201dc041005220f400b8a431b3a180c27d85b508a200ec5248a07047a577a020c017006b180c27d85b9006a16d2014c0170052017401786d32a621a642e0883d149229045038c651d12242c020803d06264034022d385114d0106001802f107a292450386d3121654c47448a4d117e180c66f804104765a141df8a1f017e016451f8cff08620a3c1b64041800607dc0f6940d071900a611d80170c0613ec2dc85b5005200d441e8a431b3a180c27d85b508a200ee11e80011eca30b43788c7e806b15bc0e2847f2aaa065c11e8f5303ba0242014c00b1719005e2e08017005600a401a883d148636747028a4118ca2924503803b18162d2c1548b8080773554196803b18022e0ca7680e324d64d7418993450cf6028a01dcd55065a03145a482a916fd00d641e8a431b3a38145248a0717362dcc59e8b971732293c7f285c71346190c77283db171900aea989159007a043c41e8a431482319403f8884805308ec014800b078e005c80e883d15fe290c5268ea71b3a355445f8e05258e10c42198f4d0a3211144064029802e00a4001801717622ebc5418b7529560c4c31c802b07a23b92015c83d148635541968a4118ca292450380c50a6a4e145bf4029973629fc5b98b9717321b4c41e8a43149236746aa8a0700c2242c7f289a30c8600ea00bc01700ba00bc8ac86d3107a29245038ec5005600a2016c23d024100aea98883d26ba29245038a4311b20d4411d823d0115005e00b8029800607c46564017847620f45218d55002e00440054017907a292450380031762177c5d7401594863554008c057258d002e3008b9b14fe2e64401807c80130c7c001c0090006002c0ba801106f610041a282eb1f4e0fe413b88848023005403886e7001600440f58009049e09e40ba82870aaa000c3868259073e246c352894512a2189c99a897b1aaa31646d0937d269a524c00b401580e200a411e80148053002c001873b1b821f3c10740118012002c127827902ea0a1c2aa80030e1a004412c839f00e20c2c48d86a50dce25144a8810912f6355462c8da126fa524c6c39385002f1e5c0af80a28023002c038801105d600540fc80090016093c13c81750aaa02e4975401180060024008401580161554004809500a9002e0018009001649345ad8b6d002e1004823826b0bfe2d745b08eed148635549a694931f2600542618b67135215f415b808e804b524c1ba4017907a293445f800b002e2ce40148a491e2a21840124029801600245b68b5b249a172c07694c511024312012c00900162db45ad924d27fe46944a140178012002c01280150bb6097200ac00b000659043e7807701d900367fe81e08017000c0068015007a0e2c004928f001620f45208c65143e100c2ad88851ffa08143e780a5294a21840594015871600340058077143e000c004953101661374785400d871601dc00683d7001220f45218d951b4602e452a8067173e1e0c352823d2c7d004611e8210801b0e2c060883c8007000c004824f02de1f641074003801a100400186990012017c0168011002a005c5d88a8316ea45245d38029107a0c2c024843f08a6049a00bc01500220034200802d00be000c34c8017153e2f5c5c196910616282448d89511b2a034c726812f107d005e1eb84010fb23bbc0348cff002e220c7728a431492100c20286450c8e35546d18f15140e29ec23584450e5e316448681cb0e2a42d410d9242805310040048bb116ea45245d38c5d00d9004600a8591001a1004016805f0006)))) (q (q (ReplayFast.packedGroup 6 0x7411e809328ca21b41df8f810fa626b4701401d847a024cae2883d1486355481f886901320074038833322863e8a04cc003012608f441e8a431aaa40fc31c944a80e3000c00b829500e1025e2a080028127000c002801700221cd4045807d152a01d407582070b7a16e423a85e9107e290c6aa808f03ea4f047a39120811f050c0658503032e558ca0081a12b21021e2c283748097058452188d9009502163cb878d183901f639a808b15aa2c8c2f94017847a004400b8d8f000300046ce8d5510da3e0403e83c7174a2ebc3348ba680fb2e6436a8618802f08f4000807d002e20fc7fa8a431f0236746aa8a73299a000c31c900f08a24ba200bc003002e01ca03fc9ad000501f67718003047a29cc31c94aa80cb33f4647401980061eac3f887411666248479383ef0032037c53040458ce6206a018c003274a22dc1168aa101b6581a012c313013900460028045046a0044032883d047a290c6aa8d0d00c240fc1d38647004a0e9433986390e7200c403f819b032d00c60328005008a08d4008807d107a290c6868061047a355481f83a70c8e00940388699096a21b4a328087006101fe001877f03321c1423c846f03fa07d40a1807480fb000cb64804480cb00140228011047a1ce425382df0b36154408c92fa804b0014022823500222e7c0428024808b01f4008823d00fe019424d8085078e0112012cb8d17222e4ca9993c70049021e24d92c7010901fe03e8011000a134c41e8a431aaa529c01a825f0f22540a03ec003002220f45218d550eba529a038c3990ad900c61e78161107e290c46c803100971f4c73c8ffd075e142a018cbd917d200c45a74011800600442bc804b00e201f4002807f1ef21894047877f01261f1c25b81b501ca0b2c2a98673010e3fd41df81772782050a049c0650936059c0428087258e29644a88d951c62171426d408f80061eac07281b50f4a1dfc20c80050596154c33985830afe1b4440e828304024ec4043c49b209a021203fc005002201f403c8071009615e439f8f790c4a021c03f808ba3aa000a03fc00100ca126c03f80850c722bfa032c00100c9021e0088625000a3de403e807900e2012c2bc873f010e1ee403a82cb0b0615fc3fa96af0031021e00080ef00fe019641f8ff514863e046aa806510d501fe002849b02ce01fc36481b30fea20a41728537010b550c5c8407f8ce6160c2bf87f5003220a416882e50e5a14dc244811280f315e439f87f10442415c03c956113d101f600880050e7e01f403f804f800615e431296c90742013cae584f30a5200e203fc00300fa004463787aa80fb0044002806d800615e439f86250742013c21092d1094a128403680db15b101c6008806f802e000a036c7f5270e0062034c0430005019e0778583014101967fa8161107e290c6868061148223646aa8065258e0f3c5d48ba7016a161423687b50fd209d42854065971a2e445c98b991f26460431a404b8006001400885790e7e18941cb81370c66025c0d98eb902063e2409686c901b618e425084b720ae000477340118006001439f8065203a019c0348073107e290c5268d0d1aaa22fc030825f283e1dfc008817b1e0247543dc804b08a201d408e80c3029e40446c383c714ca54b451f815280d33de4002406780ca019c00282350023507c039883f14863554808801106b5019e1b4800480cb000c04680050e7e01940338073107e290c6aa825f0efe01a48fc83951e024754a5f84cd2d2601ae3e7965880d31cfc3f88a8d20ae49544138825060615d41538c6a80cf45f40024065800a1cfc02fc003046a052407483970c662afa025c73f0fe22b543d2921703a256742668232808b20f46ab958480833394001402d80060e5c65689ad01d207d410e9331003716f423a9656801752bc0014005805a006c0028b9b176208f48e640058036002c373823d000a33fc5cf8aa700822ed2002d63f000a0ef45da4037a3d24ed200dc06500ce017c5cd8bb117ae2e0c01b8c1500362f9cb6e90a1087e17bc06787e70fd2012c06e8db68037017c5d88b9b078e01945eb8067203a006c34c85c10ade01145298979148251a42198fd5107e18e40d38bc50bd24fca01bc00300be2e6c0338b83062601945eb901d00361a64401800b0dce1da470a8b4d006e31940228e031b0e0d8201bcbb117362a7c529897928d20b0c96382ed006d019e00d806500be2a7c5cd8bb125ba2f5c1e380e117ce4dd421f85ef240a290c526804b12c222fc05a806e80bf01a4032883d14863434030823d107a29245038a4311b23554686801b0d32019400586e700ce017c40091b70fc61b6c59b8e4b08ae1a049da8d710b860b2426183870c5a26a439284f70ee501a600d86990b8208f4033c00b0dce20f45248a071002017c36d8e4b08ae242c306405fac7e2e745d98aa30081006e005806500d2019c00d901d107a290c5208d5518ca097c22b877f00d6208c038825b00da017a038ce1b000501ae032806900ce006c41e8a41203a115c632806b04b6017c2fc806d8c7a34d411e8f8080d7000c11c800a8037000c005823d00ca20f45218d5504be20043bf8673274a22dc92881071c3654d400d829880cb000c00b806900ca407400586e708ae221411e8723156e01045d9406997362ec496e8315180101960328067ad261f8c11e93e680cb) (ReplayFast.packedGroup 6 0xd3c540818f036a0114443400f800a00d461d803d00d2021c0078385107600545b9400f8006001401a8c3b007a01a4043860f04762a0c5d8800f08421d644f68104810f30ec0438089914a0e1409e4087800610843ac82fc806b1704002803d0042021c01a403d943e0e1401e4087800a30ec1bd800a806b0014309852f006a0e140e081111a6900d65c68a8317622ebc5d68b75107618f44438a43148209c433d8c6504290086002802518750076002801d006a0384a20807d010a01ac0028021011e200c41d8a491c2246dc044838f277a021c0488b4081130014047883b148246dc6a68a49140e384452189611aaa343424f80210d320d444018b8d174e2cfc74480b50b0a18b404484af09aa24bc47d8091174a124c581845d113e236c0c1844504860c6c1e7871b10da238c1db409180061d2c2bc86250f7208f48ea8801039e01d2010c005011e127c41d80211485023e5a6838f176100866aa8d0d000a46dc047838f1f264ef459e8b4316961354963862d0041023e8db8d551a1a2e345d78ba7065a3a2405a8f210c5a028a042d4410bde126c041c38f168501f600180e9135a32b41599470806b000c00e8351000a0dec11d803500ba010c07883550016325402d807b0a460894017883b236e064c21586d31492281c0984035800601f401a823b003a200c002837b01e2002c041800900f620ec5218d0d00c229044b08d551b3a2e6c6058bc517ae2f9c5d892dd078e3c2c19684bf0b0a3adc3168f931b6e0c640ec82c706360ec2041c07b1076290c6868061148229245038e11001e4ef40418bd517ca2f0c75b8086810700249de89611aaa367403d800506f61b4c790890b01060ff41e3904d010a021c5e784111ba211840c381bf0765021e34c8f93045d02166aa91811a1a018403d8bbb177a18b47c985348107000c5c89533171e118440a400f801e2e9203ec1650039003e004883b1492281c52189611aaa34346ce8b8d175e2e9c3698cb3097e0cb41618cf30a6a23342eb800f037a221c0c3887a806b000c021801d800a007401a806b943e0e3c88e4035803a00a4016803480772cfc5a48423168500d6002944100e60e24019c83b175a031c5d3402d805a00ca00dc01b025100ce0018005135a32b410e80bd01d20dec55f8023015900a600184ef03224e9401195351f122aa200ec029017e00740018029000a456402e837b284a064445b93a500b6081420e80a9162629242448a071b92002c0174029806602ac03580031076290c6aa80292d2600ec3f180351c2a4f9a01dc83b1486355412f8d0d00c2292c4f38a411a9a29245038d9d0da61e743cd8ec5121600ec0628be317a651d400fc01f26c901ae01980ab000a0deca12800b009308f40008e208067000c11f802500e6003600189ad077e20ec5218d5500190096019800280230cb429a400d80ae21b2002c011000a4a3c05f800c800b00440028049004a016ca98807d007a043c1898083192a01ac7ea4083800a0044a98803d021e0c4c39a808b152a01d41038097010501f60018005009200940088735011654c41ca8a1f017e019c44386731e161f3c92a807d002603bc07080a10f8e03f40b4819680fb1cd4046813b12420ac2033c00300fa1cd40458a9500ea03ac10385bd08ea023c11693c11246516c42440258022287c0248005046a325440195311a821c34033803d06260214269852326ea033ca1e900d1486290433f8c65004a4d14847957f0dc603ca041c83f00d7144c5204067846a325439a808b0f7201d411e813700aa148c311915900ce3c2c048806a80ab129c2d88082809300140089531143e02fc017804900b6021c64a81df0bf6024c34c883d14823194401870d013200f4189802500aa1b54a1e4099800a0044a988a1f017e00bc024805b010e32540ef85fb012620f45218d9d1a82038429181c31f2608f40528e5b0a95024e64a883d209a293445f8a491ace290c6868d9d005e35048ac813b0c5e0f142e6803d012602940cf85431cb617242224093800618bc8268f0b10061c343b48a8d11264474173916d086210dc0ea83bf0d3e0e5c9e14087802254c450f804900b620f452688bf1486367405f806f1b0e00bc6a091590c5e0f1411e80a5033e17240f280168093004405f9531000a012464a808509a606040e184d30a46287c9ba8f93148636740178d41047a02940cf907f0a9502160088a1f2a620014785904d0f9e467c09d4049802202fc002806f06d2007609d8886802f10542eb84f48023004400e8049107a292478a8a431aaa005ca32809d10d621b434c8161047a3e041d393910fa63ff473c85fb16164f140c69089084a49c44538a83010d005e0018005002e0074024883d149a22fc52189611aaa1dfc0bd823d207e0214ae28869074e0b0cb1183fd272610c451f8433218a2a9c1484049802e004400e80050e6a01f404c809d012620fc7fa8a4314820efc7c08d0d1aaa319408b80610142070470187cf0fd24ff4102809f171a0f6402440a18006004c33087c68027000c39a910f1e02574c009409d8022097c4118dbc8133000c00b8011003a001439a910f01161dfc0bd8f012ba601c4009901d00063c040bd8735110a1f3c82593fd056a4b0411840138e6a022c07791211e02004c07d409381f201ea038c08d24fa1a8200ecee30006)) (q (ReplayFast.packedGroup 6 0x242bc82790c4a01dc1659311007d002e004802102360012004c015000209e4006823d000e0724152863d10d629744f3800500421cd404680110012026c00787cf0b660ddc005400f802a000401080050e6a02340068279047a001c0e482a50c7a21ac52e89e70022002404d8921218e4ff4b2c882d05620954029400b802a000401080050e6a003413c823d000e0724152863d10d629744f3801112420072004c015000200840028735001a09e411e800703920a9431e886b14ba279c0088921094e467c74c87cf00aa16ca002c001002a006c00c81eb001a0724002821f0bda0f0c2c28279027e08f4132800707d20d2c334923b08ca3a043238c89016e002452d88eb2302128a002c001001a072400c81eb0b0a003c13c8005001601dc000801507d200fc0ca92ff0415002e0008021006a18942bc827900ee01e401f87ab039e4132002c00100421cfc312800b000a18cc09b803f036600c478584a111fd00660008279027e00340108f79078608f400383e9003e03fa007c01500020a940068279047a072431e8a7314ba279c0078011802a00040e482a50c7a07ac1fb802703ae109a007c0150002003411e81c9054a099409f80211ef20f0c29e400d80020054007839f04b209e4010800d0e6a13b4008800700ee00fc0ca851314a64b1a008c021033a0032007c021001a08d403b8066801b01bc03b801500020034007836704b209e401f83fd00ae4b1c4438a5307ee1824092400f800200fc152827906a20d0c826400d80de0004010800d002200941cf81b6801b00340008279007e0ff404682a5004236040f5800f25f60062010c0770002013200fc01525c24b1a00dc001050d005600085548007000c39a87f10272485c15a8728802301fc1dd94ca80070e54001400d8292000a004c00901ad002e1cb8002800b000c39f8137082e3ae2000c077000a0dec0058001187601ac0068011002a006c00f80210056000a010c0852882161441d849f148629046aa8d4d0aed007e0008005171a0e3c59e401b800a0004006801500160044035808f0fb2006c04294411076379c24f8a4314921a0433f8d551e2a0ffc9b88047110a16bc5c6401b800a00040148c3a802b020c5d34011976a0e3c5a8400d800600140008c3b06f603a465689ad0566087402c816d001a0104a378051003500360018005000230ec074800b06f62afc0088115001900460018005000230ec4d68cad056601640b6821d01d20dec30f88b90b7e1394006c63300590006001800506f60044b528015001a00040028045007a407400580c90a5620ec4438791148629249018d9d1aaa3c540e0806521120e144f28ba9003e2e9a000c0150022001400680810002022441d4001800a003401e80110102000400ac003001a00840218014804300340104011800a003480e800b0192413c1c28b830fb2380a006c003001600141bd800d0bfe5a94135822728fa36e41fc95350b9e1cccacd801100f620ec5218d9d1a1a258403080232a62287c0178c9500b6148c947888504320b82011c003000a0decb52807b009100460018cad135a0874a48400d8006002c006801103f60ea4b64815b019a1c24228802306aa01ec41d8a431a1a018401b8e2f2a6654fc2c281c300662592011c00b015620ec5218d0d006e16b42ae810b04fe592c06c40118006003400586010316008c1aa80110355008e006800b031618040c484951d760ff45218a49110e3554503867300465592006c00306a200946a18043051601cc006810c8067290c6aa92610f063f640258efc803f02d41ff4011893e3a7c5208d4d1492281c5218d9d0bde161400f8d5505860042011c003001600141bd90c107f222140b185d50295007e02e802f0da6007a008cd9d1c0a355475b80b507fe305c0088c0e8017000c002837b0016008c61d96a5000a008c0058033007230ec01e8069008a00d40244039800a30ec3a0860f202219cc080403580061d04637806d0f56013a019c00500464074005808d06de000c019800518760decb528f230033000c3a083ef1e4e036c00c80bd2b1d00663a08035105a20941808019007100d6183857a8067001461d808106dd00c600180db26e604b2011c003001600141bd91b9004600c439a808b240e00cc0288035158e0c141b581b303620a5c3e3807501b611cc780403580061cd490387f32a6a59640ab83728067000c39a92070af2189409b84b70366040c06d812c806300141bd800b006246e4011807d010a01ac01980488003290c11e80008067000c1bd873f0c4a048c09b8633158e06cc08183f9025a036c2508f230e51008e001800b000a0dec01891b900461cd404593290066014403887c706921c04072813300c60bc2019c37b0e6a01aca20805f024600ec563838f07f20d6c4434023800600c4039800506f6002c8dc806b288200cc07489ad195a2afc05e821d004608b416e848125d100ce01d838f006500c6001800b000a0dec015d0c1032254d47c4801d820e3564018400f898a000a005c00506f6007461d901d001e005401a800b000a0114043838510762dcc5c18a7b16f62e048548b791486292452086d30055021e5c68bb1175e2dd4369831305f501160b38385093500d60018043187500561b78004801f000c0028c3b06f600d4307800f0e9a07ec96b91d5148a) (q (ReplayFast.packedGroup 2 0x294c4c4895f0ee20ec2002c021033a0012001c001002a006c00581eb001a0724007821f0bda0014010873501160024077858504f2000c03b801304ca001c01f87c7078e0ff4963904d1e16053c52c8a530ce61a0433f87cf1162257c07e845d002e065c13981350769003e000800500421cd404587b900ea) (ReplayFast.packedGroup 1 0x1dc11e8001000600fc04a81cc800701dc0008015000a001c1328003073e00340e4800b03d6161413c803f032a0f1c9638f0b14b2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472047 : (runProg 6 (evenMask 217) (s2472047,get4 s2472047 0) p2472047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h52 h58 h59 h63 h64 h76 h96 h122 h125 h191
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472047 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2858 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3784,Z894,Z894⟩,⟨Z1540,Z4141,Z1540,Z1540⟩,(R Z2247 u12 12)⟩,⟨⟨(R u7 Z294 7),(R u63 Z3231 63),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1041,Z3912,Z1041,Z1041⟩,Z1742,(R u63 Z2401 63)⟩,⟨⟨(R u76 Z504 76),Z3469,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨Z1202,Z3985,Z1202,Z1202⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u7 Z695 7),Z3620,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1379,Z4070,Z1379,Z1379⟩,Z2062,Z2754⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2903,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3824,Z928,Z928⟩,⟨(R Z1586 u127 127),Z4160,(R Z1586 u127 127),(R Z1586 u127 127)⟩,(R u76 Z2265 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3318,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1076 6),Z3928,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2440⟩,⟨⟨(R u76 Z566 76),Z3512,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨Z1270,Z4001,Z1270,Z1270⟩,(R u70 Z1944 70),Z2626⟩,⟨⟨(R u71 Z730 71),Z3658,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u76 Z1415 76),Z4087,(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2132,Z2777⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3076 u52 52) u58 58) u59 59),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3858,Z957,Z957⟩,(R u1 Z1650 1),Z2343⟩,⟨⟨(R u1 Z386 1),Z3341,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z3949,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1820 u52 52),Z2478⟩,⟨⟨Z610,Z3563,Z610,Z610⟩,⟨Z1309,Z4036,Z1309,Z1309⟩,(R u71 Z1988 71),Z2680⟩,⟨⟨(R u1 Z802 1),Z3715,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1482,Z4105,Z1482,Z1482⟩,Z2170,Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 (R u121 Z3149 121) 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z989,Z3881,Z989,Z989⟩,Z1707,Z2369⟩,⟨⟨Z454,Z3390,Z454,Z454⟩,⟨(R u71 Z1156 71),Z3965,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1837,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3591,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1345 u59 59),Z4053,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2025,Z2696⟩,⟨⟨Z860,Z3758,Z860,Z860⟩,⟨Z1502,(R Z4123 u45 45),Z1502,Z1502⟩,(R (R Z2219 u105 105) u123 123),(R u63 Z2815 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2880 u52 52) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3791,Z902,Z902⟩,⟨(R u63 Z1547 63),Z4145,(R u63 Z1547 63),(R u63 Z1547 63)⟩,(R u76 Z2253 76)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z3916,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2412⟩,⟨⟨Z512,Z3488,Z512,Z512⟩,⟨(R Z1215 u96 96),(R Z3989 u96 96),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u6 Z1912 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3629,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1386,Z4074,Z1386,Z1386⟩,(R u57 Z2074 57),Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3828,Z935,Z935⟩,Z1592,(R u76 Z2269 76)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3322,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z3932,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,Z2450⟩,⟨⟨(R u76 Z574 76),Z3519,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1275,Z4005,Z1275,Z1275⟩,(R u70 Z1950 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z749,Z3670,Z749,Z749⟩,⟨(R Z1423 u96 96),(R Z4092 u96 96),(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R Z2141 u58 58),Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3097,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z972,Z3862,Z972,Z972⟩,(R u65 Z1670 65),(R Z2351 u45 45)⟩,⟨⟨(R u65 Z405 65),Z3355,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),(R Z3953 u96 96),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1824 u52 52),Z2483⟩,⟨⟨Z622,Z3569,Z622,Z622⟩,⟨(R (R Z1318 u89 89) u122 122),Z4040,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z1997 71),Z2684⟩,⟨⟨(R u1 Z809 1),Z3721,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1486,Z4109,Z1486,Z1486⟩,Z2181,Z2803⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3178,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1000,Z3898,Z1000,Z1000⟩,Z1718,Z2376⟩,⟨⟨(R u76 Z463 76),Z3415,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1170,Z3969,Z1170,Z1170⟩,Z1846,Z2547⟩,⟨⟨(R u70 Z667 70),Z3598,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1353,Z4057,Z1353,Z1353⟩,Z2035,Z2700⟩,⟨⟨Z871,Z3763,Z871,Z871⟩,⟨Z1514,Z4127,Z1514,Z1514⟩,Z2223,(R u63 Z2821 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2885 u52 52) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z911,Z3805,Z911,Z911⟩,⟨(R u63 Z1553 63),Z4150,(R u63 Z1553 63),(R u63 Z1553 63)⟩,Z2257⟩,⟨⟨(R u71 Z308 71),Z3307,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1060 6),Z3920,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1752,Z2421⟩,⟨⟨Z526,Z3498,Z526,Z526⟩,⟨(R u57 Z1226 57),Z3993,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1920 6),Z2607⟩,⟨⟨(R u71 Z714 71),Z3641,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1399 u12 12),Z4079,(R Z1399 u12 12),(R Z1399 u12 12)⟩,Z2117,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3832,Z945,Z945⟩,(R Z1609 u64 64),(R u125 Z2316 125)⟩,⟨⟨Z368,Z3326,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3936,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,(R Z2461 u64 64)⟩,⟨⟨(R u76 Z578 76),Z3525,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1283,Z4009,Z1283,Z1283⟩,(R u7 Z1965 7),(R Z2645 u123 123)⟩,⟨⟨(R u76 Z766 76),Z3697,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨(R Z1450 u61 61),(R Z4096 u96 96),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2158,Z2786⟩⟩,⟨⟨⟨Z190,(R (R Z3101 u122 122) u123 123),Z190,Z190⟩,⟨(R Z976 u52 52),Z3868,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,Z2358⟩,⟨⟨Z428,Z3376,Z428,Z428⟩,⟨(R u71 Z1142 71),Z3957,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1828,Z2487⟩,⟨⟨(R u6 Z635 6),Z3575,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z4044,Z1322,Z1322⟩,(R u71 Z2004 71),Z2688⟩,⟨⟨(R u65 Z830 65),Z3743,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1491,(R Z4114 u45 45),Z1491,Z1491⟩,(R Z2193 u59 59),Z2807⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3182 u61 61) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1004,Z3902,Z1004,Z1004⟩,Z1724,Z2381⟩,⟨⟨Z487,Z3425,Z487,Z487⟩,⟨Z1178,Z3973,Z1178,Z1178⟩,Z1850,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z676 70),Z3608,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4061,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2045,Z2713⟩,⟨⟨Z876,Z3773,Z876,Z876⟩,⟨(R Z1529 u96 96),(R Z4132 u45 45),(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2228,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2897,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3816,Z921,Z921⟩,⟨(R (R Z1582 u96 96) u127 127),Z4155,(R (R Z1582 u96 96) u127 127),(R (R Z1582 u96 96) u127 127)⟩,Z2261⟩,⟨⟨(R u71 Z312 71),(R (R Z3314 u96 96) u127 127),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1069 6),Z3924,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,Z2435⟩,⟨⟨(R u76 Z559 76),Z3506,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨(R u57 Z1234 57),(R Z3997 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1925 6),(R Z2617 u52 52)⟩,⟨⟨(R u71 Z723 71),Z3652,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1405,Z4083,Z1405,Z1405⟩,Z2124,Z2768⟩⟩,⟨⟨⟨Z88,Z3052,Z88,Z88⟩,⟨Z950,Z3839,Z950,Z950⟩,(R Z1613 u64 64),Z2329⟩,⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z3945,Z1105,Z1105⟩,Z1801,Z2471⟩,⟨⟨Z586,Z3547,Z586,Z586⟩,⟨(R Z1293 u58 58),Z4032,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),Z2676⟩,⟨⟨Z792,Z3708,Z792,Z792⟩,⟨(R Z1454 u61 61),(R Z4100 u96 96),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2166 u105 105) u122 122),Z2791⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u125 (R u121 Z3136 121) 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z982,Z3876,Z982,Z982⟩,Z1699,Z2362⟩,⟨⟨(R Z443 u12 12),Z3384,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u71 Z1150 71),(R Z3961 u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1832,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3581,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1333,Z4049,Z1333,Z1333⟩,Z2017,Z2692⟩,⟨⟨Z849,Z3752,Z849,Z849⟩,⟨Z1496,Z4118,Z1496,Z1496⟩,Z2201,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 Z3187 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z3908,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1731,Z2389⟩,⟨⟨(R Z496 u12 12),Z3445,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1187,Z3981,Z1187,Z1187⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z686,Z3614,Z686,Z686⟩,⟨(R (R Z1374 u89 89) u123 123),Z4066,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2054,(R Z2725 u61 61)⟩,⟨⟨Z884,Z3778,Z884,Z884⟩,⟨Z1534,(R Z4136 u45 45),Z1534,Z1534⟩,Z2235,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,Z3786,Z897,Z897⟩,⟨(R u63 Z1541 63),Z4142,(R u63 Z1541 63),(R u63 Z1541 63)⟩,Z2250⟩,⟨⟨(R u7 Z295 7),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,(R Z3913 u96 96),Z1043,Z1043⟩,Z1743,(R Z2404 u45 45)⟩,⟨⟨(R u76 Z506 76),Z3470,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1210 u96 96),Z3986,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R Z1901 u69 69),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3621,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1380,Z4071,Z1380,Z1380⟩,Z2063,Z2755⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2904,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3825,Z929,Z929⟩,⟨Z1588,Z4162,Z1588,Z1588⟩,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3319,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z3929,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2442⟩,⟨⟨(R u76 Z567 76),Z3514,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨Z1271,Z4002,Z1271,Z1271⟩,(R u70 Z1946 70),Z2627⟩,⟨⟨(R u71 Z732 71),Z3660,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1416,Z4088,Z1416,Z1416⟩,Z2135,Z2778⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z959,Z3859,Z959,Z959⟩,(R u1 Z1653 1),Z2345⟩,⟨⟨Z391,Z3351,Z391,Z391⟩,⟨(R u7 Z1122 7),Z3950,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1821,Z2480⟩,⟨⟨Z613,Z3564,Z613,Z613⟩,⟨Z1312,Z4037,Z1312,Z1312⟩,(R u71 Z1991 71),Z2681⟩,⟨⟨(R u1 Z804 1),Z3716,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1483,Z4106,Z1483,Z1483⟩,Z2175,Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z3895,Z992,Z992⟩,Z1710,Z2371⟩,⟨⟨Z457,Z3410,Z457,Z457⟩,⟨Z1158,Z3966,Z1158,Z1158⟩,Z1839,(R u57 Z2506 57)⟩,⟨⟨Z656,Z3593,Z656,Z656⟩,⟨(R Z1346 u59 59),(R Z4054 u45 45),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2028,Z2697⟩,⟨⟨Z863,Z3759,Z863,Z863⟩,⟨Z1505,Z4124,Z1505,Z1505⟩,(R (R Z2220 u105 105) u123 123),(R u63 Z2817 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2881 u52 52) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z903,Z3792,Z903,Z903⟩,⟨(R u63 Z1549 63),Z4147,(R u63 Z1549 63),(R u63 Z1549 63)⟩,Z2254⟩,⟨⟨(R u71 Z301 71),Z3301,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1055 u69 69),Z3917,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1748,Z2413⟩,⟨⟨Z513,Z3489,Z513,Z513⟩,⟨(R u57 Z1220 57),(R Z3990 u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3632,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1388,Z4075,Z1388,Z1388⟩,(R u57 Z2078 57),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3829,Z937,Z937⟩,Z1593,Z2270⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3323,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z3933,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1786,(R Z2456 u64 64)⟩,⟨⟨(R u76 Z575 76),Z3521,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1277,Z4006,Z1277,Z1277⟩,(R u70 Z1951 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z755,Z3689,Z755,Z755⟩,⟨Z1428,(R (R Z4093 u45 45) u96 96),Z1428,Z1428⟩,(R Z2142 u58 58),Z2783⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3098,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z973 u52 52),Z3863,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1673 65),(R Z2353 u45 45)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3372,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),(R Z3954 u96 96),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1825 u52 52),Z2484⟩,⟨⟨(R Z627 u69 69),Z3570,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4041,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2685⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1487,Z4110,Z1487,Z1487⟩,Z2185,Z2804⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1001,Z3899,Z1001,Z1001⟩,Z1720,Z2377⟩,⟨⟨Z466,Z3417,Z466,Z466⟩,⟨Z1172,Z3970,Z1172,Z1172⟩,Z1847,Z2548⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1354,Z4058,Z1354,Z1354⟩,Z2038,Z2701⟩,⟨⟨Z872,Z3764,Z872,Z872⟩,⟨Z1525,Z4128,Z1525,Z1525⟩,Z2224,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2887,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z913,Z3806,Z913,Z913⟩,⟨Z1555,Z4151,Z1555,Z1555⟩,(R u76 Z2258 76)⟩,⟨⟨(R u71 Z309 71),(R Z3311 u127 127),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),(R Z3921 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,(R Z2432 u127 127)⟩,⟨⟨(R u76 Z554 76),Z3500,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1229 57),Z3994,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1921 6),Z2613⟩,⟨⟨(R u71 Z717 71),Z3644,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1400 u12 12),Z4080,(R Z1400 u12 12),(R Z1400 u12 12)⟩,Z2119,Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3833,Z947,Z947⟩,(R Z1610 u64 64),(R u125 Z2318 125)⟩,⟨⟨(R u1 Z370 1),Z3327,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3940,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,Z2464⟩,⟨⟨(R u76 Z579 76),Z3531,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1286,Z4010,Z1286,Z1286⟩,(R u7 Z1967 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u76 Z772 76),Z3701,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨(R Z1451 u61 61),(R Z4097 u96 96),(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2161,Z2787⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3102 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),Z3873,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,Z2359⟩,⟨⟨Z431,Z3378,Z431,Z431⟩,⟨(R u71 Z1144 71),Z3958,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1829,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z638 6),Z3577,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1327,Z4045,Z1327,Z1327⟩,Z2005,Z2689⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3746,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1492,Z4115,Z1492,Z1492⟩,(R Z2194 u59 59),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3183 u58 58) u61 61),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1013,Z3905,Z1013,Z1013⟩,Z1725,Z2382⟩,⟨⟨Z490,Z3427,Z490,Z490⟩,⟨Z1181,Z3974,Z1181,Z1181⟩,Z1851,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z677 70),Z3610,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4063,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2048,(R Z2721 u61 61)⟩,⟨⟨Z878,Z3774,Z878,Z878⟩,⟨(R Z1530 u96 96),(R Z4133 u45 45),(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2229,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,Z3817,Z924,Z924⟩,⟨(R (R Z1583 u96 96) u127 127),Z4156,(R (R Z1583 u96 96) u127 127),(R (R Z1583 u96 96) u127 127)⟩,(R u76 Z2262 76)⟩,⟨⟨(R u71 Z313 71),(R (R Z3315 u96 96) u127 127),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1071 6),Z3925,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,Z2436⟩,⟨⟨(R u76 Z560 76),Z3508,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨(R u57 Z1235 57),(R Z3998 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1935 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3653,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u76 Z1409 76),Z4084,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2126,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3840,Z951,Z951⟩,(R u1 Z1644 1),Z2340⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3946,Z1110,Z1110⟩,Z1803,Z2472⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3548,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1294 u58 58),Z4033,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1976 7),Z2677⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u125 Z1458 125),Z4102,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2167 u105 105) u122 122),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 (R u121 Z3137 121) 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3877,Z986,Z986⟩,Z1701,Z2366⟩,⟨⟨(R u76 Z450 76),Z3385,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u71 Z1152 71),(R Z3962 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1833,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3582,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1334,(R Z4050 u96 96),Z1334,Z1334⟩,Z2019,Z2693⟩,⟨⟨Z854,Z3754,Z854,Z854⟩,⟨Z1497,Z4119,Z1497,Z1497⟩,Z2205,Z2812⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 Z3193 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1027 u5 5),Z3909,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1733,(R u63 Z2390 63)⟩,⟨⟨(R Z498 u12 12),Z3446,(R Z498 u12 12),(R Z498 u12 12)⟩,⟨Z1189,Z3982,Z1189,Z1189⟩,Z1880,Z2579⟩,⟨⟨(R u7 Z688 7),Z3615,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1375,Z4067,Z1375,Z1375⟩,Z2059,(R Z2726 u61 61)⟩,⟨⟨Z886,Z3780,Z886,Z886⟩,⟨Z1535,(R Z4137 u45 45),Z1535,Z1535⟩,Z2237,(R Z2853 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z898,Z3787,Z898,Z898⟩,⟨(R u63 Z1543 63),Z4143,(R u63 Z1543 63),(R u63 Z1543 63)⟩,Z2251⟩,⟨⟨(R u7 Z296 7),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),(R Z3914 u96 96),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1744,Z2409⟩,⟨⟨(R u76 Z507 76),Z3472,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1213 u96 96),Z3987,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1905,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3623,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4072,Z1382,Z1382⟩,(R u57 Z2067 57),Z2756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3826,Z931,Z931⟩,⟨Z1589,Z4163,Z1589,Z1589⟩,(R u76 Z2267 76)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3320,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z3930,Z1079,Z1079⟩,Z1778,Z2444⟩,⟨⟨(R u76 Z569 76),Z3515,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1272,Z4003,Z1272,Z1272⟩,(R u70 Z1947 70),Z2630⟩,⟨⟨Z735,Z3661,Z735,Z735⟩,⟨(R u76 Z1417 76),(R Z4090 u96 96),(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R Z2138 u58 58),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3095,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z962,Z3860,Z962,Z962⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z3951,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1822 u52 52),Z2481⟩,⟨⟨Z618,Z3566,Z618,Z618⟩,⟨(R Z1316 u89 89),Z4038,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u71 Z1993 71),Z2682⟩,⟨⟨(R u1 Z806 1),Z3718,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1484,Z4107,Z1484,Z1484⟩,Z2177,Z2800⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R u125 Z3155 125) u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z3896,Z993,Z993⟩,Z1715,Z2372⟩,⟨⟨(R u76 Z459 76),Z3412,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1163,Z3967,Z1163,Z1163⟩,Z1841,Z2511⟩,⟨⟨(R u70 Z661 70),Z3595,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1347 u59 59),Z4055,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2033,Z2698⟩,⟨⟨Z866,Z3760,Z866,Z866⟩,⟨Z1512,Z4125,Z1512,Z1512⟩,(R Z2221 u123 123),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2882 u52 52),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z905,Z3801,Z905,Z905⟩,⟨(R u63 Z1550 63),Z4148,(R u63 Z1550 63),(R u63 Z1550 63)⟩,Z2255⟩,⟨⟨(R u71 Z302 71),Z3302,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1056 u69 69),Z3918,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1749,Z2415⟩,⟨⟨Z516,Z3491,Z516,Z516⟩,⟨(R u57 Z1223 57),Z3991,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2594⟩,⟨⟨(R u7 Z706 7),Z3633,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,(R Z4077 u96 96),Z1390,Z1390⟩,(R u57 Z2080 57),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3830,Z939,Z939⟩,Z1595,(R u125 Z2305 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3324,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3934,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,(R Z2458 u64 64)⟩,⟨⟨(R u76 Z576 76),Z3522,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1280,Z4007,Z1280,Z1280⟩,Z1952,(R Z2643 u113 113)⟩,⟨⟨(R Z760 u12 12),Z3690,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨Z1429,(R Z4094 u96 96),Z1429,Z1429⟩,(R Z2143 u58 58),Z2784⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3099 u122 122) u123 123),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z974 u52 52),Z3864,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R u7 Z1130 7),Z3955,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1826,Z2485⟩,⟨⟨(R Z628 u69 69),Z3572,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4042,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2686⟩,⟨⟨(R u65 Z821 65),Z3724,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4111,Z1488,Z1488⟩,Z2188,Z2805⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1002,Z3900,Z1002,Z1002⟩,Z1721,Z2378⟩,⟨⟨Z472,Z3422,Z472,Z472⟩,⟨Z1174,Z3971,Z1174,Z1174⟩,Z1848,Z2551⟩,⟨⟨(R u70 Z673 70),Z3603,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1356,Z4059,Z1356,Z1356⟩,Z2042,Z2704⟩,⟨⟨Z873,Z3767,Z873,Z873⟩,⟨Z1526,Z4129,Z1526,Z1526⟩,Z2225,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z916,Z3810,Z916,Z916⟩,⟨Z1571,Z4153,Z1571,Z1571⟩,(R u76 Z2259 76)⟩,⟨⟨(R u71 Z310 71),(R (R Z3312 u96 96) u127 127),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1065 6),(R Z3922 u45 45),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,(R Z2433 u127 127)⟩,⟨⟨(R u76 Z556 76),Z3501,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R u57 Z1231 57),Z3995,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1923 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1403,(R Z4081 u45 45),Z1403,Z1403⟩,Z2121,Z2766⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3835,Z948,Z948⟩,(R Z1611 u64 64),(R u125 Z2322 125)⟩,⟨⟨(R u1 Z373 1),Z3328,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3941,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2465⟩,⟨⟨Z580,Z3545,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4011,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2674⟩,⟨⟨(R u76 Z778 76),Z3703,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨(R Z1452 u61 61),(R Z4098 u96 96),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2788⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3103 u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3874,Z978,Z978⟩,Z1696,Z2360⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u71 Z1146 71),Z3959,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1830,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3578,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1328,Z4046,Z1328,Z1328⟩,Z2011,Z2690⟩,⟨⟨Z845,Z3749,Z845,Z845⟩,⟨Z1493,Z4116,Z1493,Z1493⟩,(R Z2195 u59 59),Z2809⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z3906,Z1019,Z1019⟩,Z1727,Z2387⟩,⟨⟨Z493,Z3441,Z493,Z493⟩,⟨Z1184,Z3975,Z1184,Z1184⟩,Z1852,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z679 70),Z3611,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4064 u96 96),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2049,(R Z2722 u61 61)⟩,⟨⟨Z880,Z3775,Z880,Z880⟩,⟨(R Z1531 u96 96),(R Z4134 u45 45),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2231,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2900,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3818,Z925,Z925⟩,⟨(R (R Z1584 u96 96) u127 127),Z4158,(R (R Z1584 u96 96) u127 127),(R (R Z1584 u96 96) u127 127)⟩,Z2263⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3316 u96 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1073 6),Z3926,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,Z2437⟩,⟨⟨(R u76 Z563 76),Z3509,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1237,Z3999,Z1237,Z1237⟩,(R u70 Z1938 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3654,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4085,Z1410,Z1410⟩,Z2128,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3841,Z952,Z952⟩,(R u1 Z1647 1),Z2341⟩,⟨⟨(R u1 Z382 1),Z3337,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1116 7),Z3947,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1804,Z2473⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3550,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨(R Z1295 u58 58),Z4034,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1977 7),Z2678⟩,⟨⟨(R u1 Z798 1),Z3712,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1475 u89 89),Z4103,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2168 u105 105) u122 122),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 (R u121 Z3138 121) 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z987,Z3878,Z987,Z987⟩,Z1704,Z2367⟩,⟨⟨(R u76 Z451 76),Z3386,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u71 Z1153 71),Z3963,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1835,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3583,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1339,Z4051,Z1339,Z1339⟩,Z2022,Z2694⟩,⟨⟨Z856,Z3756,Z856,Z856⟩,⟨Z1499,Z4120,Z1499,Z1499⟩,Z2214,Z2813⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3200,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1031,Z3910,Z1031,Z1031⟩,Z1736,(R u63 Z2392 63)⟩,⟨⟨(R u76 Z501 76),Z3452,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1190,Z3983,Z1190,Z1190⟩,Z1883,Z2580⟩,⟨⟨(R u7 Z691 7),Z3616,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1376,(R Z4068 u45 45),Z1376,Z1376⟩,Z2060,(R Z2749 u113 113)⟩,⟨⟨Z889,Z3782,Z889,Z889⟩,⟨(R u63 Z1538 63),(R Z4138 u45 45),(R u63 Z1538 63),(R u63 Z1538 63)⟩,Z2240,(R Z2854 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z900,Z3789,Z900,Z900⟩,⟨(R u63 Z1544 63),Z4144,(R u63 Z1544 63),(R u63 Z1544 63)⟩,Z2252⟩,⟨⟨(R u7 Z297 7),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z3915,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,Z2410⟩,⟨⟨(R u76 Z510 76),Z3475,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1214 u96 96),Z3988,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u6 Z1909 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z701 7),Z3627,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1384,Z4073,Z1384,Z1384⟩,(R u57 Z2072 57),Z2758⟩⟩,⟨⟨⟨Z35,Z2907,Z35,Z35⟩,⟨Z933,Z3827,Z933,Z933⟩,⟨Z1590,Z4165,Z1590,Z1590⟩,(R u76 Z2268 76)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3321,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z3931,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2448⟩,⟨⟨(R u76 Z572 76),Z3517,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨Z1274,Z4004,Z1274,Z1274⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z739,Z3663,Z739,Z739⟩,⟨(R u76 Z1421 76),(R Z4091 u96 96),(R u76 Z1421 76),(R u76 Z1421 76)⟩,(R Z2140 u58 58),Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3096,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z963,Z3861,Z963,Z963⟩,Z1661,Z2348⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z3952,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1823 u52 52),Z2482⟩,⟨⟨Z619,Z3568,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4039 u45 45),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z1994 71),Z2683⟩,⟨⟨(R u1 Z808 1),Z3719,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1485,Z4108,Z1485,Z1485⟩,Z2179,Z2801⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3158,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3897,Z998,Z998⟩,Z1716,Z2374⟩,⟨⟨(R u76 Z460 76),Z3413,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1168,Z3968,Z1168,Z1168⟩,Z1842,Z2541⟩,⟨⟨(R u70 Z664 70),Z3596,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1348 u59 59),Z4056,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2034,Z2699⟩,⟨⟨Z868,Z3762,Z868,Z868⟩,⟨Z1513,Z4126,Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123),(R u63 Z2820 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z2884 u52 52) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z907,Z3803,Z907,Z907⟩,⟨(R u63 Z1552 63),Z4149,(R u63 Z1552 63),(R u63 Z1552 63)⟩,(R u76 Z2256 76)⟩,⟨⟨(R u71 Z303 71),Z3304,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1057,Z3919,Z1057,Z1057⟩,Z1751,Z2419⟩,⟨⟨Z519,Z3495,Z519,Z519⟩,⟨(R u57 Z1225 57),Z3992,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨Z709,Z3635,Z709,Z709⟩,⟨Z1393,Z4078,Z1393,Z1393⟩,(R Z2086 u45 45),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3831,Z942,Z942⟩,Z1601,(R u125 Z2312 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3325,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3935,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,(R Z2460 u64 64)⟩,⟨⟨(R u76 Z577 76),Z3524,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1281,Z4008,Z1281,Z1281⟩,Z1958,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z761 u12 12),Z3696,(R Z761 u12 12),(R Z761 u12 12)⟩,⟨Z1430,(R Z4095 u96 96),Z1430,Z1430⟩,Z2154,Z2785⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z3100 u122 122) u123 123),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z975 u52 52),Z3866,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1687 u105 105) u113 113),Z2357⟩,⟨⟨Z427,Z3375,Z427,Z427⟩,⟨(R u71 Z1139 71),Z3956,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1827,Z2486⟩,⟨⟨Z633,Z3574,Z633,Z633⟩,⟨(R Z1321 u122 122),Z4043,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z2003 71),Z2687⟩,⟨⟨(R u65 Z824 65),Z3725,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1490,Z4113,Z1490,Z1490⟩,(R Z2191 u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1003,Z3901,Z1003,Z1003⟩,Z1722,Z2379⟩,⟨⟨Z474,Z3424,Z474,Z474⟩,⟨Z1176,Z3972,Z1176,Z1176⟩,Z1849,Z2560⟩,⟨⟨(R u70 Z674 70),Z3606,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1365,Z4060,Z1365,Z1365⟩,Z2043,Z2707⟩,⟨⟨Z875,Z3769,Z875,Z875⟩,⟨(R Z1528 u96 96),Z4130,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2226,Z2829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2896,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z3811,Z919,Z919⟩,⟨Z1572,Z4154,Z1572,Z1572⟩,Z2260⟩,⟨⟨(R u71 Z311 71),(R (R Z3313 u96 96) u127 127),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z3923,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,(R Z2434 u127 127)⟩,⟨⟨(R u76 Z557 76),Z3505,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R u57 Z1232 57),Z3996,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1924 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u76 Z1404 76),Z4082,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2122,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3837,Z949,Z949⟩,(R Z1612 u64 64),(R Z2324 u105 105)⟩,⟨⟨(R u1 Z376 1),Z3331,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z3942,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1800,Z2470⟩,⟨⟨Z581,Z3546,Z581,Z581⟩,⟨(R Z1292 u58 58),Z4012,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),Z2675⟩,⟨⟨(R Z789 u96 96),Z3707,(R Z789 u96 96),(R Z789 u96 96)⟩,⟨(R Z1453 u61 61),(R Z4099 u96 96),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2165 u105 105),Z2790⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3104 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z981,Z3875,Z981,Z981⟩,Z1698,Z2361⟩,⟨⟨(R Z442 u12 12),Z3382,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u71 Z1148 71),Z3960,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1831,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1330,Z4048,Z1330,Z1330⟩,Z2016,Z2691⟩,⟨⟨Z847,Z3750,Z847,Z847⟩,⟨Z1494,Z4117,Z1494,Z1494⟩,(R Z2196 u59 59),Z2810⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 Z3186 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z3907,Z1022,Z1022⟩,Z1730,(R u63 Z2388 63)⟩,⟨⟨(R Z495 u12 12),Z3443,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1186,Z3976,Z1186,Z1186⟩,(R (R Z1874 u5 5) u45 45),(R Z2566 u58 58)⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,⟨(R Z1373 u123 123),Z4065,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2051,(R Z2724 u61 61)⟩,⟨⟨Z882,Z3776,Z882,Z882⟩,⟨(R Z1533 u96 96),(R Z4135 u45 45),(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2234,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2902,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3823,Z926,Z926⟩,⟨(R (R Z1585 u96 96) u127 127),Z4159,(R (R Z1585 u96 96) u127 127),(R (R Z1585 u96 96) u127 127)⟩,(R u76 Z2264 76)⟩,⟨⟨Z315,Z3317,Z315,Z315⟩,⟨(R u6 Z1074 6),Z3927,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2439⟩,⟨⟨(R u76 Z565 76),Z3510,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨Z1269,Z4000,Z1269,Z1269⟩,(R u70 Z1941 70),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3656,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u76 Z1411 76),Z4086,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2130,Z2776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z956,Z3854,Z956,Z956⟩,(R u1 Z1649 1),Z2342⟩,⟨⟨(R u1 Z383 1),Z3339,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z3948,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1812,Z2477⟩,⟨⟨Z607,Z3555,Z607,Z607⟩,⟨Z1306,(R Z4035 u96 96),Z1306,Z1306⟩,(R u7 Z1978 7),Z2679⟩,⟨⟨(R u1 Z800 1),Z3713,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1481,(R Z4104 u45 45),Z1481,Z1481⟩,(R Z2169 u122 122),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 (R u121 Z3148 121) 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3879,Z988,Z988⟩,Z1705,Z2368⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,⟨(R u71 Z1155 71),Z3964,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1836,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3589,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1344 u59 59),Z4052,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2023,Z2695⟩,⟨⟨Z858,Z3757,Z858,Z858⟩,⟨Z1500,Z4121,Z1500,Z1500⟩,(R (R Z2217 u105 105) u123 123),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3210 u122 122),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1037,Z3911,Z1037,Z1037⟩,Z1741,(R u63 Z2399 63)⟩,⟨⟨(R u76 Z503 76),Z3460,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1196,Z3984,Z1196,Z1196⟩,Z1884,Z2583⟩,⟨⟨(R u7 Z694 7),Z3619,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1377,Z4069,Z1377,Z1377⟩,Z2061,Z2753⟩,⟨⟨Z892,Z3783,Z892,Z892⟩,⟨Z1539,Z4140,Z1539,Z1539⟩,(R Z2246 u12 12),(R Z2856 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472047 ok2472047)
