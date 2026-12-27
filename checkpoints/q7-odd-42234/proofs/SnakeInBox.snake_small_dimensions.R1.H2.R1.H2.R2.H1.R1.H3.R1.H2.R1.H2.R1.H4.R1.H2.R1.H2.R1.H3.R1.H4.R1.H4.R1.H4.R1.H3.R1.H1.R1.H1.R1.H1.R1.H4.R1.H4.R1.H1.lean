import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2466029 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141303419363561) (lf 286725) (lf 286725)) (node (lf 6644129827) (lf 3539327) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 51132995510293)) (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 1106022) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238511067168) (lf 68725718556749)) (node (node (lf 10256524826167014998022) (lf 3473719) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702699) (lf 123156577386536) (lf 11879702699) (lf 11879702699)) (lf 56630151012419) (lf 1153045214430625952)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (node (lf 4228325415) (lf 125358956118106) (lf 4228325415) (lf 4228325415)) (lf 14832738501) (lf 131957033337000))) (node (node (node (lf 1597603) (lf 679987) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 12885991488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 6510256153)) (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 12080783412) (lf 58827831894059) (lf 58827831894059)) (lf 106115288670369) (lf 139103322218653)) (node (node (lf 88520954929301) (lf 3375425) (lf 88520954929301) (lf 88520954929301)) (node (lf 62126769446957) (lf 128654940913716) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 6778560549)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 4362543129) (lf 131956697071716) (lf 4362543129) (lf 4362543129)) (lf 14966989007) (lf 130857655943338))) (node (node (node (lf 1122439) (lf 210015244632126) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 16107217008) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 51133398212635)) (node (node (lf 82814444134824463330082835) (lf 3424547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 1187942) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 7084346957107568115856) (lf 12483280954) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979639883) (lf 13208364209916567371814)) (node (node (lf 8191210140627843104918) (lf 3408241) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703145) (lf 16912449656) (lf 106115288703145) (lf 106115288703145)) (lf 101553310987325458780586000) (lf 8389435437))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 26940786663461) (lf 12080701492) (lf 26940786663461) (lf 26940786663461)) (lf 8523341871) (lf 120960977551514)) (node (node (lf 99516071190675) (lf 3195179) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992683) (lf 116558433779736) (lf 12684992683) (lf 12684992683)) (lf 117111747289283) (lf 6510321697)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 13422608456) (lf 33538930286629) (lf 33538930286629)) (lf 1053955576194228418) (lf 62129454227529)) (node (node (lf 106113677893785) (lf 3539321) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 8855446076609772716176) (lf 69826438324271)))) (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1187845) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 120960574849172)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 16107233392) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 123709890977997)) (node (node (lf 10671546515) (lf 3391803) (lf 10671546515) (lf 10671546515)) (node (lf 11745452199) (lf 131952670539816) (lf 11745452199) (lf 11745452199)) (lf 13893181639) (lf 6778806307)) (node (node (lf 12684894365) (lf 3440993) (lf 12684894365) (lf 12684894365)) (node (lf 4228177943) (lf 14630715482) (lf 4228177943) (lf 4228177943)) (lf 5436465223) (lf 7181459531))) (node (node (node (lf 172037) (lf 2072701) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 14228168788) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021021) (lf 8120967241)) (node (node (lf 1319057) (lf 3195163) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 12886089792) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595545776) (lf 8265136760400524181660)) (node (node (lf 101715631349911) (lf 3547567) (lf 101715631349911) (lf 101715631349911)) (node (lf 91882494649641645491191824) (lf 12080627764) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035269) (lf 15571132580)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (node (lf 8120639513) (lf 15704342630) (lf 8120639513) (lf 8120639513)) (lf 16040714443) (lf 7584178221))) (node (node (node (lf 40134926082057) (lf 141304224686305) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 16912523388) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 12765570287955625000986)) (node (node (lf 84672462880915) (lf 3195173) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 123710025195727)) (node (node (lf 10404224882845128286226) (lf 3342667) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959857203) (lf 123158187999296) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 1908841)) (node (node (lf 53330676293663) (lf 3359091) (lf 53330676293663) (lf 53330676293663)) (lf 105565532881064) (lf 123709085573325) (lf 1957999))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 57727649128485) (lf 12886007872) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 53332555817037)) (node (node (lf 117110136283283) (lf 3178801) (lf 117110136283283) (lf 117110136283283)) (node (lf 846773498580123812) (lf 10201382936) (lf 846773498580123812) (lf 846773498580123812)) (lf 125907840344261) (lf 123710025212065)) (node (node (lf 2214830107) (lf 3227993) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782372) (lf 138551887888456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 7084274890716363292816) (lf 3391869) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911211163) (lf 6107586627) (lf 110621361578709332567638062)))) (node (node (node (node (lf 1204357) (lf 1153054011731804368) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 10201636888) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 120960574849172)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 16912539772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 1677910037) (lf 3178813) (lf 1677910037) (lf 1677910037)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 4899528773) (lf 7181459523)) (node (node (lf 14832607389) (lf 3260771) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103722518) (lf 15033221216) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6375989323) (lf 61030076801067))) (node (node (node (lf 1220741) (lf 17181941980) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 1549291054011318296)) (node (node (lf 1543675923) (lf 3522847) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 14228267092) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 9298167940976408625308)) (node (node (lf 720660063086346376) (lf 3227973) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 12819112095) (lf 3195245) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 1032294) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 8389484621))) (node (node (node (lf 110512261243017) (lf 141304157569248) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 1187847) (lf 6912598055) (lf 6912598055)) (lf 8523358271) (lf 122610379350219)) (node (node (lf 46732801122323) (lf 3211559) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703013) (lf 16912621692) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 14967070927)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 131954281152576) (lf 417827) (lf 417827)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 53330676293657) (lf 3539315) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 132506252353743) (lf 62129856897103))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 14228185172) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105565935485086) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3375413) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228259887) (lf 138548666662936) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 141302345474257)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608667668) (lf 125358553464916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 663629) (lf 108807751488355205353373736)) (node (node (lf 1335331) (lf 3506557) (lf 1335331) (lf 1335331)) (lf 103366643761306) (lf 6241820755) (lf 131957436268718)))) (node (node (node (node (lf 1335431) (lf 9445818464106941382832) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 12080685108) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 1630359)) (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 18143619751945) (lf 3211583) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737416622121) (lf 119858847760436) (lf 35737416622121) (lf 35737416622121)) (lf 7047028807) (lf 7047258211)) (node (node (lf 2214846487) (lf 3457381) (lf 2214846487) (lf 2214846487)) (node (lf 3825639465) (lf 138553498501216) (lf 3825639465) (lf 3825639465)) (lf 7449862223) (lf 15973834922))) (node (node (node (lf 73735) (lf 16980345020) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 1089638) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7084401006900703232156) (lf 52233044189267)) (node (node (lf 1812127763) (lf 3277089) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 5570601027) (lf 53332690034719)) (node (node (lf 828750302635262088) (lf 3342663) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751766697) (lf 128655343566906) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 61029808365607)) (node (node (lf 14966579355) (lf 3285391) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 15704506474) (lf 66524816023593) (lf 66524816023593)) (lf 62128917192783) (lf 7584129069))) (node (node (node (lf 237585) (lf 3162371) (lf 237585) (lf 237585)) (node (lf 92370185240710) (lf 10201653272) (lf 92370185240710) (lf 92370185240710)) (lf 4228341791) (lf 122060556427466)) (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (node (lf 368677) (lf 98966247473176) (lf 368677) (lf 368677)) (lf 97926681079912863791333380) (lf 6510338141)) (node (node (lf 120407194820755) (lf 3195219) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 66527500755017)) (node (node (lf 123705863954589) (lf 3424633) (lf 123705863954589) (lf 123705863954589)) (lf 32439015923739) (lf 132506252353737) (lf 69826438324327))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 15033491552) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 68725987057749)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 7449468971) (lf 105564391079976) (lf 7449468971) (lf 7449468971)) (lf 1630279) (lf 1013431976714698912)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (node (lf 103366442524820) (lf 14228062292) (lf 103366442524820) (lf 103366442524820)) (lf 13758980293) (lf 132506789159081)) (node (node (lf 2886000675) (lf 3408255) (lf 2886000675) (lf 2886000675)) (lf 35738222026781) (lf 46734814781461) (lf 7584211049))))) (node (node (node (node (node (lf 155655) (lf 132507192074449) (lf 155655) (lf 155655)) (node (lf 87650737709102135901454371) (lf 1105925) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 12544200348022960848916)) (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 15704342535) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 68725718556701)) (node (node (lf 87421443301523) (lf 3522871) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 125355600674856) (lf 11879702695) (lf 11879702695)) (lf 12027628456416746422278) (lf 6913040483)) (node (node (lf 12684861595) (lf 3342687) (lf 12684861595) (lf 12684861595)) (node (lf 4228276263) (lf 14630568026) (lf 4228276263) (lf 4228276263)) (lf 990906280989769924) (lf 1925227))) (node (node (node (lf 873787397950718084) (lf 203416228479026) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 13422362629) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665309) (lf 8120868937)) (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 141300197695665) (lf 139103053717709)) (node (node (lf 84122774184073) (lf 3408193) (lf 84122774184073) (lf 84122774184073)) (node (lf 62126769446953) (lf 131953475846196) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 13134550210374361710628)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 8120705081) (lf 15301804132) (lf 8120705081) (lf 8120705081)) (lf 16040730831) (lf 7584178277))) (node (node (node (lf 1237127) (lf 210015244501054) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 983045) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 52232909905947)) (node (node (lf 10134659219) (lf 3457315) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 15704342545) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97322144410151951708749891) (lf 12913153249393756454942)) (node (node (lf 32437673615379) (lf 3195211) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855234388183685070992) (lf 109964048269376) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 1318945) (lf 3441009) (lf 1318945) (lf 1318945)) (node (lf 106115288703129) (lf 1032312) (lf 106115288703129) (lf 106115288703129)) (lf 101553901283135817486237712) (lf 13429734147099646853164))) (node (node (node (lf 630829) (lf 3260675) (lf 630829) (lf 630829)) (node (lf 31338833174565) (lf 12482723847) (lf 31338833174565) (lf 31338833174565)) (lf 8523341855) (lf 122060489179290)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 119856968712216) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 12986944728738600452128)) (node (node (lf 981886983952629915) (lf 3391829) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286613) (lf 128656283091016) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398221003) (lf 62129454227497)) (node (node (lf 123705863938201) (lf 3187075) (lf 123705863938201) (lf 123705863938201)) (lf 11584834533905444192282) (lf 6107603027) (lf 69826438291535)))) (node (node (node (node (lf 548883) (lf 141303419314385) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 1089553) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 14765695124)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 128104984289417) (lf 983047) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389105) (lf 139103322218715)) (node (node (lf 711652314142883974) (lf 3440955) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226795) (lf 11275272232) (lf 12819226795) (lf 12819226795)) (lf 13893165251) (lf 7181492323)) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 1396149973103820838) (lf 138553095848026) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 6376005711) (lf 7181459499))) (node (node (node (lf 303109) (lf 8389369917) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 14630469637) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138605) (lf 6510157849)) (node (node (lf 1450129) (lf 3244315) (lf 1450129) (lf 1450129)) (node (lf 96218878664867) (lf 13422362641) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545760) (lf 9298167940976811344028)) (node (node (lf 88520954912905) (lf 3391811) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494649641645356941328) (lf 105565599039546) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128106595131529) (lf 127558718357668)) (node (node (lf 86441664369572614550798358) (lf 3457387) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542185) (lf 16107044966) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 8389484645))) (node (node (node (lf 79790579942186610048679940) (lf 141304224686273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 1032197) (lf 6912548903) (lf 6912548903)) (lf 69823350956091) (lf 12765570287955624935450)) (node (node (lf 1220629) (lf 3227941) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 983057) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3359055) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187619) (lf 125357211287616) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 62129454243941)) (node (node (lf 35736342732825) (lf 3391859) (lf 35736342732825) (lf 35736342732825)) (lf 105565532881048) (lf 132505178595533) (lf 62129856929895))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 57728185999397) (lf 13422362631) (lf 57728185999397) (lf 57728185999397)) (lf 105565935583406) (lf 68725987057755)) (node (node (lf 99516339658901) (lf 3211569) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 141302345490641)) (node (node (lf 1946378261) (lf 3277145) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782356) (lf 13422805064) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 66528037642313)) (node (node (lf 8264866511433774596240) (lf 3416479) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637226) (lf 6107586579) (lf 132507192090831)))) (node (node (node (node (lf 1335429) (lf 1153054011731804336) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 11274616837) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 1827015)) (node (node (lf 1695879) (lf 3522835) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 1032199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 121510733455517)) (node (node (lf 2214797335) (lf 3195197) (lf 2214797335) (lf 2214797335)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 7181459491)) (node (node (lf 8117414157133615939732) (lf 3375461) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396149972701069334) (lf 128657893703776) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449731147) (lf 13355938164155175485482))) (node (node (node (lf 1351813) (lf 17181941948) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472861) (lf 1549304248150851608)) (node (node (lf 1812111379) (lf 3178785) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 14630469649) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 1826911)) (node (node (lf 828750302635278484) (lf 3162439) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106114751783081) (lf 123157785346106) (lf 106114751783081) (lf 106114751783081)) (lf 1044945627757707400) (lf 61029942616163)) (node (node (lf 14966595743) (lf 3309933) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 131957099724906) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 8389484589))) (node (node (node (lf 6198790635083801870468) (lf 141304157569216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 1105937) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956079) (lf 122610379350171)) (node (node (lf 29139004497941) (lf 3227943) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094042157) (lf 1032209) (lf 4094042157) (lf 4094042157)) (lf 55531042054213) (lf 14967070879)) (node (node (lf 120407060603027) (lf 3244369) (lf 120407060603027) (lf 120407060603027)) (node (lf 417811) (lf 12885884992) (lf 417811) (lf 417811)) (lf 129206375243971) (lf 66528037642343)) (node (node (lf 87045020344130017658339344) (lf 3252619) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638710399003) (lf 123709085556937) (lf 62129856897071))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 14630469639) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015844126878) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3391797) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449485359) (lf 10201579544) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 123709890896033)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 14227914836) (lf 101716973625493) (lf 101716973625493)) (lf 630853) (lf 132506789388489)) (node (node (lf 2617548835) (lf 3539325) (lf 2617548835) (lf 2617548835)) (lf 104466155389082) (lf 5704933445) (lf 131957436039342)))) (node (node (node (node (lf 1597575) (lf 1153054011328954544) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 12482723845) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 14899789974)) (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 139103322218709)) (node (node (lf 2214797333) (lf 3277119) (lf 2214797333) (lf 2214797333)) (node (lf 62125695688745) (lf 123157382692916) (lf 62125695688745) (lf 62125695688745)) (lf 4899528713) (lf 6778806309)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (node (lf 3825639449) (lf 15033417824) (lf 3825639449) (lf 3825639449)) (lf 100949364644900102929465414) (lf 130857655943338))) (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 15704342533) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 52233044189211)) (node (node (lf 5570224147) (lf 3293473) (lf 5570224147) (lf 5570224147)) (node (lf 129205167055019) (lf 15301640209) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 1269787) (lf 3375433) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 131953878499386) (lf 132503030833321) (lf 132503030833321)) (lf 58829979623499) (lf 56631493189671)) (node (node (lf 12819095703) (lf 3309935) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 16107110512) (lf 66524816023577) (lf 66524816023577)) (lf 62127843418185) (lf 8389533773))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 95668787273862) (lf 11274616839) (lf 95668787273862) (lf 95668787273862)) (lf 8523341883) (lf 999920078253801626)) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 499757) (lf 102264782405656) (lf 499757) (lf 499757)) (lf 112713432342723) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3227987) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834789) (lf 119860189937736) (lf 33538661834789) (lf 33538661834789)) (lf 129207314800843) (lf 66527500754985)) (node (node (lf 106113677910169) (lf 3449251) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455804051498) (lf 8265082710607389065360) (lf 61030076833871))) (node (node (node (lf 385041) (lf 3178765) (lf 385041) (lf 385041)) (node (lf 128105521160359) (lf 15301640199) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568176) (lf 53332555767837)) (node (node (lf 1677910035) (lf 3359031) (lf 1677910035) (lf 1677910035)) (node (lf 4228243495) (lf 109962437656616) (lf 4228243495) (lf 4228243495)) (lf 43435608825923) (lf 1153045214564941984)) (node (node (lf 6241624093) (lf 3162463) (lf 6241624093) (lf 6241624093)) (node (lf 101167217803412) (lf 138552693194836) (lf 101167217803412) (lf 101167217803412)) (lf 14832738507) (lf 131957033566408)) (node (node (lf 3422871587) (lf 3441023) (lf 3422871587) (lf 3422871587)) (lf 68723839311931) (lf 6241820741) (lf 7584210993))))) (node (node (node (node (node (lf 286727) (lf 132507192074417) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 121510330671253)) (node (node (lf 647215) (lf 3326221) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 15704580202) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 105180088500219139439820828)) (node (node (lf 10268893331) (lf 3211577) (lf 10268893331) (lf 10268893331)) (node (lf 12819243183) (lf 11275124776) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 14832345243) (lf 3375457) (lf 14832345243) (lf 14832345243)) (node (lf 4228276247) (lf 128657491050586) (lf 4228276247) (lf 4228276247)) (lf 1695823) (lf 7449960523))) (node (node (node (lf 1089541) (lf 8121032761) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 13422862408) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021045) (lf 5704851481)) (node (node (lf 663569) (lf 3424537) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197630113) (lf 139103053717661)) (node (node (lf 101715094462613) (lf 3440961) (lf 101715094462613) (lf 101715094462613)) (node (lf 91880723694654925561987088) (lf 12080578612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 128108474179749)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (node (lf 3825541145) (lf 138553766936676) (lf 3825541145) (lf 3825541145)) (lf 13893198023) (lf 8389533803))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 56627600613411) (lf 1089656) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 50033349713947)) (node (node (lf 10403094675) (lf 3522851) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13356277955) (lf 12913288357932668928030)) (node (node (lf 50031738740763) (lf 3244363) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827363070096) (lf 116561118134336) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 35736342749209) (lf 3457393) (lf 35736342749209) (lf 35736342749209)) (node (lf 101716973658265) (lf 16912466044) (lf 101716973658265) (lf 101716973658265)) (lf 101553901350691461298487312) (lf 13429788193594112835628))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 12483354682) (lf 57727112241189) (lf 57727112241189)) (lf 96114251527134608856825886) (lf 1810525)) (node (node (lf 99516339626131) (lf 3260715) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 123155503644696) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 981886983818403986) (lf 3424597) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638464533) (lf 131954818023496) (lf 31339638464533) (lf 31339638464533)) (lf 1053962173398212802) (lf 66527500738633)) (node (node (lf 123708011454621) (lf 3219847) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559963) (lf 5704933443) (lf 69826438291503)))) (node (node (node (node (lf 548899) (lf 141303419314353) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1187973) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 14295793812)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 128105521160329) (lf 1106040) (lf 128105521160329) (lf 128105521160329)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 1253401) (lf 3506491) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 138549740404776) (lf 16040452267) (lf 16040452267)) (lf 927851487757353094) (lf 6913024067)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 1396149973103820822) (lf 14630764634) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 7449747535) (lf 7181262891))) (node (node (node (lf 565253) (lf 208915598639164) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138589) (lf 8120967193)) (node (node (lf 1712273) (lf 3277083) (lf 1712273) (lf 1712273)) (node (lf 102816082665643) (lf 13422960712) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 9298167940976811278492)) (node (node (lf 101715631349909) (lf 3424579) (lf 101715631349909) (lf 101715631349909)) (node (lf 97318524526761) (lf 109963645616186) (lf 97318524526761) (lf 97318524526761)) (lf 1044949476249747652) (lf 127558718357668)) (node (node (lf 10805829787) (lf 3539307) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 983142) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 7181475917))) (node (node (node (lf 79791760533807327459983364) (lf 141304224555201) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 1089662) (lf 56628003266595) (lf 56628003266595)) (lf 4362592303) (lf 12765561280206010400794)) (node (node (lf 29138736029715) (lf 3309861) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 1187960) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 15101321423)) (node (node (lf 102815008792731) (lf 3490127) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187603) (lf 12885737536) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 53328528777241) (lf 3424627) (lf 53328528777241) (lf 53328528777241)) (lf 101716906541208) (lf 123709085573321) (lf 69826572574827))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (node (lf 89462576903014139050622984) (lf 13422878792) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935583390) (lf 53332555816989)) (node (node (lf 117108525703317) (lf 3244337) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719403) (lf 131951596797976) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (node (lf 11363446580124630417428) (lf 119860995244116) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 66528037642281)) (node (node (lf 8265006124671624773776) (lf 3441021) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 104466222637210) (lf 12470404363979179180050) (lf 132507192090799)))) (node (node (node (node (lf 1597573) (lf 1085498367650955440) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 11275378728) (lf 55528894275619) (lf 55528894275619)) (lf 95507501207548606221221916) (lf 14966907031)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 1106046) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 1677910025) (lf 3277117) (lf 1677910025) (lf 1677910025)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436416071) (lf 106993846205060452603936802)) (node (node (lf 1302559) (lf 3391845) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 131407411765419))) (node (node (node (lf 1613957) (lf 140754468700348) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 15301910628) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971885) (lf 1549304248956157976)) (node (node (lf 3422724115) (lf 3211553) (lf 3422724115) (lf 3422724115)) (node (lf 129205167038635) (lf 14630920282) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 53332690034767)) (node (node (lf 828746454143238280) (lf 3211591) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849705) (lf 125356808634426) (lf 132503030849705) (lf 132503030849705)) (lf 1044949476249747592) (lf 57731273482279)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 15704457322) (lf 66524279119897) (lf 66524279119897)) (lf 53331750412361) (lf 8389533797))) (node (node (node (lf 7379382255801213173892) (lf 141304157438144) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 1187975) (lf 96218610196643) (lf 96218610196643)) (lf 69823350956063) (lf 121510733373595)) (node (node (lf 46731190542357) (lf 3375401) (lf 46731190542357) (lf 46731190542357)) (node (lf 401453) (lf 1187966) (lf 401453) (lf 401453)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 120409073885339) (lf 3342673) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840803) (lf 138551351017536) (lf 3959840803) (lf 3959840803)) (lf 129207314784459) (lf 62129454243913)) (node (node (lf 87046200935750735069642768) (lf 3375481) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 33539064487963) (lf 132505178579145) (lf 69826572574799))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 14630838362) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3424565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 141302345474209)) (node (node (lf 6241394717) (lf 3178845) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 761933) (lf 132506789388457)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 5704933397) (lf 131407344681134)))) (node (node (node (node (lf 1335443) (lf 811091) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 12483338298) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 6510256201)) (node (node (lf 1187857) (lf 3293461) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 123709890928797)) (node (node (lf 3825410069) (lf 3309887) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446959) (lf 125356405981236) (lf 62126769446959) (lf 62126769446959)) (lf 5436416069) (lf 7047258181)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (node (lf 8120639541) (lf 15301656676) (lf 8120639541) (lf 8120639541)) (lf 14027448523) (lf 130857655943338))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 15704563818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 51133398278219)) (node (node (lf 3422773267) (lf 3359011) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 15302008932) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 32437673631771) (lf 3424585) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607917) (lf 12483231802) (lf 132504104607917) (lf 132504104607917)) (lf 50033081278531) (lf 61029808136231)) (node (node (lf 14966579351) (lf 3342703) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 138554572243056) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192781) (lf 8389533741))) (node (node (node (lf 630801) (lf 3195139) (lf 630801) (lf 630801)) (node (lf 95668720124038) (lf 11275395112) (lf 95668720124038) (lf 95668720124038)) (lf 69823216705583) (lf 122060556427418)) (node (node (lf 83418980732527781374738436) (lf 3522857) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686315) (lf 105563317338136) (lf 11879686315) (lf 11879686315)) (lf 117111478853827) (lf 6510338129)) (node (node (lf 120409073868947) (lf 3277139) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834773) (lf 123158724870216) (lf 33538661834773) (lf 33538661834773)) (lf 129207314768067) (lf 57731273269289)) (node (node (lf 123705863954585) (lf 3473785) (lf 123705863954585) (lf 123705863954585)) (lf 11584834534455804051482) (lf 8855378520966094717072) (lf 61030076833839))) (node (node (node (lf 647185) (lf 3195149) (lf 647185) (lf 647185)) (node (lf 128104447402121) (lf 15301927012) (lf 128104447402121) (lf 128104447402121)) (lf 11806208975238779568160) (lf 68725987057741)) (node (node (lf 2080579607) (lf 3408183) (lf 2080579607) (lf 2080579607)) (node (lf 7449468967) (lf 116559507521576) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 85837127663781805736280084) (lf 3211615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103366241058964) (lf 14228111444) (lf 103366241058964) (lf 103366241058964)) (lf 14027432133) (lf 131957033566376)) (node (node (lf 6644097059) (lf 3473791) (lf 6644097059) (lf 6644097059)) (lf 33539064504365) (lf 6241820693) (lf 7584161873))))) (node (node (node (node (node (lf 548871) (lf 141303419363537) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1106053) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 14765695172)) (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 16107044871) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421857) (lf 123709890978005)) (node (node (lf 10671562903) (lf 3359035) (lf 10671562903) (lf 10671562903)) (node (lf 16040468655) (lf 128654135607336) (lf 16040468655) (lf 16040468655)) (lf 13490512067) (lf 6778806339)) (node (node (lf 10805813397) (lf 3408225) (lf 10805813397) (lf 10805813397)) (node (lf 3422871575) (lf 131956025983066) (lf 3422871575) (lf 3422871575)) (lf 5436465227) (lf 7449960491))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 14227767301) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021037) (lf 8120868889)) (node (node (lf 1187977) (lf 3162395) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 12885426193) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 9298167940976811344076)) (node (node (lf 88520954929289) (lf 3522881) (lf 88520954929289) (lf 88520954929289)) (node (lf 91882494582086001678942224) (lf 138550545711156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595147913) (lf 15571132612)) (node (node (lf 6375596055) (lf 3228009) (lf 6375596055) (lf 6375596055)) (node (lf 8120639529) (lf 15301853284) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 7584178253))) (node (node (node (lf 1630343) (lf 1720444884026638398) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 16912449541) (lf 3154452519) (lf 3154452519)) (lf 4362592315) (lf 12765570287955625001034)) (node (node (lf 10403111059) (lf 3178789) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 15101321435)) (node (node (lf 50031738707987) (lf 3260747) (lf 50031738707987) (lf 50031738707987)) (node (lf 434227) (lf 119859653066816) (lf 434227) (lf 434227)) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (lf 106115288604825) (lf 114912858317001) (lf 13429788193593710182444))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 12885426183) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405487) (lf 53332555817045)) (node (node (lf 117108525670547) (lf 3309867) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 125354526933016) (lf 12684992677) (lf 12684992677)) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 1286173) (lf 3178841) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 13422755912) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 66527500738601)) (node (node (lf 123708011454617) (lf 3375485) (lf 123708011454617) (lf 123708011454617)) (lf 103916399583387) (lf 5704933395) (lf 110620845065368920025317422)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789224625) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 10200743941) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311901) (lf 120960574849172)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 16912449543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 18143619768341) (lf 3522875) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819226791) (lf 11275321384) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 6913024035)) (node (node (lf 14832345237) (lf 3195235) (lf 14832345237) (lf 14832345237)) (node (lf 1396146674166186006) (lf 125359358771296) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5302214727) (lf 61030076801099))) (node (node (node (lf 1122437) (lf 141304224522429) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472885) (lf 8120770585)) (node (node (lf 1204243) (lf 3522845) (lf 1204243) (lf 1204243)) (node (lf 129204361732267) (lf 14227767313) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 9298154428528259072156)) (node (node (lf 6789122479188201341064) (lf 3195205) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (lf 936859236700815496) (lf 15369535652)) (node (node (lf 10805829783) (lf 3178861) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 16912449638) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 7181475885))) (node (node (node (lf 79791760605864921497911300) (lf 141303419248833) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 139271) (lf 6912532515) (lf 6912532515)) (lf 4362592287) (lf 12765570287405265141786)) (node (node (lf 29139004465171) (lf 3162407) (lf 29139004465171) (lf 29139004465171)) (node (lf 368683) (lf 16912449553) (lf 368683) (lf 368683)) (lf 55530236715075) (lf 15101321375)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 128655746220096) (lf 483379) (lf 483379)) (lf 129206509478091) (lf 57731273498697)) (node (node (lf 53330676293661) (lf 3473779) (lf 53330676293661) (lf 53330676293661)) (lf 105565532782744) (lf 132505178595529) (lf 69826572574823))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582308) (lf 14227767303) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 864796144299262110) (lf 51133398294605)) (node (node (lf 117110136316053) (lf 3309873) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719399) (lf 10201530392) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 141302345490593)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (node (lf 11363464594523139899412) (lf 123159530176596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630859) (lf 66527500509225)) (node (node (lf 8265006124671624741008) (lf 3473789) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 855787295844155546) (lf 1744981) (lf 131957436268750)))) (node (node (node (node (lf 1204359) (lf 1153054011731607728) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 12080021509) (lf 29140078370853) (lf 29140078370853)) (lf 95509714830349899919622172) (lf 1826967)) (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 10200743953) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 139103053766813)) (node (node (lf 3825410071) (lf 3309885) (lf 3825410071) (lf 3825410071)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 1876069)) (node (node (lf 2214846491) (lf 3424613) (lf 2214846491) (lf 2214846491)) (node (lf 4362543157) (lf 15033368672) (lf 4362543157) (lf 4362543157)) (lf 7449731143) (lf 15973834954))) (node (node (node (lf 1105927) (lf 140754468700348) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 835589) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971869) (lf 1794139)) (node (node (lf 5570207763) (lf 3244321) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 828750302635278472) (lf 3227975) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607919) (lf 12483084346) (lf 132504104607919) (lf 132504104607919)) (lf 1044949476249731208) (lf 61029942616103)) (node (node (lf 12819095707) (lf 3211631) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 138554169589866) (lf 35737953443865) (lf 35737953443865)) (lf 62127843434569) (lf 7584129101))) (node (node (node (lf 7379454313395251101828) (lf 141303352131776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 10200743943) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341807) (lf 122610245001371)) (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009381) (lf 92369177608216) (lf 4094009381) (lf 4094009381)) (lf 97926090784102505085681668) (lf 1843297)) (node (node (lf 102815008776339) (lf 3162451) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 12885934144) (lf 3959840787) (lf 3959840787)) (lf 120410416439491) (lf 62129454243881)) (node (node (lf 87046201075363972919820304) (lf 3408249) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064422427) (lf 132506252353741) (lf 69826572574767))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 15033171975) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260913) (lf 68725718605853)) (node (node (lf 7822230220957683957892) (lf 3473717) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 102265856147496) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 1153045214564942032)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524836) (lf 131955623329876) (lf 103366442524836) (lf 103366442524836)) (lf 14027432139) (lf 128108474212521)) (node (node (lf 6644080675) (lf 3383707) (lf 6644080675) (lf 6644080675)) (lf 35738222026805) (lf 51132995624981) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 811059) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 12885426181) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 8120967253)) (node (node (lf 139273) (lf 3211543) (lf 139273) (lf 139273)) (node (lf 58827026554915) (lf 12080021521) (lf 58827026554915) (lf 58827026554915)) (lf 141300197728417) (lf 139103322218701)) (node (node (lf 84626873552489231146975240) (lf 3350935) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737416605737) (lf 12080431156) (lf 35737416605737) (lf 35737416605737)) (lf 99135754491495030974873608) (lf 7047258149)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 4362543145) (lf 128658162139236) (lf 4362543145) (lf 4362543145)) (lf 14027448519) (lf 15772237994))) (node (node (node (lf 581639) (lf 210015244632158) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 16107044869) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 51133398278171)) (node (node (lf 5570256915) (lf 3391779) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 835601) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570650179) (lf 69825364451407)) (node (node (lf 50029859676187) (lf 3457353) (lf 50029859676187) (lf 50029859676187)) (node (lf 132504104607913) (lf 138550948364346) (lf 132504104607913) (lf 132504104607913)) (lf 58829174300739) (lf 13208364209916567371846)) (node (node (lf 14966841503) (lf 3375473) (lf 14966841503) (lf 14966841503)) (node (lf 94300641436780481642561560) (lf 16107159664) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 62128917192777) (lf 8389435469))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (node (lf 1384489) (lf 12080021511) (lf 1384489) (lf 1384489)) (lf 69823216705567) (lf 999920078253801626)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (node (lf 11611234469) (lf 109961363914776) (lf 11611234469) (lf 11611234469)) (lf 125907571876035) (lf 6510338081)) (node (node (lf 837756402579759250) (lf 3342675) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 125357748158536) (lf 29140480991253) (lf 29140480991253)) (lf 981897982156300482) (lf 66528037642341)) (node (node (lf 123708011454623) (lf 3506553) (lf 123708011454623) (lf 123708011454623)) (lf 11584834534455803985946) (lf 8855446076609906966672) (lf 69826438324303))) (node (node (node (lf 253959) (lf 3244301) (lf 253959) (lf 253959)) (node (lf 101716705222821) (lf 835591) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779502624) (lf 68725987057693)) (node (node (lf 2080563219) (lf 3424567) (lf 2080563219) (lf 2080563219)) (node (lf 7449600047) (lf 119858042454056) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 1153045214564843680)) (node (node (lf 10805813403) (lf 3277151) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832771277) (lf 128108407095464)) (node (node (lf 3422904355) (lf 3506559) (lf 3422904355) (lf 3422904355)) (lf 33539064504349) (lf 5704818709) (lf 13577312605488242360368))))))
set_option maxRecDepth 524288 in
private def p2466029 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ba69cc58109e934de41888330862304269ac6b7171134ce0d781bb0959304634b8c109a630f1c697c1e7026d34b621783789a571b3437b4d29845a008a437c8db10de27744134d2783ce3212649c8f91926209a692c33f0951348e11387289a43095414a493f938e24fa68fc9f50ed621cc4ea88269a3b008c68dc4e50e4d346634d84eb0c2133c66788a3a9a2f0b9c03b4d1588a22102689c30904b9344663189e69a1f0fd44194d0d88a2210a685c02b004e092c3ae82709a0f341c51b4d098dbe1202683cc571465246e44689b91235244e4f289129a0b10d44194ce38d1620da670c691107133761198c7a8b1b162c2c64cd9878232d2663c3c11909330e34d883a992721c44f0497b93c625ea63cc41906ed22461e0833f094d21a60438869112131ce20083dc98d305743314bcf898a1432436c7e3107d21ae1a3836c8713109441c4385822e03e452186270c5a18bc5138a2f1446292c4368a1f18d228dc1c4838518f221cc4ce89f510d628fc3a987cf198521ae0158029004e31cc41389d713ba21ac43788f3132a236c1b68c5704e2285c5198a130ee62f3a639c7490eb6284c19f8c7298f300ac01488f113aa0db46704c69998e292c3168a2f0c5e288c3138a27022e28dc6348c93142e3364015802719c6210463c8827142634144f04c69822e0e1c6344cc781f2292c3168a2f022e213c51f8cdd146e0e245f087530f9e2754439899d13ea330e3a2883f18db13e4359861a90db290c5258117022611446618cc7148e292c3168a2f0c5e288c3138a27022e044c51b8c6d104e275443989f510821f3c51f85d910d9341613888dd90e22372661c4751486292c3168a2f0c5e288c3138a271986291c42985d9146e21b4636ccd9142e324c205873718d921b641389d513ae2764439886b10da27d44ca89251082315c24087c914660c5c3b9881491b3276c46c4d0398c6264a680cbe5105933fe4fa887313261c8a67ec07719f713b43974c57805a00ac62b4be597ca23d267cc7cf19ef1c0c39f4cf58e061d0a679c7030f9e1d2c3a04cf18f5628ca677c83f18c62612676c30f013533ae63b89228b1b163441f49119222105a63bc9eb11e531a65258241148618b43178a2f144628dc1258a1318f231dc6344c798f921f3c51f85d90ef20cfc40c4c6991e227546348be118f133a62ec8ce78ef2206a634c02b0052209c1b687490e9a285c6348a3299cb27ac4ca4ce393ea27ec439886d13aa23fc1c5834719c3209c66c8a1699bf2fdc46a4cdd946e290c3168a2f109e28fc66dcbe10f9e319a66cc7490e9a1d6c5198bcf1425335e3ec874699ab139c3034cd391f627dc4904cd190da2762667c841199b1cdc4134ccb91d2229e4f188a69987292c313862d0c5e289c5178cc3144533264ec89db1249331e313862d144e28bc662c69b1061330e424869b147e181c2758a3317b627544ec887310da27d449288410ff61202660c1bf08e132fe4218599108132f6043814b111222a64f288a8996f32dc4784cbb98ca210a65cc7d5107d32de43989f5108532d619f84ae996710941f64cb184661ddc3944caf93ba30743a04cad909220c2655c4ed00ed32a61fd882c994f21bc46d4ca5904623c44fb89c899471b442ad866299431b1c32e4c9f883e20ca64ec4e10c0d326e3518830993320b464bc9d7192b27ac4f44c93805600a41a3836d071632465fb88f0991f21ac4cf4c8d8d6e210a645c5d90dfd32262128832990f08cc3944c85867e12c2641c3f707b532062ae866298ff1a1c32e4c7d90e223e263dc7750e5131e619f8a3e98ef21cc4fa884098eb10c403b4c738bb2213c40d4c7193ae27ac479836c92c727ac4b14c6f933223da636c10f108131ae275873098d30f04119829098cf2104632c9d518c727dc4fa4c61947e1ed45194c5f9872275262ec7ff13b2276c4e14c5b8cd620b262cc4ff0e7d315e381872291a7274c4694c5587b6241e439890698a70d24628c02b00520db2627c4eb0a6d313636786fe9897222c49bc9d3126d31263858822988f13e439f4c23984623ca622c5e3144d310e21784b0988310bc4194c3f915a23964dc88e4987b0d242008368987723c461cc9f7133930de2c08076986b134c3914c338f761ef40324c3181d2182a617c42b00ed30b62bd8830821f0d1c4fa89fb10e621b4478892111fe0dac23e810f071930ae15e87a098531c143c94c27855a0fba612c995184727ac4eb4c2187161d0460fc901183b271c4d14c1b81960db2609c87b182530660ae865c982f11a41f6499990de266260ac24b0715304e3dc806498231a5403b4c0f899a1832606c5a90f3d302e4448c0980ca217e42f887c980f1f2c3a04c058f462e4a601c85b01a2300642c800e97ff15743cf4bfd801e019442c89e310f52fee1c58bf993aa2fde4fb88fa97e72fcc4434bf592822fce4f1894e97e3109c41c4bef88320fb25f6c45b10811416282855709952fae127825117d3003c043885d13ca22225f3c889010d2f9643689ec97c7131c3cb4be18ea6209a5efc20d0e5d2f76272872e97b71d7c4134bd981d218325ebc4eb0e5d2f562758b5c97a713ac3934bd181de18325e7c4eb04661cb25e6cb1f0ea62c8a5e5cb730ea62dda5e4c39d07462c4a5e3cbc717462eb43a58bba978f2f1c5ce875317412f1e3a6875f1755) (ReplayFast.packedGroup 6 0x2ad46fe8ad51baa35f2702cc65107d37f656688db157a1d3443d869b15722ad44258ad515521adc22883a31bf338444214d7d8d6e209c4ec89db13f6210c6868aa9015602a46be4ddb9b3e20fa43dc8db157a1e3c05680a900ce01ac56886ad0dfe21ec6ed884f15520e8c566487b959a21ec46d8abd1b631d34560487b959a1e3c033806b0d5a236c55e8ad10cca02b405486ff156a294404e8a09104e1ed44eb89d9159227ac4ed884f13d227ec5548ad5105a1f043df840f00ca21ec4f18451110e210442185990d82021c3f28ac091b7236c56a4d299952313e64b882691b736c4033806b0d5a1abc568878f015a02a437f80ab011628340468665159a2b046ee88db1542375441389d713b227ac4ed89e913f6354c4168aa907ea213c56487f30f9e1e944208ac5088a1e5c253855f003e131c264860d0c36049407948db959a19945608ddd15a202b40538a0d14aa375441389d713ba27ac4e389e911b620b41fa8c4f155a13ac297860d0e5e141c0748d28989f2b043c78c4f1bf21814077872f153208341198a9d049601241384df98c1a1c941be4c4f9582283452a8c4f0e4e1ca430d84e5041a08cc1168a9d0046092c082827100922a626eec7490eb237726d1c45113b2276c4fd8d651b4621026dbc4511ad1313e52a808d189e2f3c3934db18f1e02b40548dfd159a38145648db11bf21dcc6db8ab89c0b381c5668ab50cca382c5568ad51c0a1a6c4268ab11552178c70684511c1e1ddc5608a9d0f9e0ee4709c8411c2331944134e0f815a02a40538537099a2b043e78627153221044fd89db12ca27643018be101960e5409c4e0d8ea62b02702ce0b155a2b545668dfd156a019c035866515721aa462787491c0a2b02705cacd1c162ae434d86231561382e3148acc9c0f2b346fe8ab50f1e02b4054806700d6199437f8ab90d5236e45648e07189e36da703c7491c0e2b02704c6291571381e05680a90dfe2ae456a8e058f9e02b405386b7107e27ec4fc89db13d626844b78629155a13ac29784f90e7e20743858647158a380e29c87969c0327f43ff8dff938e27126fecdfd011602343f94dfd8f1e02b4054806700d62b346fc8ab90d5218a45568dfb8ee62f4a6fcc8490dfd37de54e83c5154137d622588409be70fdc1a4836a9117222c0434df19a1e11f26f7c773103537b64258816931726344c54d87803e05746c34deb87da19543cb4de98c3e2ac26f3c0f90719379654c80ef078604e26f1c401105937765568c4f815a029c6274dcd8ef22a726e5c24b071d356e3b98ac10e062af23c7cacd1b9637345688ad50f1e1acc6ea8d5b15921ed455e8ddd10e721cc4fa8ac11bc31f3c41f4d5b815a02ac6ad8749104e275443989f5107e377e3e488169bbb02b405580a713aa209c3a4881b15921dac6278aac9ae31c0c6b84ddb8f6a2b226e5cdcb159937663f987969b97023404486e70daa194c55c8dcd15aa1e3c35988551baa372c24784991bb6209c316862915322ab41e38dd91539376e4ea887313ea210c22d83ed1549376605680a70e921d9c29b84eb1579372e31686291532372c5564dd7888a0fd42534dd58152029c1ca839d07522a8454c80ef0271374e688882c9ba31dac4134dcf992a261a6e6c78f011a0224348869b0da9372e3c780ad0152029c09b81390c2a3726302852e9b8f1f2c385873e9b8b18b454c4dc3895a2aa26e0c34706d136fe27c8d8e981f032c6074dbd81d20df26ddc3c901de0f3a6dcc0ad0156205a6dbc629155936d6266852e9b67086c3914db1815a02ac40a478f8f1e2ae46d88ab09897140c62580869b63187c5664daf81ae0db26d6c24b0e811e3e3c78acc991f092c4118741191e272a6d5c4511a1a36a61c58da793f636964ed88fe9b3f27ec621c9db13411e3e56a8c4315420e741a386c7156a2ac433285e30d661e3c4fb8d9e8f1f25b44e489f50c8e208c41f85390f1e368e3e48da18f2e2b126cdc7cf1581310e3638ab515621b9c6cd866515aa178c62186b3015602a46cf887313ea34344218aa9088a10bc2564d9f9b3e3672621c0ab01520e541d18c431551367e4ea8961015a02a405388270e92188c55685350a6e185426681310196180a6cec6271531366e03580670d621b1c3574d998e86092c54e4d97826e2a626cac3f51059364e1258d91864609ca6c7c7c90e7d36363e6883e9b171a4432c4d8987ea20e26c3c5610cc5361605580a70e921d9c14c8a9c9b072804493c47d10e321c44934d818fb21cfa6bfc34f071935f6222845b095a107c5524d7b8fb21d026bcc6650c1d35de1c5826108f535d6223838c9ae713343074d7184961d0a6b7c5e50bce2ff26b6c691106135ae3e4881490bb279442e4c0b9816021a6b4c3470719359e3c9856f0a8935963ec8d149ac7034c1b54d6187ee11f26afc3af06920fdc1b44d5d90f601926adc0ad0156206a6acc6b3108d355e1a6885a980311141f5485b90b630026aac3f50959354e205882c9aa3035c1b54d4f810e1f9c44789811375353614e82a30c92191c0a081470a8614ec5fe494193c6250221ec4c70af213d221dc43d00e210ea6a5c84b193720cc64d8c749a931c0c5d64d47905a279c6a2c87313ea2fb26a1c5d7103531d62198c749a8315f43934d3f9a7e1a7c4184d3f906220cc3508c749a7b30b42af4d3b8b02)) (q (ReplayFast.packedGroup 6 0x97c5388aaf144e29bc5588a2901f21e6c38b8777133a2c5c1a38b7d16f2306c1ce882713ae27744ec89d513d6271c4ed89f711e627144fd88fb071a0e3c23184610482093c7248ae11ce62dec73a83171cf20cfc5bb4e798f9e1ffc3de858d010e22244f28e7790fa2324619822101a60db273ac4a9052239a61fa820d06d139263bb810700a2041414b82950666089c04d80230a12392260dc77716f2267458b834701f2306c570839b104e275c4ea89eb13ee23cc47d838f048239a453888db021606d41f64c1b933a2c5c3bb805116f20e74413834713ae27544f589f711e623ec1c78241052e0a54252820d183604e2735c4df0e4d39a61fa849d1cd126761198c788f3729c45588b710e062de45be899d0f362b841d48e7316f61ed45bb833f0ef239ac25481af083a392c0f54e73883e12ac46d81af021539c67388b7b0f6a2ddc19f877909520a6414b84190836081411e4e7180a229c45588a29083e12a425583330672078404d80770a12171c29784db1a7220da4cecb7116f21e6c570899d1cdf2ddc4278e6d8c5a2dba735c779067e209c4ec89db13f627744e389a313ae27ac4798e4f094e1f241fa84190e82210458b8241070639a61b4820d0521396e0d7849f1b3526765bc8b7d15c20ea441389d913b627ec3e78e5b109a2dbc20f8a71156228a446d810b036a06f40d7883f094e1adc19c8b6d182219723cdcb7116fa1c0c5388a2900a204147348b77067e1de414c8297041a0904102802304ba141c18483110a66133421e87230f36264c5ba89f70fb226743a04e69820a041c5b88ab114521ed45bd841f07d60fb43d1883916ea061415a8c1102c1399e72d8b769ccb06b40bf81ea9cc713a403b4e61909e204a697c0511a5d397e0288d309cbb1e8c5ba4e5b8f6a2dea72cc33f1025395e3d28b749cab2ddc71f8b7a9ca715642654e518eee1c9a40cc84f0bb22062727cab11452129c20e841b00ee39362ea88149c97176440d4e4989be14ca723c15107d9391664a89c09c8713a43934e41872a0e7458b8419094d24ce4f189329c7f1ed45b84e3d8e061f3c3a04e3b8f6a2dda71cc9db13421d02236c34f08b60f72235c46d012a11aa71bcb01172a2e6c5998323089611ea71acc2306d138ce35286a300ed38c634f86a100ed38be0398075087138b63a6882718be1d0a715c37b06ee063407a4e2996720fec5a74e27806a1cb2712c39f1c470d3c223838a9c43272c4114e1f849630863858c2099db01146764e1d806200d43064e19860a205a70bc7030e0a2ea2443c9e3110d383e26385609bbb00c401a860e9b9b0d241b44dc3983e0e2a6d9c2bd0f3d25964ed89649b4715743cb4d998f6a2b426cbc9db132d23fe47f8acc914b276c4524d5b9c2e27f268ec7030ea236ca49ec9db127923fe70788fe954b13e46c749f590021e5a47fcad515a2365c564878f015a02a4033806b0cca23fc5528ac11a3a209c6ee89f49a3b02b405580a913ae27644f589db13d227ec41683f5102e1f24420844508a2370a552c8ff0f1e02b4054806700d637544fac6ff0d6123fe4fa8ad515a2365c564806700d6199456088ff088a114422d8aa9154a213c3588ddd104e275c4ee89eb138e27a44d1882d07ea21ec56080ab0152029c0458069141a29541f683eb0caa057468e8abd0e061eac5628797057a1f24400825d0e82092c54e8891047a0a4a68ecac115aa022c5068a55011a356c3fa8801057a34726adc0ad015620543cb8775158a2a74667c70b0fb236b24facd971592019c0358dd507461ac44278aa891ff23fc07c8ac115aa2b446cb8ac9015a02ac045808900ce01ac6ad86b1109e2aa42388d9913da279c4ed89f713b227d46674d9990f619944168ca91aa60fd45528aa107da19546d188270e9a1d6c55e8cdd1539356e5608ad51b2e2b2443d878f015a02ac52a808d1bba209c4ee89d9138e276c4d189fb10821f243ec8815158a1e5c2ae861b09f214343bc8d5b1b3123fe47f8ac0999f209c42087491ad523fe56a8d97159202b4055806700d623fc4278ab90d6218a46ea8ddd155a209c4ec89d513b627dc4fd88fb10820e443e4824b1b9a205247fcad515a221ec04580890cca2aa4238885507461a1c55886230c4e2ab454c8e1d154a38641fa882d13da279c4ed89f711fe27644fa8ccf07213876654834f13da386e6d2838c9c330e8c56a887b015a02a40538067141a0fb432a815d1b46209c3a4874d0eb614d455e8a9d0c32321c07b8130920724a44814e17983a1cfa6eec74d1bba2af270ac2330e5d363e6c787969b2f365c5604deb878e129a6cbcd971c1e2b4470687f7015a029c0458a0d011a01ac30c8ad50fe61f3c6f588271baa0e9c5588a9d0c462ab429785350eee2af427a8be30f562b126cbce0f15a238343fb80a9014e022c0468ac10fe62b543e78deb104e0e541d48d969bd721ec33289d713b227ac4ed89e913f61e94416884117da2b141fa84451bd62a92707c87b0d161a446f48ab89b37042c46dc0c707d921ee3c780ad0152019c03588db157a21ec35486af0dfe21244268ac915aa2b34554875f08a2366c705c8411c0f27ec4ed89d91bfb0e8c4134d7d8c0a04c243dcab510f61a6c55c8acd1afa2b2456a86b715821f3c41f89fb13b627646ea8be09afb2b3456088db157a1d3443d869b1572) (q (ReplayFast.packedGroup 6 0x18a44e28b5898672dd43ec8b7293d30ab418a49c596e623cc5bb8b7d067e09fc3a48e9e9347137c26548f38ff209fa444c7970af21c9a441c1b907d921f62eb86fc85170ad41f5427f96f209fc5ac8e5b05162de413f8a71156228a47378b6f10fa2ddc19f84a9095e0fd420c841d0836079c58b807700aa0d1c1ce88270bae275c4ee89eb138e23cc4d183691d2a08343ba8817051e2dc45b987c904821c6c3a0487d9cde2dbc5bc8b7d051609fc5ac8aaf144e29bc5588a291d122c5c1ce882713ae27744ec89eb138e276c4f488f3138a27ec7548883062e0ce43ff85b71d260e741a3884108c2118c043888913ca21f46898c3291073aa45bc8e89162e0e7441389dd138e268c4eb89eb11e627a41a3828b04be2abc51384a907ea107c5bd87b511063a145b94ea99c762df2744c28b083226745b887b51d11221e44380869d4f153c3cb4e6f9d4e2de2145cb7905162ddc4278e6e9d4f09fc752c62916b13a8e33f8e83882620b273fc2ff05fa0e2a73cc4631cdb1af4421428b96f209fc5ac828b1cb70f1c3178ae09c83034c209836a9a27104c41688db82f20daa145cb7904fe2d6446d8b7d05162de412f8aaf144e29bc5148b731a260c5c252849d07da1ed45b8899d0e522c5c74882811cf204e45704d1385162df471d8b7904be344c20c849f162e39041a3882713b2275c4ed89eb13da27ec47989cb1cb620fa689c7f7105221441458b7904fe29c45588a29094e0fac0f3805505320a5c73682271a25396e35987b516e22abc5138ab114520fd420e841b105a220c1b480770cca07dc10688230e6218e42bc865916d938ee3e78b7285172de413f8b590516236e5bd884d1c750a2e3fb882910a22df45bc827f04be29c45578a2715622dcc3bd87cf0e2e267458b8347073a209c4eb89dd13b227ac4e389db13d223cc4d189fb1d0a20fc35987a516ea220c1fa8e5b062e129414588da91071ef4416836906d608840bc88cd110630ca72dc4a707d6079c0ef82bb1cb6026c30d85ad0b4a1e5a73dc0651107260444148db96f21fdc13f825f155e289c5378a2916e61dec38b899d162e0e7473c882715c227744ec89c713b634c409c89c513f6236c3ff883f01ee16cc3598e71831e1be2737c27f1c972d6471dc62916dd366e3358b6c9a5f267458b479b9c762dc2251c4e30e4d09fe5b9879b078e128c13f8b77067e1de45588e7f1c9634ba13fce6f0f360e545bc83c707822c5c2518b7d068e2ac441389d713ba27644f589c713b623cc4d189fb1ce239ec5b8877704fe12b46cd8d2e84ff09fc3944d9b94e2077c41f86b31b363a0a750c4bd0e7d39fe5588a291cfd3a060f284ac9cef1c0c5b84e71883e2dec3da8b710eee3a02737c4a316fa2dcc3e487cf16ee392619f87791025217642e800e9a5f39c425644a39c922dc43bb879b072a2de41e08b170932128c1e38ae108ea097c7508b731a5e39bc5be8b79104e27744e389a31d0a27644ed89fb13ae27ac4798347155e289c5378b7b1cf2210417887bd1cee0c944f288ea9cef1ef473b4ea196e62df43e78b771d3f1f245388ab114521f645ba8799056a205415d85d50b9e01dc04d8e9d829a0fb242fc32500ca217c4754e498f362de41e38ae11c9239ba498c9d3126139263cd8b79078e39245704e9b85e20bbc1c54e9985760faa74bc20d0e613a562548e69053124be4f2892e9d272dec20f8e31106d3a46062818101ed3a3e103823c9d1b08241f54e8b80a204da731c05115c1265616f83ea8f371e6c5b948fb8f562dd23cdc25f155e289c5378ab114521e6c47d87170eee267458b8b79068e0e744ca8b7d104e275c4ee89eb138e23cc4e28e81095212ac18b833f06722ddc3e787ff0b66398c5708e791d1320cc5bd4e79873a209c4ee89c713461f3c74289d913b627ec4e289d713d623cc1a3884108c6118473c4e85849e1c3c3a04e638eee01440f08e630a6d3a065588a2907ea107420d836900ee08345f9c4e90e6126563bb8b79133a2c5c1ce83470a1e209c4eb89dd13b227ac4e389db11e627144fd8e8115c2265418b833f16ee2df43e787ff0ae234bc5be8aaf14de214436b883f108216342e081a908c22fca395c2270e5526563bb899d162e0d1c5bc839d104e275c4f588f31d022b844ec89db13f627744e389a313d239bc5588e85083e21344ca4e8596fa1f3c3fb8ab114522dec428883f0d663a141fa841d093e106c41680770cca3a1e2e986f89d0b129c0ef8e8394e22ac41f5861b09f2142439f809b0e160aec5ba491b8fa21f4c043891b08c93a060288135026e032c252836d041a0a6247dcab114522dc447d8e7b16ee0cfc3bc84a91cff107420d80771cfb175440d4e7b8f6a39d664f8b7a9ce339941f648fb91f62de47368e709ce71f6441f4e719cde2b825f9cbf3010d39b65708b711c931ed45bd8d2f909a39b260dc2bd07d526561f68e65094d23ee5b8879b1452014409b81db1ce2014409b8a71094a127c47d8779052e0a64102825d06120faa47dca2900a204d409b8187093e2de425281db1a5e11d45578a2715622ddc5be885111f62f6c1ce8b1717de03841f5816118f20b7c608883891f71f3c381850f04be275c4ee89eb138e1edc3dc8995138a268c71e8cf90482094427c828f041a1c8c26684b509ae14bc49885b313a61ffc47683248f37) (ReplayFast.packedGroup 6 0x294e39789f7840e27da524c76d104d28f610d8c3c941b0dec1bc82e70471281e1a483ab04360da2501c1d1076e120a4fbc2df046d27ae1a78447073e092c1c58cd308f527964268d3e93c71d2c67c40239482008a4e9ca2913a5274651089d0939f29244e749cd946227324e4ca451391271e52689c6937328f44dc49b1944a26c24d3ca19134d26465088990931f28e44c7498d946a26324c0ca15130125ce50e897292df28b44b7409b941a026a4b6ca0d12d925a65058968808300bc0204037940a00da48fc025123d276e0198e6480af00bc02b4053805e014a02ac02f00a9009e04f80268097027c025404f813e013a013c039004d012e01c804a809f00e4027409b940e026a00dc01b0135006600c809a802f005c04d40239512008a4e9ca71004527465348022939f2a4401149cd94f2008a4e4ca8d0045271e54a802293732a1401149b194da008a4d3ca610045264652c8022931f2a04011498d94fa008a4c0ca5d004525ce532802292df29d4011496d94aa008a4b4ca53004502460488022811f023c0114047808e008a022c045004501060208022806f00dc011491f9406008a049c0930045010e021802280cb247c032400f923e003a043c981010d21964c088649177260445d489d93022272462c9b9118922064dc888090cf26e443348639372218a4a3c9b9128d22f64e988bc90c3274c430495f93a6269a4aec9d312d1232e4e988ca9143274c450489993a6226243cc9d310f11c564f2871491872794461495b93ca26c24a1c9e5128523864f288e091932794464489793ca225a460c9e31181237e4f188de919f278c467494b93b6252a457c9db115d223e4ed888e92b327ac71044c393d6130a449c9eb1125255e4f5896e921327ac484492d93ee24b2458c9f7116122164fb8884925327dc4b6488d925222320d5c929035505f6494817c818324a4060490f9252243a2cdc98d0b3525364c689728407271c101482393a2208a4a5c9cd104524b64e488229257273c4114715931e1c52462c9910e2917b64ae85ec918725642f648c192ae17b245fc95f0bd922f64ad85ec8b3725342cd48b19296166a261c92b098522be49684c28407230c1014893917e080a447c8c1040522364628202910b22f410141ab916206aa0bec8af02f9030644980c0810f223c0434881911a021a032c88500c921fe43f806490cf2204032400f90ce003a432c865001d218e431800e90c321840074e758ea61d243ad8b0904661d646358b64821f0e6c087491b8f9e246a5f5c03d17d538b64258d3699af1c0c71645c18e16335a080c03b02010ca60518328864f028c193432b81460caa0e9c0a103a5075e05081d683ab02840ea40dd80520372192c0a30649087e015821e844300ac1104253807a094a281c03f0a05136601684d889af00b426b404d814a1702013c0270099012e013804a8b8b02942e245c3814a170a027c027009d036e01480da9ccb0b7c747499d878226725e7c047179d34ee01a8d3a9a7300d469c450d808e1432279c03509e5015e02080568bc302b42f045db815a176a2efc0ad0bbd177605685dc81e700c407940f5806203d207bc03101ed0d0e0558342868302ac1a0434581560d120f4c0a903d107be05481ee80a701040294055808201520f5c0a903d5042e021810a84b7011412d44ef806a13ba11fc033047d07b605481ec84b3011412c425d808a097212bc04504ad13d601a84f489e300d427844f7806a13da11ec033047908e60198238847700cc11d4237806608da71ec0a91cc9384e0188e909c1f15e4707443d806a10f242cc00f044221644f188c69a2707441d6847c8ff3212c64f427f84fe2de43fc8a711562119c234809b1c7a384c6894e3d84fe1fe45388ab108ce11a404d884f1a2738f45b747f98ff2344c73a4e6f8ab619623fcc7f916de21345bd8d1396f2344c3cd47f984fe1b5c4288b7916ee2df42228b731796344c3e78b710c521fe458b839d18ce2f824cbc55b0f3d1fe65388ab104fe119c234809b16b214243818b7d0f9e2de42478489092611145148c7906f20834117884113f6276c4cb87f910721c8c143818f099a01dc731c5c70a5d396e36886589893079c38049cb93d6272c6244e139cb629c4558827f08ce11a404d85d1067e2df42228ddf1c261d247274e5b873a0ea458b8ae10832079c6634e578ab61e5a71ecb790dae38f2727c8130b46206a689c27f16fa11146898b7316ee2f2c3e78e129c7b3a945b78b790ef2173c316850915c2276602885349343156c2d847f98e9a26844ec8e3d17c209041d48e63052d09fe3fc8b5916e609fc3ac8b789357271c4d54e479cae2dda697c6b30df123e602881388ff309fc3a48ab114521fe4697841d083601dc5bc8bcb067e39f23fccb730ff209fc3a48ab114522de45e5874d1096213c5b88b7d16f62dbc6898d2f07ea106420e841b162e01dc1a384e90e6208341b488f9125227cc500882d0db220fa697cb7304fe2de43a68b710e9229c45588a290e4e1ca469784e9046201da697c7270e52137c1138e470045344e1ca839d1a5d27161b488f593b623d24d4c9eb13511fe613f87f9067e23ce5e58b788ff309fc47987c90e92204c3fc8b7691e709fc3a488f316ee0cfc4278b7916de271424c849f1d4a1f2472749c591e62ddc5bc884f16de)))) (q (q (ReplayFast.packedGroup 6 0x2dec7ab89d518c620fc3e48f0918653d5e4138f558eb62dca7a4cbc11e9234d474a4f538f9e2fb27a8c211042e35ba648cc91140d3d264ff898b13f2255c4fd834907a22de45218a8b1712178c33386b71296188432486470282051c0a285391e922e8c3c48bb51e1220cc418879f03220b8418686a9057e1604103872e9e93130465b87050e12217400788b51292074c37185690b0e151a7a2c5e50bce216a3b4c769186928b657e86b98c3e2c2a101c2030d722e645188ab916022e3c58d8b9707661d9c41389d718ee281c64d8b488d73080c35c8a2d15ea2c7450c8aa1164e2c6435b8c9b16262c943b38ee69ddf17ac4304ee788960ee46fc4a2d8d72080c1a48f451dce0ecc5168ba5157a28d45c086b719362d2c22583f7108627ec50088f519a221c41b48ab59dde209a516c3b30ece209c4eb8c77140e3d2435b8a2d156a2e2c64d8b469e93086c1d983490ece209c4eb8c7706d22754631884307a63d247a58b8a9e9f164c6054f4d8e462f9c2b98c089e9731dc1b680cb12ae182c5128665103a19227a4c21b076631dc68783689e8f1f1403289b49dcf2e8c69a8bc1196e3b9a7a2c6b904062c345818a9d142a2bfc35b8c9b15f2112c42189fb19a22c2c76488270e9a2c127a1cec7104e3d066328a949e7f1e8c5c34f3d8fb22eb279dcabf14fe302a79cc32904e93cde3ad8b9c9e6b086c5124edd8ede2d7a607c62916bd1ae61018b29178a1ae45e14a2599ca31dc3918c0f06d91ae65d38b0f1d5a0ecc41389d718ee281c76e4203944a1ae45cd8a77173228bc55b8a3115722c045bf8b97163634f41d986bf0d822e4c1018b908d73289435c86b7145a2bfc55a8b1917162e241d98d3d170a2e0c3ad87d9104e3cce6a289d49e6318a45ad46b9944a29345e18a4b15262b4c56a8b0f178a2e345948d3d07661ad435c8bb91762080e3ad882713ae080c4ee4f2f8e223cb62f48958840730741a4870b12b217ac2f48f290e821f744458861054608441014f29849209145f44a25944a2e6c5e28b2917862c3c1d98bb10eb6209c4eb8c7706923ca4275860d01963cae687836a9e533bc45e14f278ede209a78ecef117353c6e1068d5e9de318a45b54a25944a2e645188ab916022e5c58d8d3d07662e4c5c8875b1d2f1f646dcce05104d28965128b27161a2f041d98baf0eb6209c4ea8c63107e1f3c5de8dfb1a8318a45b44a25944a2bd450c8aa1164a34f45908b1f0eb61f6441f8cd393f633447914a259d2e289466989fb19a235047818b0a9a832f4c75a875b1e35334e421883f1de2112c3e487d91b7220444098f1d067a334c6a04a259d2e1d2451289fb140223d46218cd110e23c9c79483af104d3ca61fb844b148a2b345858d3d07562ed423d8dcd04c235ea793ca2513f633447738f258e923c8e7638826944b0f444218ef108961dcc74f862914493c765108d3d169d3a5e74b844b108627ec50088f519a221c478cc3f7175a2c1478c83af1e2b357c777c26908f53a5e7778349175a2c1478a8629076627ec5b088f509d618340658e9706d93c5651c8ac1169a352c7784d419c66350478a4eef8e923bbc2258f1d10853c865858eff17753c7e191847a944b28945a14f1d93f6334478c4f1b904e0ecc75a4f19975a2c1478bc3b3104d3b9e7738b529e2b31d441d43fd87fa3c4e10b83689a7b34f4788ce3310613c3e2f585e9028a2fa269ec83305ce0b8439787990f3e13942d48d3c9e1b151c4a08d5c9de3210c41f844b1de13c263cb8831106630b47844f0b906220cc39385811e1306443544f0790e22802781ca9508b60e641258f029e0b36947624f039b4e3b12780c45b18293bfe19183ab08f53bf64fd89f9140223d448488711df70dac1ee8d1308fa05a405981970296037477cc89911553bde22d838c9deb1c2c3ec8ef392b227e441f4a25944a2ab464d4ef19dde1f3c5a88ac91482326a777ca391582326c5a64eed89d62daa775cbe70f5a3022774c45f08ba302a773ca45159a326a772c34f1da13b8e1fa883a9dc3051c5fe4edf913221fa76eca4d15aa326c5ab4edb956a006c00b801912dd27ae19189ea9db30d244ac4ed78f462ef2765cecb02913b56450888a9da72a54768c95913f13b3e0e9886711713b363818958996f112c65b8a069d9722a45f34ec99d920ee41d78af49d932be41d98b129d8f0e9c1ce8af4940f0fdc5034ec5869e0e2a761c2af0f393b065cb866b17113afe2d085ab0a693af622383fb08f516f62de85b918153aee4c687ab13713ae6078842d06f13ade1d483a715ad3ad6580862915f53ace0dc81609d630ef402482749d5f2e6c3358b8c9d5b2e9c3b38b0e9d5706cc0f54ea9861a0c441054e9f967a3a5654a8bc29d271eac5da4e91857a1e62747c5a70f2d3a262d585a70995399654a8ada9c4f07443714d7b8e1635ea67cca9519f138860dc815e9ae32ee43d58ba699f334345954a6d94da2ecc3d58ba099a700cc7134a9588b6210a548cb37069e116c1ed4a8d974e2c3c6b88bb0951300cc018837a95032a04542ca850c5218bc5724a8596ba18b456f4a81972e29f6577862b16cd29e6273852e94eb137429747638ec61db45d14057814e015a538c39f07422b5a536c7a50f6a2e7a534c7b5174529965c7862d15cd2986306818f0c0d29761a18a5985ba1e6252ac07302bd) (ReplayFast.packedGroup 6 0xdac1ee83db108202cc65e4fad8692275c4ea8c771212318c6e683db10820b647d64fe387323f8a7f9c20b012a096a7f7c01913913f8e0038f91869210047c840078c6e0d2420080070c6e0d242008de30cca19f47f18ff1108627ec4fc88f51b4a242462883dd1fb6067c1c6400793da279c47a890718c631446e683fd06d60f741ed88411086084405982f90d7a052c45588ad1132239406e82a70f22252c45e80071fde18b45654ff18db2378a7c8cea313da279c47a89071f213fbe35d86bd069210047f789ed13ce23d44838c6306d60f741ed8841019a32f27f7c6bb0d7a0d242008de30cfa31546048e7b17ce26cc7f7884113f627e447a89091fb60f727f7c34908021f8417c87d707b61f0c48588f5147931561a48c549dbf3b7c06e4fed955e289c31b8b7907663d5c7f5c3490802275c4ea8c9518ee24246318de31d460f74421867d0d7a3f6a7f4c00901b93f9e3c582a69fcb182c5bc4fe388022b2c5578c93157618a45558fe189d6181a7efc21117f93f7627286069fb70d241fe836b10ce02cc7ecc8ad02953f5e004800d0bd93f267e48fd59ebe2e6a7e9c3b317853f26101845b1f923f327e8ce7b11ce0a9a7e1c34908023f3c65f89fb13f223d464a89091f260ff46f183dd0d023f0c4538d5c9f9f0d242008881110e22b47e78de30d021a0c6ae8c5587fa0b3c62a88f09f9f0d244f689e711ea241c7e183dc9f9b2c041a48401172e0ecc7e589d713aa242463183db10821e1c14d87c90f322e4a7e5cfb9172d3f261a484010d7319e46f189e7120e318c1ee83db1082210c17c86b89f8f1e441534fc581b20dba35cc6bb0d7a1ae433c8de313da23d431b84010c3e2a2c5658be711520e647e1c3491f260dac068814a9f831efc5fe4f0987660d2420089d713aa325463b89091bc63d6c6e68f9306d615d410880d10bee357443f8861125a229c46f871102962ad615383e08407080c55a8b271e1235b458b4fbf96461f3c58f4fbd8c3e2c6a7ddc94317cd33ae384870710b92ad61018ceb17322ad46b68b6e9f531f645c94f6d87ee112c1a488f1120e318c1ee83db1082210c0d182f90b3238de43489830d852ad65808b9b1f522d241d583f708962e5c7dd8d5f1c6e27ec5008cd110e22ad271bcb9b16023ea45a4844b10821f241fb83ab172e324c5c78ab914620f44418883318220b943118b5d1eda249471b877310253eee5cb8c7d13c23ee67b388269f6f3b540d3838c9f532ae45188d369dfb2e543e68b9299d73bf46758fa89f5717942f3885c9f53187c5e04ceb9dfa080c6758f5e9f03111c5ab4ceb99d63ea45858f811d913ea667583b307563ea45a94ceb9f5633aa7dac09f014609d27d9cacd148a38b47d8cbad0f9e2eea7d7c2f305fa09ba7d6c2f918153eae30f8fa9948a2b3469b4fa387ea04ec1ee4ceb99d63e8a7d2ccd112153e8636f847c99d718dc35c8fa50d7a1aec2258fa110820d241fb8ceb0c3e3e9e1a48a8b15963e9c4788bf7120e0e3476a80b907b93e9e1a48f9306d603447d34d7793aa27845fb88711aed3e9e5458acb1daa3e9c47e4ed5871a39fc76a81009f4f24241ee8cbd07b53e9631b8fa11086112c7d14fa19f423e8e30f8b529f4327ec47a83fd1f260d246288a0110e227e4484844b07ee3e5423d83dd07b637341b5831903ea034430f814b151622ac456886111ca3e641534f9f8f9e2d3261fc14b187e0a9a7cecba10f9a2e7a7cdcb4f0f9a2d427ccc5e50e22252a675c0d71a2633ac1b54f9785661e627cac3f7039211f27c9c34907fe3e3e06c836a9f03285454e8d369dfb080c77e8f8117893e2e00d801700893e067c08b0d17820ecc7be89d517ee0d247c5883d1f1d3e461b5816b07b93e3e5868bc107660e2c1258bae9f1b01241394f8b961a2f041d98f331ef93e263168af09f0f15bc3c94f8197823e045864f8593ee1e627c1c7d9175d3e061d98f411ef93dfe6318a949efb209c3ad8bae9e57275c4f08c77121221c47954efd9dfa35b45be4efd9ada3bf45bc4f4d84361c0c3f28f4c9dd71f847754f7b83a61b8a77ecafd076629bc5578a2915623bf435e86bb1eae20c44eb89e1182231dc48488711e562d1421888329e570d2422583f71e553de63d18bba9927086c3b38c931b993dde47a8f7586d63dce065860a9ee32ef47b2c7cf175d3bee500887113f224244fd88f50692112c1fb8efa997b0be465e4f2b86d60f7423d8d1308fa02cc0b4831901ba22644454efd94522ac41a486371a6e2d1422583f707563bf44214f0b8b4e383a619cf6307b9080e1018c33162e3c2658d861f164930ce1018c3317322c045cb83b31e1231f44f08f689e132c041d98b9b06923c2c7958b7f0d821afc5b78b010766178c55b8a2f14ee0d240688f6d13f63d9c41389d712b23d945c98f090f9221045c8845d1edf1c343878be89ecb1b0435f8f2f1ec93d9e7b38b009edb2c047b5ccd11ed3209c7b3c75b17213d96389885d1ece2f9a785cb6f16fe2c047b28b8f17362a541d989fb19a2209c3a48f0a9ecf11743f088409ecb0ecc2f183490ece209c4eb89590e062e427b1c90f14013d865c887cf172930ce1018c3316fa3d7e30f8bc29e930c5c3ff4c33840628b47a48c330d6e3d7630f8b6c9eb70ecc1fec34907f930ce30f8c329eb30db42fcc81d0bf21c8a619ca2d0766)) (q (ReplayFast.packedGroup 6 0x1962003c715118a2c2c1cc80068d73226406e4007972e10041a4800708b62de435c8d34800f2e5c5858007202a2e22462c7151df629dc5178ab716020ecc7b58637118a2dbc7e58fcd08be117478448c58bde0ecc31b897908be231277dcec70e2a187c77d89fb11ea334461e8827041a1c7c3a48f0315fa3ad46358b029e071c5477d89f9192a378c30f8f0308b63fb46cd4f038e2a3bec4fc8c951bc619ac4fd8cd1000e403277dc7151df6296c5098a9b08b621044218cbf0d7a3c0c41386d91bc62c144f687371e093c0e7c8840113ae32546f1867d1f593bee38a861f1df6116c8028fed16d9325e64b8de29df71c5454a86b7000e116c8068a2b15663faa003c45b1f2217bc22d80068e2b1c544fd8cd11df62c045cb83b31ed13bee38a8efb1e062c2c1cc8f189e871cbc4fb879e9e331c544fd8efb1e062c2c6d2834908b64102781c9fb19a240e41d9861f1ead3bee1a48efb20861c544fd8cd11e861c544fd8efb0d6e23d41a48f191d8e3ecc57f4efb9df63c0a82ac8df054d4136336904ca0a72ed43828ba2a0a31e8c5da504f88963dde1fb8d129df71c544fd8cd11df63d0e7bb8b0c9df71c5477d862d0bde080c78c8aff209e2c143a98f42a09f280443889f9121227ec47a83491612212c57c8ec908960fdc6af83dd07b611ec1b582d10282051c176832701ba3df644e88ee9e331c544fd8cd1140221c447a82030766209c3ad876d1756116c4258f1916993c561fb8f149df71c544fd8cd11df62c345e08f7787663df277dc71504063bec781cb0b1e062eb277dc6910c6e17bc7bb8ec71e863bec57c8eb510963f845e34f7793f61a441a483b31b123dda38ac71516022e5c1d9845b1aee2e42826c1410c9115b6324856d0c9d1c5638a8a94a09706e43304f7b8b7a3dea824c1d3208f220445c4ccd8302031407947158e2a0d24666904396162f0422d9042a08b242449150438d6e2e241cc8fb311e22fdc820c38b04962eb2666c715199a2c341d98baf1f73116c6bbc75b0496209c5fc8ec4999b1adc1a48d7715fe3b1c7d988f118fa2c145fb89e108b62fb4666838a9aef1acc1d98fb9104e1d6c22d8b8306921a447d9865d11e204ec4838d769f730d244eb89d518ee2fdc7d98f0117053ece348860b019636241b54f6d86923eca6bbcd8907b91c5638a8b99172e2dbc1018d7716fe2c042f183b306923d9c41389d713aa25645fb845b10822e4439c838a997b0d241b583dd07b603440d18cbc9aef18dc5f68d771692212c7b04d7788b62c041d98ab714ee0d241fb8f6d1abe35dc7dc47158e2a2a5435b8b6d207f187c5c4503b8f9240d27d9c3ff11b53e9e2ba8c08945b2384153471584062a54516903b0e293cae15383e28e2b1aec35e83491f4e2dec5578a6f16f20ecc22d8bed1eae275c4ea8f2b18ee2fdc5a28ed5071a3b1473f884b0012002c05880bb04962f9c5bb836d12b21f3410d87149f4f1aec35e86370c3e2f0422d839917da3e9c1fb8fb316a540f6108836ca07718843168b789ac70d241ff8d62a073187c57e503793ba30743a2503585361e62819c403059e0f6a818c45f08ba2f9a77bc34f1ded40be2259022a05b18b456c42038406409e8138b28a0571dcc394502987b60f7c1ab814aa04f2c9457a8ec7069e116c58f8bfb8eb6092c5fd8826a04b15dc2ed502387f640460e8847c9f932a8400b801b0032269a101c2031f9240445878fd3161e3abc6f189ed19a2407c5e1502182220e3280fc827203b1d6c5d850178b5a1fca808cfc90406405c1cc90109b3719e46cd50119f92080c808901796022bfc80ac45b200940467e4820320223dae22d8b7f069210045cb90151ed6378c80d88f1120e405a80dc40106920dac0659000a033275c4ea8909202f318c1ee863b108540565cb8b6f0ce2378c7b5cf6b13d9404e3a48728a0233f24101845b200a28ac5598feb201f2e24806c82720171d6c5c1500989d61832803c18b0271401633586b71bc634444214d358cf2378c4f38c630c3e34d44214fe396e61f3c5bb4a4f8a8e25240328a4f001d3f267f18b0f1fa63f22801c19f0172052a800d0011bc53fee6498ba706923fea800c6650c153f267e48fe3161e2e6c1018ff117853ffe38187510e453ff60d08fda9fe32df41a4840119262e9c7f889ed11ea3fee1b58ff981963bb63148eed0c193fc62008c93174e2df46f186650c523f845b54fe39f9218dc1018fe31602116c1cc897992f22e5a62ac3490802378c2ba8c5512ea05bc0bc83dd06d62f5647a890a92f32dbc55b8a2f06921004462897913ce241c63183dd0346210a4bcc3490802378c332857518aa3ddc4ba890b02de0f724bac68510ce25da462cb6f069210046498b8f118a27b447a8cd106d6209c065876f17aa1832462cb6f0802324c5c78ab7145e0d246f186651eee242c462817906d631f44f088270ede3f845ae48c58aea0d24200868512ea25e44bb88a700ca0ff416787b311e231f41f089e10296209c004800b017e1d6c462892c9fc73f2431b820308b63f8c7fa8ff09fef00644c04ff59d8e2c2a7f8ca1315360d242008f911fe2210c4fd89f911ea32544848dcd06d6378c1ee83db059607d4059867d10fe39ec43388cb11ce22b4110814b0f5602041534ff19f22296c54d834908021af435d8ff113da279c47a890718c6) (q (ReplayFast.packedGroup 6 0x23d4668890910e2357c1b58bdb07b60f7423e81f5059605ac0cb811b0442075445d88cc942b17e45868203142a2a744f24d0f8f462c1a2fccd0f0bf23c841a48fca8bf3343c795820320de41d410190870bf24232771cb5f1807188c5b845f987661db452489dd194e41dc7da89d518c6275c77185f917da0ecc5248ee313aa318c841859918061b0431183b30eda29244ee8ca71f6a275c63b8f5b069231445b88a6f19262f9c1ff905c98073b8c311909516d917e61a48c7718a233945358b5f16b2086c3db836d0bf2300c4ac4ee387661a6c77150778d6641dc7b25097814a028c3ff509196c6188c5ba508388ba41fe3eb88409f6b3ed410d8abaa0db061c3804f9f8c462d7a7b2d09313c93d063178aea8f1f1e3c83b4f15806200d4514869b0c211e3e05480ad0f1e1c0269fc62316ed300e38387091805346634d860a9a1f080c6878f211a322ef45aa906d0896332483f4d199e4234647908d3f1776420c5a94d3f9e4234fc8418a4913aa318c7cf883e9a7f3c845a8844b1dce210c4fd8a0111ea3c52687cf2b04063d048378d0f148a2b3469f8bc09a1f0ecc52489d518c63d941d98a4913ae31dc7ad834918a227746538ce50eda143c1018d0f1f26424484b821b0f6e3ed41b68c0901ae17e443b8959004e1c1c3848271007a300a84bca35157a34fa84ac68b1061424610186b320ee4244849c033006a1cba848c9e5040541de05480ad0dfd343e1d990771a1e324a83bd09120ee2dc2848d07d156228a44f2506fa0de2ef2847c27504e20bbc194506f94822b244f24f41a0de3d04843c203210e42365228acd13c9422e34586c70df53f161a483ff1f89300e1a483fd1f260db46018d5ca10f0ecc52489d518c620fc3e78a3915822792771d0771dc6324a83bca35157a326a837cbbb0766116c42189fb19a241e44134f2b8692080c8378f2b1e423f2e83b908721162a2c5658b5308963f2a845ca4913aa2784631887108b641fc7cf8840a113188c5a250879e420d245dd8a87147e2b1c5a88b6508960fdc3b7882713ae275463b890918c60ff46af836b07ba0f6c65f88410422068c059816b05f2021c4408be710ba239c45682a71e5e052a83bcf2107a241dc8418b5314922754842cc6319f1420e225907f1e0e210a840c62f168541de5dd8b5116ca1dbc7734f2b869221345478acf17822ef48368b690766275c4ea8c7712122fdc63183fd1e8218bc22d838d1d8a2fb41218cbf034e0bf43e680871daa239c05c8f2a9e833d04836506f840641bc83b88531a323c861d983ab16a5346668c845b1e421f3c84089e110e241fc5a64f21908227ec5008cd110e22924790508194922eb27e5cf2107ee2494491892111ea242463183fd1b9a0f747e583daa0ff0fdc78f507d8d363f8283dc68b107134661a486d717762a1c5638b510766112c1fb8d1920f6209c4eb89d513c231dc4848c6310e20dac1ee83db197e210423e817103460be47fe4d1997760ecc5a883f719262e841a4907b104e275c63b836b1f5a032c68c8b76a0f72eec83cc75b17553c564388f14a0ef213483acbbd20da27546318f6588b63d9442050738ffe0fd418b84a6a0e31a1c7f0506f88b6210c4fd8a0111ea3344438906d109a3c841d9882707661db478a4f2196a60fdc7904f1597763c545a8506d97822ef41d98a48a0d73e7c5a850698dc211f2833c3b7205d38063eb831b1c0141963de90630f763572831c67f204f101441642038406409a830c2f305fa09ca82fc27304e20b441944e019c02210282ec7b71811416e1db905983a2120282bc24b1d89412e38782450e81411e3039043898e15e42785011999a183a7f8c44b2021080e0038b0f04063fc45e14dcf9b9e1b8a7f8cb9b0766187c7f8501f8d22181a7fdc1d101b9080e0038b9b1786080c35ac61f16f9080e0038b9b161e2f0c1d98bc504061ad4425901f13ae31dc5878bc307662d5c1fb8ffa8d6b1ad40038bc3161e0ecc5df876d104e27545fb83490716092c5d8503997be0db27fcc0cb0c1d3d2e3d18bb88d6b001c5e18b0f07662efc3b6882713ae31dc5cd83490d6a3fe25ebc0b102011ad60038bc30406215c5df8f4b03522c3c1d9876d104e27746538bc515a62a4c5cd83f5207233845c686b508ae222c43c862916d6009c5d8824b04e2083410d8bd7174d40e600390051785403610d8f7306d93d2e0038b0f07661db441389d718ee2e6c1a48f4b1ff3324c1b58ff9174d3dee17882729e97001c58783b30eda209c4eb8c771eb6277c4c5895708ea2f145698a9314962e6c1a483ff07a64014806862916d63d2c5d384eb20722e3432485eb0bd21834065836d0422115c22c8861116e3dea7a5cc7704360db406590411e962e32820c6910c1540e63488fe0a01b001c1fa866510722f12802c62d17353ff682381d49fcf08047f34fed91ea0daa78cce7b11ce10041a48f189fd715d44ba4fcd8f6a2e3a7e5ccbf108208440d182f9145b2f9c3e68a2c9f67325447e4be597ca378a7d6c3b11aa13e465f2836a9e3330f47fe8f189ab71f8c27f8d5b10d93dae3da8ae69ed300a4015836e9eaf1f5c15388e7157e39ea2dec0a50b793c661f08211054d3c263da8b5e9e0b1ed45ce4f03826a04dc0c381ec9dff0fdc77f4efb8896210a69ac59f0bbd25e64998502918b16942b04715a096) (ReplayFast.packedGroup 6 0x442e0088013002a189c4e450ff943a442c522910d143200c400a8013002200cc1bd8e1d078643fc514510d949a116c1a78a0b140a0094200913f221a0dac47888f518c62fdc48389ed10822a5465f838d1cfe0f748198de3034e221c2ba816f1ab94436200845b069e282c502910d1bc6351c4f689e71b4a318c483838d197e0f740588111033e3b52886c0150026004433285fd221942a6018802f215144fe018802f072a0e6c8548a10a21728c48858a44890b0dec242837ca27b12dc2a2513b8c3e28a289cc6271451442e00a80130022442a89bc867122a105289ac753147143ae01a803321d544ce4139131925a2752657c24b074e32bc524512f806200cc217837ca25b188c3148f159e2a28c2895c41907d544a61ca828ea24f1f2c3858c8ea24b0c1c1a14f9588923e52891c45f1cd944864268832a23f3a6c3ff5109a21211f288ec48102e611ea88dcd8908f944662318be6a22f08742038368a22b118473f8840a227282c00a8013004a00443e48841107e263c23090c50e9a33da888c2bb0f31443e00a80130022199433c910d9bba274a885c61f21f944260e180f9006200bc08981311421441e228838aa1d71d3487551058c2a1bfa87dc02f006643ea881c1bf03720fba880c1bb025d43fe3138990a1fb38744e950fb867e0a6287ccf45118e087a384c7070e12216a637c21b18dd43de04b850ca1eb1f04383870917f906be09c8135035e07b2879c7a3004534d62998d350a6d43c63da8022a1df13542688bfca1db1ed4875c72f146943a649689e6a1cf169c33050e5836607b2871c0ef06f1438621a843700ed30de4198831086a10dc61b4d17906620c439481911a2d3c462138f10a1bf240c41150dd87da0fcc1708442a1b70fb417083f2a1b30fec4f550d7835a1be286ac2f503f20a92869c3230eda1ffa868c81f06d1433e0d981e8a19b15ac26b50cb9572006400b89cc9e1b255c4ac86490c9a13043c486bf0ade3c32864c7090696252a863c70906962562862c03f181242f2861cbf7125a0e341c5870d01f603f45f550c1878631e285fc1b5021542f62ca90bb83522f9a85cc38d05f60e3a85bc0cd069a0daa655c60b0c1a06446554c2f9d7230ba85ac7772167014429950b197722ec4603c70b180d42be3928582a15b1d9c41350ab8032006c02150a983ce04e2853c6bf10d94296106902aa14718945b34c938766324a80dcc9518ee406a695c5d11a5542863ad8826a13f0f34254509d8c5e2d62637c36d18de3ffa84dc6bf107d42662eb8700a12b126c38050758c4e2b9a7edc33d09593f3e2f186489f87030c0794fb793ae209a662c84919893e963178b689eff0cf440b4cc39092330a7b4c8492129386e4248ce28403080c2fc82651612116c1004c559c020f6a100cb0b0402296c54d84010692386c7b489ed13ce23d4668890718c60f6c1ee9083197e068c5f388c918a93da652d8a13153610041a48de30f7a1a043418c091ed223d47638f7e9ed3242c4fd83dd210632fc0d18be69eaf308c1b54e1b8402284c54d84010692210c4fd89f911ea334464a89091bc61ef41ed86810d0639ec4668c559d8e3152100c201161538060fa82cb054d08065098a9b0dae08047d24c5597b60da40fa82cb04410806200834913f627e447a8c951212378c3de83db07ba1eec3da816f10ce39ec4ba889b119a18fc4a5820104420da41b783b520ed2ad63af8b0283ef07dc1104a2d921627ec70043fd8e1a252a18dc2e5068509962fc820306360e6422d8265156a2b2c5458a4308020d2462a86bf0d82386c4f689e711ea241c6318c3d07fa0f6c8418841042228b270dc6c10d7e10041a48de30f7a18ec33a867707ba30244878be71402420a62ac265156a2b2c5458a4308020d245c48c5513da279c47a8f5706d62de40658a1498ab099455a8acb1516290c20083490dae378c62a87bb0d063d5c4788f690346069c1ee8e1b12153da620083491f863f6c61990829eaf10041a4890718c60f748418cbf03463f3a78cc7a517692ad6200834907661db452489d713ba275464a8c77121237fc6318de30f7a3da41b490831eda1eec3d28211156a0f6c42087cf1ead2ad67b6834908023da441e90971aba3c6446f863b156938061ed8787108109965dd83b3158e28fc543840106921b5c22d826511e231f44838c6313e60f6c1ee88411bc60be40d1863b1f863152132cbbb08b60ecc2008c9317422b1c543834906d6032c7008b77076610041a4836904ca10041d9834906d603447d68841197e41d46f189ed1b4a3eda83ac3b3069210047bfc5fd06d538061d99074863717e4200834904061b5c7bf845b108627ec4fc88d911ea334464a89091bc61ef41ed83dd0f761e941cc816f069210047b48c3d06d629241068211159629a46048d5d10ce254446f889b0e520a9c3a48081010a0c6c70082f51fb601341398671009241da846c6750cee3ba2843c90f13e541de0a3814101b93dfe5dd90771efe23c283bc3b3187a116c54a826593f636946688ec504ca209a83ac60b0c1a19942758de316ca27b43b7906f99a2209a82ec1e70df535461d68d509f97148426284f0942b1a1c30548bb907e36343e78ba88bf3080c36b85f916162c2450a8af91d92112c45d8fa590821f3c5824f2b87b63e9441348bb87ee0d244fd89f91402))))) (q (q (q (ReplayFast.packedGroup 6 0x444e0c1815ea213004462089c9109a2734217808f012620e4884910f8daa44360088043008e186a6e4c18f1b921aa2885c2df057d4426348861f13a544160c384aca1ff062c0f550fd9096310285dc39d068e38d671a88268b17162c85d49e58022279287dc1f904a50866381821921da3ca45f3826f05aa3022876c2491f5e1d0210cc21904262ff26eec21506960db25f2cbe5187905f6203821d06e103560e580d502f9338e207867710592a263608842949b104c0698370948b21346714a298956129c406885094431f644204a19862e2052383c4cf0e0e1c8a2e2c58d0b8928463e48798941711546054a058b5e1e5a060c19b033a210a036cc95124500ce1a689588063077c37c402585f60092017c1fb03e60da2012c2ef08f500561a985e712b1004e0588bfc802300bc50c803100660df41fa801100260054060834f12e643b44e78a89004a20b44f68cd1142100960178a19006200cc1be83f5004a291201ac15b0cb900960088013002a00bc50c80c1069e25cc87689cf0cca377451486810d0600d45108a4d08a22a245058a05004a01b44ea89e118c621c44208cbf108611f423d82f3033a0b5460550ed806200cc854c42506f9030601a8a210182114452640c181822a260178a19072a2a22060c0c112062784508c06d1489030600a8013002242a44928cd1139201b60178a1900620054009801100660dec0368a11078a26040608826a1d719c441650a9871a00bc50c8035144200c4019837d07ea4422849c5bf0ffd3c4e2038f129be3101c1b482d185a211ea518c6791bc500be00a8013002243f40088013002a00bc518861f13911bd646582208bf3165439f402f949a00d451080110026005437a89cf081617e45088347072e282c5028031005e11446f8838d01f204c40e1847d124a248447a8c6306d6210465f896f01623b526f8c40b1416281401288fd1b4a325463b892513f6354c1b48eb108fa210c4208cbf05b215d40ba82f3033a302a37ac0351442293422885f91422004400a8013068e0e5c018802f1be221244e48023226a209c4ea89e117ee21c41c680f90262070c37a911a9be300d45108a4d08a217e45088011002a004c1a38397006200bc4e4898f21d6209c4ea89e117ee21c41c680f90262070c6f84fdf85761e827c7c31308e13c562058451068e0e5c4fd8a011e1b23d46d2887106d20e2c1308eb1881611ea70ec2171fbd35862048f8e9a4b0e5c2238d6094831f344204a35908632fc71b45f9802a004c00889c900db387489c4035948a17e40188033006a286420c837c806b29342fc8015002600440368981006a424c51a4a3987ea199441649178fbe221a060c75b147100d61e880150026004401a89cf083e086c3b3839d068e209c4eb8c7706da0da40bb8011002600544e784751416009416d8417122e39ec3db8d24806b086c3b3839d068e0f4423a8a0b004a209c4eb89dd13aa27846728c77194e318c5fb87c106da0da420987bf1812357443f88eb114e24c44b7803501ae03340a480c1103a1c8c3da84b909ae3ac474d832892df118c1c6806f834e210a01ac39d04360d1c3b3882713ae31dc1b4841306da0f44453806f006a0d9e0598148806b0e7441389d70f8200941a38c7706d2104c50587bf10fe22644ea8c6313ba30743da8a41002a004c00887ab1372444c1fa836d17ee00d401883671462187c4e980dd016e02c4786838d12de11143cb83ed0caa18221b3ca1103ce213c78a8a0b006a00c400a8013004a00444e980dd016e3c344b786870c1d01be1ce821b068e1d9c41389d718ee20ac1b4406d80da01bc1b3910f146103061a38a05004a2564863870710b603ec06680c086cf01bc00a801300220d9c4c886651bba44e2390c46301fa0e321b3c3c7215101be03685f907a229340178015002600440198367067e1c84518884f00de26c43bc829310320c4412e472186ce005400980110c5218b44d88a110ef243ea1b3c035002a004c008803321da008a037c36700de28d21b3c25f073a0d1c5058015002600940088765104e275c4ee89d519ca325463b893f183a318c5fb882d0f82104c3df87ab1aba21fc60488792226205c2d9898f0e0625641b3836d042a1c8487f851f0c5e012a87fca0b140a009427f84fd10b602ec1c690b922310d9e38188df17ee0d1c5028025016e0d9c39184cf10b6093c442838b05ee0aa2037c03500661dd4398406d8bf200540098011139e01b403789909a4b290450ec84b106501be0088013002a273c20f806f0c5a28c241ac6b710861924222813b07d901be0088013002a273c426806e8137105c433891480df20d434d913880db0e7400a801300220f1c037802300da44d4413406d878e00c4017806d026901be2fc841f005e004c019833f00de0a3c233825c80df212c692406d93aa2fdc1e390a9146217e420f839d068e01bc036802f0026004401980f9071a0e3c222824107da0fac14781b506020584160809b0da2156c32c8691227517e650e90ff0bf13c5601a8031005e005400980110c46441409845f99e2a28445268015002600444e489cf225e269c885861f1462079c4268031005e04e409883c70bf200d4017801500260044896910593621764882852ea1f70f1c87d510b8026004400a90fc9e2b005400980111392273c885862d1e29) (ReplayFast.packedGroup 6 0x8027a8c02b1ea13ca601e8f288a97152c8b550498142412279dca371e7546961e88cf89e270eac7894e8f8b5e3a3a6c0c70b1b01162e052858aa17b00fc85e50cd896e43327f3c2cf1fcd28262d28a08a217081c88550bf818e42fa8c6cba90f4a2eaa2cfc5330b3e14da7c5c7b517553de60338019002e006c4c74ed78f6a2c226f4c0670032005c00d89d09bcb3b5c5db4ced9ef22ed2566c0e301912ae60338cec80d700647c5406780d62ae456680671bd12af611b872e906f107c41b4aad869e0e3a47fc4451081019e47f8de5155a019c7f08abca30b116c7625171881637061cb8dc0a01b0fd485d4f4f90ae20c276dc34d01b93836066836c813b41fc04e4de59bca2b32704c01d01e537960358e0899731aec65c4dd7803e057a6eac0d707360daa6e2c6bb10d936160778d7f878a0dea623c23315ab0f041bb4ab188a244b2554c2d705a609ba033c06715a92a861038238953b032c0984a9990ea009c1394615988e14ba056c0ef06f902ae00e80f68153111c6bf40a7878a03bc47c408d88fa120c17883268117008427a4089868e0e3a033cacd00d62ae40338dc480d31f9442082fb1591019e03489d517ee275c63b808d011602240568fc9159a019c554806b1572187c47f8ab11baa0d1c05383c7201a2a72053c0ab0152029c09b813901f22a846eb838c80d32b340358ab90c5a2a64034861f104e37545584069815a2b340338aa90e2e01a43a48767153a0f1c30a8d84815b2b340338aa9015a2ac40358ab90152029c3168de49bef1efc6054cdf871e337c1384db1803e03ca6d0cdd31081366663b83709a5f0b5416d848295a3302443b80268c2b185411e4ac98e061d02562c3b921592b0622887030ea2092c8ba874092db215440b478f849638e2033c0671599185605580a70532081414b40678f1e1f241d1861513aa318c47f8ac10fb22b14044808b011a01ac55c8a751db61e5c3cc855d00ce19743598d0c80cf0224033896d003a0af40af496d811601a44b6815d057d29d635b8d0c94131324286478f959a0e8c68a89fb19a218566d88826815b2b340359184813b1f5c3ff406b8c2a02a405686f90c261e3c6cc8ac9013a2ac45048aad0c2a02b4046918d1fc22af46978ad1014e01ac53a85350abe20043d58da09b3302745588a09155a18547f08abd1a5e36626f0c17508f92a86065836b01de2a82528c11308f9282656a8acd14a2282430a80ad01520e8c37c86b3107e27ec66888270eb22b026dac40b1b3b0d1c1b54a51959a34bc3e48a0908ea1e3c30a80ad015602a437c86b307462b544299187234a209a504c78f0c2a027455880ad01522aa44278acd15921dac37c86b31baa209c4ea8c631bc121ee33b8675181121ce15f87f30f31185604e8ab10d0e21ea04ed1ab1bee2aa46978ad115aa367405680a901160224046878f109e2b3456488ff0c461be48c68aad0d663b6c70686710bc6027430a887312c10276528809d01160224504808d072a0f0c4138fc913ae27541a38c9512ae318c5fb896f105a1ef4323883f22e2104c7a74615815a02a40538139026e032c30a8db50c0546ae6978ad11bee2aa43dd8ac9109e1e3a8d4c40f234f1a0c4164df795aa02b405488ff0df21acc6868d2f15a2367456a8acd015202b447f86f90112022c046918d1db619c42f191a7074627ec4fc8cd1192a209c6a98ac10eb637da8d3c6b3015a02a40538139026e032c30a86231a1a2ab44fd852f12ca133430151a58e9220528d1c139026e030c07b51a187460e4261bc31d186d467e393872f050a1e02701ce030c8d46763eb919b88c221028ccc22d06f9465e3f28840a32b27ec41f4d9d9b3a2b328c9c20d04e137865608de115a9462e07a837ca313103423d4d2f815a02a48c5878f10922b346979188a323157432c518f889632ea8c4c84d15522b542289188a31b02b405486c70df1462e345887aa3132b544268aa91592210c4fd8cd107463834413518793aa318c68651858c3e2ae28c1c2d508f546060e2847ca2ff05741f8517d92a2170a8bdc3f506e145e6036847ca2ef057433051759b3e21028b9ce8d04ad40f61a5903ca2e311843eb8844a2df03bc305516d8e46207c1b6516b89c61e5c2d684caa2d310941f551679682333c59c5165831e34ec8b1c01f01e9458682283daa2bf0ddc8aec421084601da8adc3f10cae1e7a83fc2f120fd456641687bb080a35728abc3ed07e606441708076a2ab3f3c8a9c94d13fd454636981590cb93bbe2f48eeea29f05fc0af514d906238c48a5c42710653b2e3278647034205bc76551499b2e23d48688722a28f176437b51459096450e19f881aa283243c4d64fa19f421b644164fa193e621c47d0513f908232fc06082f317cd44ee2ec884f0e0144e603289b50f8544d638d90d0a1cf439c32e512f9532006400d8017132144b61a38397071530de1908c0a8023004461b4f1180223c42617c011185d438600890e0a15700448554c9b8022326a68bc0111a2d32ae0088caa9f1700447c54cfd802233f269ec0111a7902460088090811f004404740438022010a049c011012501160088044808f00440234e33802238ca718c0111c6138ae0088e2a9a9700446a54d37802234da63ac01118e938b60088e2c982300446084077802201da88dc191030a0fba88cc5790abd)) (q (ReplayFast.packedGroup 6 0xdfa770c1411dc13c7e1dc8f1ea5b72c043b68b94a5b32ce496bc7a516754b563dd8f3aa5a723bc04652d183a2102c3da808ca59f199430352cd8dce181a47dc8fb16e14b2e199828e9e7f2e0479f8b84a1e7263487989b8a593189c3118adea58f102c23e52c598ea20ea95fd2bf177d4b0e00b801b138d4b062d781bf0626006295fcbb9257b1e8c5d352bb862e205a95cc8cb10fd4ade3d28b06a56b1eac5ce52b38aba489a958c76d16094abe3da8baea55b01dc955c4ed0c0d38ae71580f500e208e2954cb5f16d24a9e3d58b62a54b1eac58652a385c60d0a950d22f0c154a7e116837aa53b08d4397529b8a12186a90ac6cb24294a663f683351029233e0f982f50596233a94bc3c703ce04ca677ccef0dc5245e3f08916a52b03ac1bc5293904e187c3118b8f16be4a4c1d38b02a5270e5494983a316954a4e0288d3103ce041c47c80eb25260ccc19c90ab00ee142436685cd0a5e160437c529380a234c408281e711f203ac94a80f9051e090494984a7083247a459a5295845e089403b898d0ba6141c26d852ea5270144698810715720c3c28485cd08e614d413c90c0a5230e74413528f8ce21932946c80d05d14a2e216842b00ed4a2632e865902aa155403b52878816009423d83691be20984467c253119e0882009c4510e721c340094fa7881624944f689fb1d6211f46a982d5227e05d47d35285884e0a2a941c3a907462b72867c701219e1bda940c83310621a8c870401388160e5c1a3884113f627e450088f51b4a3254438838b071a354c6f8836b005e05e42ba80129bb71f646ed8d7aa06b40d41ed508d844a0dda503ca070e06329243dc9d713aa3254631908310f642343ea909aa11b117c3de908d110e456243dc9d518c6420c4eb8c950f7a210c65f86c1110e2f9c43d9158a473111c91c527f8572006293ec839091220c293dc1c3014d44c63859130a4f31c2c9234f2b88963caa93bc6f910161bea93ac3f1036e0582939c41d083601da938c83924df10a4936c42700ed49ae29d8c0aa4d320cc2138e32a4cf0ddc6dd837ca30721248a64d4f908232fc6a742d785b6460a168c2d705a149961cf83510486441a931c90908d949860b08077036e109c15883eaa4bf0e541bd8ec6a4bb1fac3f68016a4b71e5c3cf830d0fd6244292cc0e30c153cde92c8f37160549663a687671609455e5d287671619019e0339156a2bf019c8af514d80ce4532008c06700213c460338f10a1c3019c8704c9b80ce326a7b2c0671ec9345e0338d169957019c6554cfd80ce33f269ec0671a7900660338018802f019c00b401b80ce006a719c0671c6538c60338e309a97019c6a54d3780ce34da4f2c06713c931d60338c749c5b019c7164c1180ce3042029c06700a50156033805480ef019c03b525785b644da92ac5e50bce2faa929c21d05b60da2928c6e70d4d493e03386930d1e01da926c37b044a010a925c18921c549261d78be0a48f0d241d79131a2622f82922c87f027a222a921c2e70479487e033921e9fdf019c00d8feea4832efc2288b50a47f30e45fb921b247b207c1c7523b84962e4291cc3a320aa209a8aec06722b930be03390e306f630bc91bc2e7032210fa91ac0eb24670f0c1bc5231912e22d27fbc44720a92446033801b1fed220e0338e4321c111de0df888285a70e6412587510e06086c3918993133630e45fb88dd18fa2b243a1838b071e43b4137836906da165c0d282d308ee05dc4438910a45f019c34c869d00ed48b6422922b9b3e2b22914c68f0cc1489e3cf8797061a0afa912c0670032005c00d8972a07f40fc5bf5223912e227a910c0670d2a487e8708832a43b019c7218d16a437092c3ae8742a4331694264855ea42f00842ac82c0a42b019c2aa80770d1a053c32e51c3836a470a909c20d05d148460c381e8a41f0ad43cc520d8e9a2c7a8edd1db1645482e3ec8b20a3571de48d552098be61c8a8edd1db1639481e2ec86f8919f233c46352058bc62562901c7a316394806125824f043d0c86206832108f547fe0f386fea3fb1e94590505593c221c44ea8bf713ae242464a83fb069e32a43de8ec507ba0f6c2ba816f0f4a357401281f920a90d9e326864703460d9a8fdc7a3164147e61208ac8a3ef0cf425851f580ce3dfc71851f380ce204c408833d0bae38c463a883aa3e306ec06451ef85920c9a8f6c811204b167481251eb93f22fb28f4c45b069e0e4a8f3c103011d453e0da80c7229d47960ef86faa37f1fb48df51e38dda205a8f0c0bd0291477e4ac91dd93f2211a8edc7b5164d47662d58ab883ff07fc15351d79a223bea8eac7d91581474e6318929108620fc32382ff0b26353a8e8c7ab1641473e1a78b109aeb0e5c6ba51cd96a2472e3da8b4aa3932cd410d8af6a38f01c435851c596761ed459a51c3818e057a811c3a1088e408a8e0c74f0e962d928dfc7b5164542ae03380172155366e6cd8b6f0ce22dfa8dec10501ee04e28ddd1b90cc619640c2857f0d6146e62ce85770bbd46de21e86630cb206142c086b0a36b0c2c3cc51b380ce006400d8017139d46c629985350afa13d28d7c79714d946b60288298a357014414b516b862201ae033806aa24f37945d247f18eae449a132c25f04c9001e1ac80068fdf019c0c080768d571fbc04c87f08d4f1a9c03986aa995f1d6c657420186b2) (q (ReplayFast.packedGroup 6 0x20c49bb88570d9243ca9f2c43d27ba20c49bf9377109611c29f1c23b05d14f8600b8022a7bf43c44e753dd9a064dfc21e9377088a4f7c3a493dd0d661b4400d80171fde13cc9ea8779074e24429efc6590da243ce00d801721e54f7621e86589d773aec4e753db8496301a9bfd381087a0c4c23383050cc219641f2883926fd4f665e4839716a54dfe9e1937f26214f5699f884313f63344413934ea7034e049ea53d796722cd43d18b3aa7ab10f49bb93d51cb629529eac43d0cc14f4e75d91b294ab006c00b8a5509e94f46368801aa7034e042358d37091220e29e7d11310714f360c191c2a70310f4330865927024c429e2c0c526d931ce639890f10454efe78c8bc0a70302549e2830506264f0c40b8779269e4e049c48489277e4dc699f820326e22c429e5c0c7217e4db409c53c996f64f1e30f8b98a78b13cc27b801f14a94f0e294857d09ed4f069c38b70a77f4cc422284cd0e921dfc294932b06ee08349d09385273d4ef62be8816a7774a4c5b8537380e601d421f4de58a4213142794d039a064ed400c9373269646d46f2534b8e4a4eaa960cb4b08162c72909c22905d137969b992c125e20f9441c8d031c1e19643598155276a0064233830506160c4c01084450e924d3c9dd916f242637943bd84e700ee088c1745213a77a1d2426684e70ef201dc909934aa77b13c42be937ea7774cfc9dcccbb27514dce68193b526e600629dbd397108631949cc53b5837e06dc32e5373a36a4dca9d9c32316954dce960809526e54ec63bc9310a75f18b45795373803a4dca9d6cf0720cd4dd68718a80a69b4d345da5373a6e64bc2960cd0300424dd49608725275600640ad81bf0cb6383c2aa82bd09de1e643b987f2a7570c3c9d2c2b704154b069ba8d030042133427a843d09e601d42be852b258219626f2d33f273e29b46f252c1837e00641828467056e2ae49608389041608fc3bc93a4a7534a0c41353a7a662275c4ea8ce518c61c8c9a28844a74b1b1c330885707ca20ea960cdb326621acc2228749269e4b043bc931f257e210c4fd8cd1104e187c1ca828f0d8e08349c28b8ea5834b049c053a3977641445d153a1974e2ee45e1870527094e7e5818b9d173e4e765108d9f199d4e3e99a8baaa6f32c3c5628b56a6eb340c9bc8521271e1c949ba8e0f236a00640df91b500324e6e0dd861aa733080c7918b3ca7272fec56b5391967a2cbc3138adaa36b0c4c8da5375a6ea4e4c0df9390a72f2c3c5e18b2907662c3c5d88bfb17854e564848c72a727196c0a7939180322ae4185820aa71f008427a843d00e64dd29c6cbc527172e9c3da8bbea713213c40b53878c3e2e3a9c2c6b30e46264c631884325f74bec5be538398c6210c99f53818efa4dfe40b937d8d8e21529bdc9931332318c4ee8843104e2f0a9bcc02109de01cc2bc9375a6ea4dde0df81b70cb54dd600e815f0cc14dce9b6860aa6e3001c59f936f966a1eac59c536d8302057a9b5c203167d4da61a48c72a6cf04d409b818701ed4d963858740a6c72dd43858b72a6c32f045de8bb7161a2ebc9afc7cb26bb1c2c657535ba4762c02681cd0326b3025c9abc09908e54d5663a8838a64b3e245cc5305a64a2dc2681c099260a439c1f48d030e4a1dd49935353a6624d4639187ab1642086c5834d038da2340a995c48f0916205a871c3c321c5340e982932b21ce0f941f480210e9219642a685a50ab613c43bc8d02a6974cfc9a78ec926624d2a681c839099a340a9a7cbb517464d363d58bc09a074cc404c8097003a111430d860b0216096c077820b267e08349a68bb517462eb43918d0314414d369988ec72697209c4eb89d519ca318c391934510813cf679e8bb4a68b2e7c3ec8b9ca6571b449959344a6932f0c9a3d2fd16f94d1621e8e5aa6872ed49a0cddb17594cfe6b88bc492db0d044b6533d8c3e2dca99dc24b1bb54ce65d28a8f159e2ebc5868b2705a70d1c1695337977e2eac6ed8bb2a66b1e8c5d453319c2e2e7c3858b9ca64f096c1055305812e4c9c392933121ce13ac27683e907ca05541058077260a0ba4999c3390f014cc636893309e333c645dd5331a6564c9a997cdb30d5616c2995c7250132008432c865d0a9a0fa4277820b0eee096a993d0e707ca4cac2ad9326a65b0ce4174532ba1ce0f9441c9312a65320e4418841f10ad4c9e41c9310a64b19e45c7532386ee0df41e280f4a64330145c7531f96e22dd43d18b76a63b197c1f28838a6372c9c8fed1fd16454c661d79317868e2fea98acb450c4e2b72989cdb3262329b489352039646480c59050c397462eec3da8bc09edf430c49684611edd4c3e038818b031e006c00b8041215604c489786270c5a274c91789cca61b055432e86c70da6005c8658fef002e187c4e9860b01da18b489750f1a1e22632985c077261315543cb5307837606d41f95305861e11c2981cbaf0ce22e0a980c07300ea11028ffc84f23fd4bfe3a68ac918be209a97ec61f17354bee30f86c717354be622b845917cd4bde11983c106fd1f7612487dd0e814bd636786cd258700649615099909e4262979c57d0b021c02978d0e71c1e1982977c7eb0fda42aa976c81710220c0416e877506814bae26d853125d315dc26552e780ee4a2c94a52e585661e7a971c57b1b654b862c0928aa5bf2f44077860b0b0238cc87092dd845e) (ReplayFast.packedGroup 6 0x511c244539b8ca21e5c2d787f2891311bc24491b51a064e6c275935908e606eca34c50d0c354e6e69d8521273611caa33cb3d1bc62c92a31c3a717f54dde00f855d26ed3eb65878b291f5a2bca9abc6c90dce1b9470c801a88df12249ab81bf1a061c942c0946308dd51865bc945796ce509630e8b9688df4d5c363848908de137c359844528c2515c3ba9424a8c3340c244846f09ca16049ab86c70d621c94a2854278d1a01da237cd0328c21a1c348924f0c0a12242759357037e1acc39285810cca11143a486d1270211bc3c0846b08e6514c19c830b277e509c174943107ea210c4fc8c95105a51965b484858c522e62237c1bf088a1dd4237848528ad51869ab81bf1a06122439285811a761ddc3b9946128c7304423584731a6e31d4249830b05d1518635984450e925174a139428a8bf1b4400c545d8d8e514435853579a064d5c00f84c726ed51665ba945916f9516e9058beca8b328845b95451831e06441be53578912340c9ab9450a5af2ce496b8b3ea6af1a4c27593590a1a4d5aa2bc20316722cdc59e8af716822c4459687d907662104a2acc651e4d514e94592f6a8a3340c69d852128a21a5c9ab448d891a123c37f5451a8a21a349ab54518b021ac40c2861b0376198c23980991c1d51161058090a87f2cbc5be8201162d4e9e2d7801aa38b471459f49978566265c00c537180324dc29d0c40107f62c4a9b8d1b3002e43c2538cec914e22d4a6bbcb3f175e2f046bb8b0ca1e72cd46548b4aa0af36946688827167a2c2c82b8bac8913122468190f3037e194492c8472a1e7122468185811f96186c0dd94488913340c879869126224e840df86d11a0643cc34393810d221acc3028581088a1d2423793d5072a12243bc937126f74a2c1bc44898e9213342228d0321e61a449d086b30d0e16040df86d127aa0e549a79331270211bc927860509e21dfc00d831306163dfc2448495251a0834117828702724dea237c46f10aa38661898e189f9b3f345cc53a19a0616047e590f30d264d5e9c2861b1c1e06ec9ab53858c36470c3315127812e06dc7078662a1e7340c2c084cd087a4f0c69c801f21e6449c33181bf27a230443a48313060a4e143be86b326620c14185844508d631d4174820d045e4e849d3884313f6365c3918ba3276b4a4458e53859bda11aa893cd030b0213dc29584cd276a098e35984450e9250fc5d28bb7178a2f0489387050ef22ebc5868ddb27aa098c9c2543f8d6611143a486c70d62063c0c5934f27aa29b41ca877902723ada9dacd031a7210f400f9377a1e6198a8adc7ab160d43ce0c281b702bd340e68190f3288a4ddc39291b522b613949da84eb28a24a1ca1f5451a36a3064944865d01260ad41f2879905d220143f9544d8af21e7a8add0f326ee46d4a228d03289a06fca2884e909be456aa28d44d037e511487991b5250e340ca0f87970b5e006ca27d43d136151068ae837ca6ef4ddc9da9445289a51048798d03289e139c26e915ba50e024c238930d00ee0ad420d915aa89f410c33083e90f3d5136a2290f31a06512e8c88c1922194ddea2290f31a0610f49bb91770cb2512c3cb85af0036274c0498fef0d8e187c865544b86262f8c0485449a36a11caa1ec0172879511e0df84729cdf39bc00b53b7a83e4edc2775445a8824ed42395443a6fe1972a20d1b521e550de59e8bc316a62c9477d83491fda27eaa05cb4117622efc5948be106923d5a9bdd40b13f6210c9bd540b9b2e3344391882707522b9a9bdcba727e64dec3914a55887a295433053b780ea489a92cc3130f2d43ce68190f30e4a49649db940b286e139427592f128220574a1fc9b1287b024c4e486290d8e432aa1dd3db2873367c51054379a0643cc3929259276e502ca0886c70da2006c00b9435939250ce4e9861f1399504660c93f90cb14ede04c830b060a383c8bb866101220f940aa84e328214a1e00b85a722ed49f60179286a4b311ac93e93b6950b4964542543197864fcc4134dbda51636f2a17ca21166e0d242008a2ca85b2edc5d78ccf161950ae41686791c8d4edea0584730132383c23590f30e4a111432c86610d664f1424293b6a8533c8ca0d542793aa318c4219422a76f4edca12c7492636508c42189fb19a24a449df5423a8062f129dbc6b30e921dd436393b704060d1c5885167966e459c57b54218bc216c2a0fc579098e13baa0ecb370f9e2ceaa0dcb3d178608045925419972a2e445c993db1601505e945837ca82b3b244135413967a2c941a483dca8230ba403b540f967e2f141008b26a81b1e945a8540b812e383c9bb540986920fdc1ee5407a3fa080496c540584062d02a01cbb928031e945df4c5398a6286a9fecb4f14422d329f8cb7d15e6189c5e150f39a064ed49f892f102ba0f9441c93f90cb243cc23393d38da24f4a879d0f327e2340c978815d27f219641f28839276a11c47c78099060a024426e93fca7ff1f6442353fd8d8e4e049fdc855102e1dea9e9c01b27a54fe670784c701254fde9e29040a08b0f748228ff0a7eb04ac30551c9a3922c42905d20b163d4fce1ce8b28a7e343cc9da93ef8c164fb69e292f0a7d72d7c9f4c629171d4eb69d68efaa7cf4ad45d453e59f062eda9eec3c506f14e06294857d0bb54dfe9e2860aa1e74e0421e93dd26fe340c9f290f3263b107c41c50f3a63a)))) (q (q (ReplayFast.packedGroup 6 0x2f0aa51d2f120824e660dc93c4a6af2a14a459499208613c4279866100e638840629040950b4d5c3638a84a453079c89d4f83a7aa209ca47949713aa318c3d58f83107d30be19b9388950b4d5c3598749150a14ac3bc94b12452139c99f934f29464e64413916f01de0e5461752298d6652c469c84f5087a4cfc0398661269e528c71091c3104e03141ca8134950b410c27884f300e616049148e21150a4d3aa58d33f269e528ca57ceb7104d52b65cb8aef295718845bc54a393aa318ca4f94a3108552a659686291665529e9ea94a3294b116c59f54a388b64dba9abd357292a1de4a51884f274e5282a51d495236e4ccc9a78749267e181427385210c3603e4a5183951d6e30bc76354a3904e27744ea8c1d17ee3bdc8b354a18a521bdaa4fcb3f175e2edca4ec7d917d9526e1a7845b08da2fb477b896f206632fc2028e7f0076302a9abd357274e526632c93330879525e59a844b16954d5e8db94950ef235dc99884cd0e924ccc33286051a0627b44f38d9718863344631933f22ce4d5c9a28beca92b410c27885810cb1524e59f844b16a952463ec8df4a91f2ce42258b4ea91b086c593548b8d2234e2a44c337102d521e00b815ea90b38f425653a78d0e34e26bbcb3f17822c345aa83a7088e35da9abc7ab0e462ed4583820d24be42b2999c6592886025c707514b901a0c52893cbb521ef2dd4879c61f1725340e879882d0f5638a2244c4890f9e1f345d4448997561f645d9446f8d9216c2131c46f1a06122426393a7224e098c392914b18221a2c21388332906006c87b885709260ba41f486d10cc543de244846f274e449c13187251a06452c60884272906006c26284c70da243da8a5c48904c6139426f872508de4e9c89384c71a0616043a4914b26ae1a349998076a9070c2c18282e8a6671b1c33183e907ca0ba4182933308e14f4e5ba862715d54d5e22286b102aa063c33194410d66508c98d9461108627ec6689290a297098c392846f09124e9c89384c5098e340c2c0914b0d1a01dc9ab90f78cc60fa41f282e9101e43da8a5c2631a0616042378489098e4e9c89384e50d620554331914b08ce4f42131c46f09124e9c681826327a61a4498853a7898e1e7c8da8be307d2198c0df93a6a7a7340c9e1826309121314263846f224e4f4c355948308ce006c36885b0a907304421394718d1651ae42b8832a7a74c44131c489098e11bc6818263249e456c244826309ba340c9278605098a131c010801f08de16042668749224e1dfc19d946b249e106c23384450d221a1c9a7933128e24f4c33183e905d2083478e948113f621049a2920b0e4626644ee9290a903365c6688723276951fe1ce8b1ca8fb18a45cd546b9a06098c3438691224e452e42a946b08e1098e24484c708de340c1318c112296456e15a879ea297098c2378d0318221a2c2c084f70ef2122426284cd1c5a109c3a4914b088a0c2c18282e9041a456ca39cba317862ed45858bad269747545a9515ba6624d1c9cf87231326266463189dd28b24ff456289978c3e2c02131cd030b0213dc2378489098e13149e18779099a1d2413191b70cc61a341f4807717fe265a87bd28d05d238644028acd8b62006a4cbc3e507d2265c8ff946e932f4d3c99f9331088a452c9cf830505d2083439189931332318c61c89dd27fa50b4562915a84c71224681858109ee14ac26681bf04c646d45f187eb003512262378d030b02122434386050d22493c4cb939d10a251cc39284eb27264d2c87b846908360ce417483e90562097456683c715012b36258828f21fe049c5668040a69711bc681858101324d2c048815d0192185c6c354739a0612242c08997273a11bc348924f27264c429cec7750ef213c24cbc99709124e742758780a24f06fc893539d8efa265e68184890d221a1c92782c70c0a11bc2c08665088a1d244cb8725288251cc20d833d05d20ad49cb947b176a2c2c9ce8baca8f73b1c79189d713ba275464a8c1d18c650b44208843197e20b4905841328f22884a3b86bd172151e65d49317160d51de51087b10fc23cea9cbcb29068e4e5aa3aca090c26198aa39cd0309121a444cb84eb0d0e2154a3590f7a29643dc238546b81324e0470c49979a061224348924f0c0a11bc2c08445099a1d247e5946b08ce11a420d833d28e20f4499c9473056a265c9f15473a69e4cfc791939f26a7275c6729352a8e3493c20d944121c60b7c1f8865328df42fc30d546b9a06160427885291f961224348868710aa38648a554478f3e1e642ad87c910824b0a8a5c471037606fc30d44899a0611bc2c084cd0e9234e469d87250a56148429487770ee6452c346807709124e4e8da82b50f321e7c8d1c55b0fe51226345868d0cca1114244943b26c23b1c791944713ae27544b18c9518c647f441694592806210c359848d2726079c8d15393a8d6180c3138821272551ae1ae80d727274e4c57444898d1645748af945d06fa12344298489079d452e8a5946b236a4e6ca37855b0f3e0fa4331546fa36a186ca36c1bb215551ae222946b28772f0c5da8b0b175a50ec5dd546b9e4627744ea8c1d18c6506430f9458a88f3c6479189d713aa325463191fd1aa64ff4a01514b8b0251448af86b10022123c42b4e8fa2963042244c12d0dfd11be681846f236a12249bb8e8f037e006a244c46f236a) (ReplayFast.packedGroup 6 0x1acc21d82bf0c2e005ca82865701920634070843f20aa0b8450849eb967a2c2c5d689eb177541569d48eb720aa36e497e53cd8cba4f3430d5527812e53c4a92c6d30cb9528636394a0aa4713ac3bb84e9251650fc101941b2a43187c599551faa3a1b2ca78865caa3b156c3648658857f511493f82e1057d51163cc916b288a1fcaa8dc3db2a3306840a5551780aa0f2c14749eb93d62d4a16ac2d50ffd54561f083dd05ee0a9aa89c40b1655541e7f78019244a46cc6f48023123e25a491c4fd98f7a20b41f083db0aea11644338fd8a9ff314450b5499879204ba82acaaf144e2cbc5bb8b452a0e4152882c18d2209522e0729416a88701c40a982bf81220afa86ccb3d16162eb45dd90d916a550de25484ad078e38f29d9c74907ea4dcc277877726c250aca0c50d7a572087a439d3b31605040e439948b020650dc04b87151c1e1554821883918ea14a441888570d96435c32e4f579eae209aa1bc8732916040c3a4949929fe544c41c944313ca0fd435986c9142a032ca5d818d0aaa410c03b90e10a560b9417382e10efa1e643e4916b051e0e54a1b8db92815544ea7f88732916544621e950f8d8e1962a7fd49910e6522c081877b29fe139ca86c83126aa215aa85c0c3008553fea45843d29fe1962a83c44716895266439948b29321b1ca835509879e2832a83c8732916526408182630e92528c27a843d00e601d4330815f003a0b0c355813b26621acc3689487106220e442b83f5093a0c5495f8241091220fc4fd89f9188624243a0846d166d539e72e8b708cbf057c93f85af0cbd21ce43993a729ce1b2ca4a865d0a52435aa73c8730d8e539aa5fd5050aaa4c9c3cc82af297d54163cb830d0f3d53a6a5f860aa9cf21cc9d38659288610f2a5acbed166921cea5a86d30206539ca74877b296a430c4288872aa0754043e78a951675540654a8b36a9c72f2441348738da24dc4a7f84e704c61d24439860b249e1944157879e90e71b449b8887300e21acc15787990f920c44a7c809101c6538c6dc938ca37f0abca7e809090e701dc07680f1031a039c0c380cb10e6473c8df4873803221ca8dfc091264e0c1c75484ad041a4a0c9d489d718ee0db459391bf163953fe69c84f5087a01cc03a86611c42007491354fd84aa082aa7dd4ed163953de59194ed873a0daaa5ac10329ce53a486188510ef646dc273852104c61d24a5b86650d26181492793850c36156ca7b94b521560abc3cc831129f2024408294ed264953e6111820aa9db53b453254b5812a04243f994b4a9db42ac0f5832d29da275c41393a9072a12baa7bc22f06fa0deca0b83f505c20f149d4879913ae27543e48c9518c620b4a7acb3f17da2f12a79c131026a0f1c0f654f1812a1fcca6854b78cb2156c3059443296e53be04a87f2a9db32543da94eb9676378c59154e982061df2a73c1032621539611783769f073e0c9a754e3872a3aac9418333095d4cce99992f12732182a542c5a91c1d040e081948b150a4e743bc857909e652ec8204a85950a1dfc081948b106238b441c88012992139c82090e1031a10e4a70c2e10f31535e2288b2aa1ff2fb422d8a55a0ae27ea081ca8504c613343a4810314aa160469c8605249e4e9c7e5939d067a530494590ff29ae20042568d330366186aa6bd4d11f2e533e0478109019143fe2c0928b1a72493c19e93a7150a098ca678801095a12a41e190fea99f160469c924f0c0a1e6416f941694ab040c54284cd0e92295438a8555087a410c9ce94cf100a1e54a6f94c129ae182aa6fc1df2275535e07880e9251601dc909808ea99f2a1452a87150aaa4e7421e84cd0e92534432e860b0d96530407880e9299d53061018b3d166a2bdc8e48b11166e0ecca604a55a9ae2952a6ecf6307b553665a08bc5165252f620083e094ab2a143a494bd0f921fb492e87eb00324b0c4c089c914aa510c35994c3874e36e2a5eca850efe14a408194c909ce3ee63cc860b2976156c99394bf055e0b7400b92c31ef248949c489811392080c8b78eb71f7152e622d8bfaa64f49fc3cc4103950a13343a494b90b0234e4302924f274e13c49ce8529297a0254a6c94dd0caa1e54a619327011e03245068103079d4c9e1149326a9bb4b9404781590cc6536e0de80c8a9b32154a6c54bd90aa53643f6925d0fd600644e389cf13a226044b989c9139a52f41fd83b908963e82a6cca59102d52e6a5c94d7a73a1de42bc84f329ab52ec30554d38e2a155404a94d10cba06f436580c9296a25b2a68c14f02b2533ea5a8076a9731dfc29094b90e2a10f430586d30cba0604a66d1c30c3552e654294b90f921fb492e87eb003224447bc8fef1bd226341dc94cb84964bfaa5cca850efe1d24a6484e70c16510ca5d86b30ab652e2a64c43d0f2d531e1018b3d168253167648db8a987080c59e8b3515ee472459b8ec92983209c612cc251ffd52f63f6925d258624449128fef1dce37a2a5cc799297a49fca5f82af297246caa5fc077057e039c04854bd81e203a403b8f97138e27444c089731dce2722a5dc65927321982a5cc017122248947f78fc9131a4e8464954b78cba510c3f780c5296b3e5c0475357a78a0df28e7c347239d452e1e18136950b2a14a45949926ae528c27a8075087a19840398e21003a0b0c3bc826304b206e43689487106220048a554b3a5f6)) (q (ReplayFast.packedGroup 6 0x148427587770252372ca2e928b25e2186c0c780c306ee049407a4dcba81e372c35986c70406501457b8b3716762c443e793ed876636e26e5c61b01f2473c7638f2313ae275464a8c6317ee53ac9d08af71b962cda9d0cde316523d4c58f52f18b02505a094c5290a421604332874910a64bc4a2e81290c36063c06186b101ea048437f52f19d92209c4eb8c95281e3ee641693a11622354c59541298a5214842c0945d0c3651441bd86b1079e04a437f4e2584963892752d3a12a262c4232dc82d1c521e9459d8ca916a106ce32d8103036620c441c8fb907ea3a9459e8bb5175a2f0c3ec93ed172e4fdc27692f121c231d409d8b2516a60d24a5053f796ce18745bc53edaa1e383ca0f809727d93a9632d8103036620c441c874927ee3a9427690e118ea215c3ba94c6a943112c6198df49d4b3ee43a4941f09de01cca5087751d4a4d1aa50c8570932127c33094bb238604cc54053f78cb6040c0d9883110723ee4a5092f129461964707809727ed5286a0f950e8cbf3b24a99882713c221c4a50865f15ed52861008b1315ea112c78f504193aa2784631887117da2bdc59d865f9656114478f465b820606cc41888391f7241043ba865f09da396c63a850d0cb54c6e77d906b107d410641888391f721c943c0880113ea1e64a0f82e119fa06348204fb98a4213a43b98c750cb754a442b41b382061d240d98fb90cb61dcc3ba94a127da548c98d954ea93f50b46cf949ea6374fb498d94c78406531c79154a18206196c3ba877303661d24a5095492a9f2cf45da8b0b175a1f64aa6cccf2a97367c5f65549a942507ca878ea594aa1acc32c4a559d4a2cdc582950108b60e9c52a4ea594ba376c9ad861f1d49297659c8a5d160d52865e192fb294152465c88b3329222d22aa3c7d91b0235ec41f803f2a8b0bec2ca9543835238daaa0c175090554fe87b87d92a7b2dcca9ac61f17214fbe421948f0fb2515232dcfb90366040c9f7865aa5b312244ea8c63293e210422d92d8aa473c745e153eda7da285298dd16f150128468738bc28cb728443928749283e13bc32d87812a1e508c9df84892a464c6c32c86b3073a36e2a91c3c129420ddc35983f50dda27e464a93c9212250ac3d28b94a943507c32c465ba83e1c943a49373284612249df865b1792209c4ea8c6326af2fb4a6b88408cb70ddc1ca882713aa318c67c86b326ae196aa14d28b15a9501e1ca837e8ddb2a543768b38a1cf2b4c5258b41177e439c5e253cda80e503a508c7250e921ddca9d8489287628449d9952329424f34a148203298d52863598db9072a0ddc76353b38a52148436386f90c3607948e1865c94231d243bb953b28764d8442994a1276650a46328a10a767214ca50877709d654ec3928749279a1acca9a8cf9072a27ec4fc8377188632549d953cd8a421c9432e93cd26ad50ee59e845b2875452e0f3914aaa772efc5e18bb917624d7c5875211a4221beaa9cc4891b7154d63599423091236e49df55339676080459140c7818e010aa93c203166553a618482e8a98f317c8b34f819f022d02a2acb3708962d327dcc1b31f714edea81883e9f73025c70787148ddb363459d41b382061c9413181b30eea4edc2768e5b29d25154a928799264e531c32e86ed2702396ca928fb88ddb213c37655258fda497400c8f79244a4b0c4888a5d13915156a748103276e06cc3ba87730e4a5152a74c103276e13b40d987750e4a53a4a689524a9d3025412d87150f2a54940ac820b011d52fe30b80c88ddb53a47bf82e1067a1bb425654559cb651543cc9327298e197430594bf2a0f005ca2754c7a88633f41579486a8ab1f243f6925d1bd2006491292c312223fbc4d88df507725152a45c6cb0cba53440d6880110061bf29dbc10303661dcca0f93b70f2e1e7c3f5871524fd415610194a894233b241018aa316662c445a08b2b20aa102c15fc4511f4106ce15f81030e4a098c3a481b30f02197c2768e5b1422549ca45885129724dfc32e860b030e01dc7558339078e12a2a5cca29051212b2a45d52726fe3282508d5271422005c305950501ce52fc03b8795060e0ba2508d535142106ce72d826302061c9415f8777298e54cc42884e90366541c30b94b9002e541432b80c92a6e01dca4580df030e0f345145537855e53c619782e8a97354d44c789c712e627244c08a5d869e0e9ca5c41b3812e0254a7887f314ba12b40d9865caa671b1ca8e9507aa6e040aa63d4c71cb7156c72d54c7820613a43a487772a66549c15f87252a6e1acca83940504065074a63550786ee0df41e780eb01c201dca8382af288954de27495270a421c9432e861b018e010ca9ad27f288954ce42994a0aa6349fc1054a058ab62812a96cb29075e2d5aa6cc8530d8e1bdaa5bc2032952506a4f5c2e508810afe081872513d6197c276952d296e2a0430595270da2038c15f4fd9a39e2d045df8bc5165253647ec80b31ead54be7b18beca937526c599552daa3a1434a94552b873a3d5a32fd41f09de4edc3cb879f2a0a01cc00e865f012e1fca4f5c9eb02061484a9195298d8e4f3282accf914962d048738bbe986301dc07892a093d74dcc081872513d613bc21d93732a4e30c482a50e7a4722d5a82ad11321ce0afa508c0912a0d27ae9b9885307ea040c39287490a4213ac3bb8d772942549c9e689eb0da2) (q (ReplayFast.packedGroup 6 0x98c3a4877f0a5614a411f83eb1d1a27dcab2423fa67e1acc266823f0933554c9a8934c847f3c2c33083e707ea4cfc0aa87150d66007420d823f00ee139c07b820b048212649a0955eaabb32ec0818e9700d60f4413e8263099a1d24a4a90b10ef20ac41f583f5084e106caa8933ea6a350544eb8ce52662554c9a8948d0e4555469cf93390f56557a65dc10304c601ac74b8cbb26224d0e3639328a4bf122441f4cbbaaba42c2035c10304fa1d243928e97003a01ac3ba877300ae497c71691831072109c2148cfd21624394a0f80f70cc20f9c10582410d660f2409c93f126863c8c4ee8cbb183a55546bd93d2a4bf1c9474b806b0eea1dcc081827d04c61d24ab38f0b0cc21c5492f82b107d6106ca8786d127022154aa8525f82aa3c2c67e80770afa1acc368918b04823a3492f8bb526822f0a92fce1302aa015c22184998d66497ca8786170da2554424f8499026e55aca9fd53f1b7155ae5be95698c4e2bcaab3c6592162383caad809904b550469c0955080d7040c74b827d04c601ac9948839084e1b1c858406b8e4a504445d90b11e161c5403595658da2462a035c2550da201aa858c6590cba15e40aa807691771d24158955b07d6090420d93bf17925004413933713ba275460e8c63117642c2a00cbc9104e27744ea8cd1183a318ca008489108255549b2956388a22d3aa00cad314962a4c5d88b2917722f14a009364a8231c943a4878109d250443598f0b0cc2055403b82b107d6106ca118489298a4efaa08c6590cba383c0aa809900ee096caad4e97820609f43a494110d663c2c8bb89c9134e263c4dc839d1d2e271a5f8cbf100ed558660c93deaabf2ed45cf8b21160e086c85d555d85620fac2139310aab70ac4105540d95a62a4c5d38b0f05a62ca23f8c3470fe14656205940ca293086c79087d92292465213cc279062955663598db8a91b52345865401a8021f3441e8fa716a1555e42786f6aaab11445a6554996c235945a14991857a0fca13ec10304c609f44c885810c0a493c4cad15d132a51029cfcb4b08a24e7aa1ac41921c54fe6228935f96961eac5a753138f9236e275dc7a3169d2646081827d04c60e248b7860b01e203a44c893131d76139c5404ebba2ba01dc1f582b1056a3aea989c4eb1501264613e81030712098c30593131322410ca8749918c164d7c07480f122de1d24273877922ba01dc1f582b5056227244dc94111322263c4c089c70d660ef474b535fa62603a4078877b09ce457403b83eb05624f7a989c0e901e21d2439284ed22be457403b839507d60ad415889c91372504435989c71b721f644c7427d8206098c13e85811a7234ec8ae877307da05749af427d84fa040c1c484f304c64fe48bb87492a924c4c3bc94351b66196438a86b30da2006415b83eb08324cfcaa991270f5654865e08b0d175e2d543ec9520aaa72e8c5818b4b268a5482aa8c01923163aa41818816a9b301a460553138206098c9fc827d071245dc98993dea74b462c12a9370a3174e9400c427d8e4a040c13193f922ee0e2413e87730eea13bc03980750afa462caa495510cb21b44a6c87f51d520242a6cc85525da25b440b94d9012155468bb8db313a626c430e89ccaa93040c13193f92a1d54e660e8cceaa430ee46dc518b883243048c554d98606082a13ec10307121c9413193f922ee1d249af878109de2674039857d26465364a89942309124efc32c86610c2e1acc87283e71b720e54941813704fa082c02055139b66024ca7ac7972a0a1fcaa75cbc129732deca51c62316d14d7e392877709d24574a2083eb07da1fbc15a82b1139226044dc898f26be008a9fcc579087a457439283eb07da51040ae87ef056a0ac49fc54a18f9e2b02a3ac45b273d517622d8da917d94e6e3e787449f9b36b457a4fb3812e4f126ecd5051cb637620d9cfb3195104a67e68b9482071d240818725036604a43488d3b0a421ddc3b9945d28362eec5e18bad0f9e2c2c59e868b1822004421a88572876092c22d834f17da54dc4fd939b1b4a0e4ca34c0f90c355176345869128ba50fea1f82032a415176345869718221a442c08011086a215ca0b8377072a0f0c07a80c30c361b443698651002e5414359953925f5514e4388efe9d57273431489b0825306cc2c0866502061c943a481290ee61dd469d86050d0e3aac59e8bad16162f04101941716a64bc665489ed23af36947125055a3ae32a2755c6871d56505c82a4eab8cca3aac10194e3167e275c64a8fb89d5719941be837b07ea0e5441389d7192a20b46bb412983661604332810304c604a49788d3b0d26493c34388510f022eb45e18bbb0f9e2f0459e866514222d4c19c8eab281f0fd46a352f1975a2f0c5dd87cf17822cf439287490eee506c5088b532516116c5f689fb20ae0e541bb4a11995234446fa41298366160433281030e4a098c3a481291a761e043498605249e1a1c4288a110672514c75583f528ca1e0419c8749105a27b44f38da519a2318c483882715020e54257943129524bc435993b6a5e34bc430d9475027611b2978c0f9024e0a3c12091e89d5752e425483c703d63aac04b8d3328d1284650894e313ae275464a8c631f722cfc5e28baf177a2d5496cc7cf1be92846508837d1afe0b849d48cd125b227b44fd87991b2a372e3e494f48253160433287250e92) (ReplayFast.packedGroup 6 0x4a9c5af4f1187d60c042544e4b8e4a138c38ad2731e2201da295c3370959126641f87d9224d01ae0358499098e196224cc06b098e007c24c852b0cc21c549e74e2196962d3c3d18b50984b517c725452b80d6131c24c8c2504c6536c988826300d612642638c2529b6198400f8e2102fe01c438a911329761acc01084cd0e9252c49998779267e08e49a78f83280e14aa999c26300d612642638c250cc2007c71094db00e64ccc27b54b18d661d24a908a2929e21de4a6083c32961548642786c9095a0cdc00d54f18e921dfc19f84a7072a529c99f54db8042007c26386611c4201c4161817f0e2a444c39284df29b61acc3a486ab0f021b4400d827b28464efc2448db9072a0ddc5e4427b8666129c13d8314a9b7139426f8021003e131c3308e2100e20b0c0bf871522261acc3a487750da2006c9a1950f2692534e52a8b3d17822de45a98b970cf241529f7d3ef107d4d0e3ba8337095a20045f8c2590629126624c8bf12685520658b821b15f949b641c84e124d92fc603584c709320e24612874917e2136c27094d3083e460ca3086b3268e2f24a409090a9a720e424c5481904e27546318db910861f64aaa4bf180d6131c330815517e212629e8c41b1e214df642191271b1a4902788c2ad29e1126624c806b098e3094988806b098e309424c86ab0cc2055438a86b304c61d2426f84e509c61e04368807700360cb413c915d24e64efc5e4950f2a7e508a24cc06b098e309438a86611e2212629a6c45116a54c166868b4a9e2305547889305269a10649be534d8e924cfc9a6927309c24f429a6c6b326994c16271927326f93c461318f11269e0fac788930509b613843bf937d109e09fca2fc61f0c462d72982d30500ed4f469e8937ca88f482c3ec8baf08162d329e8c6b3109e4f449a754458f5642429e8d53f073a4d4658e91d1164d09e6156827905d14c1615693d09e231c9427186d100ee006c156928c99770e8c1d38af8893301ac26386610e2a309465d815504c6126478884db00ee45741f582ad05ba4ef400d4f1184c61dfc368801b066a3c441f5915d269e138472dd2a92122188c5b887ab16f5126603584c70cc21c546128cbb02aa1acc26687491cb614a426d84dd0ef201dca599351004208ec24c801b055a0cc417444998d6616bc7bf84989cb71b1c03584c70cc21c546128cbb0d661d243bf933f1cb60fd49a786d100364e0419a88170f9220fc4fc8c95288a13849e49091105a1eac9825445a4e64d3272dc74919764cfc3bf81550d66098ca2280770afa1b4400d8335102e1f24a1b8e5aa88b0cec9de801b27ab0ab41f553bd8b4216bc40b5351a4e612629a6d33f269e2f2441393d51b722754aaa87d918c6449e6868b4e9e230ab418693bd00ed396e9a78bc91b7132ee0aa86b3003e1d2439284df09ca1dd4271805700ee1b4400d82ad06620ba48ae841b01ee1b1c9c0912721ca205c30b81310f924fc4a62883f2a422c945858f1516a5309638a8e5b2a0a006a279c0f30c1507ae8e88b1c80d701ac081827d04c61d240f584f326a213cc9a6806a89e7098c081806b03d632ec359827d0e923c44279939d0af245dc33089c9134e0f9c1ce879d0f9236e44e344f39e22098c081806b03d632ec612827d0e921dfc29484f2997736cc32b899089e7133465d857924de32ec32b83f3056a0aec3ca8077083a063427994d3250d3c460f586b300d6040c13e82630e92306c788939d00e601d42bc91770e2a27244d3809101260e7441389d518c64c2c96187c9107d3c460f5806b020609f413187491e214fd60f2913a984b07ac035827d0206098c3a48e5b184a1dd48a49351997615e492dccbb0cae264435983f3056a0aec03b818d24b6536c943525b9392269c4c78023138e0e7474bc7cf1b71309639281eb00d6040c13e82630e923a5c6128f11057a3a341054f118d663c448bb87150f2e496c4e489a7138e1f249f6534d9cb607ac0818263229353d4788c65707d93a5e0f5806b0206098c6128773197615e4a0f8cbb0cae0fcc15a8077031a182a65dc66107ce1e7a612c1eb00d6040c131878109d2396ca7a86571322396c1f982b505764c3403b41eb80d6040c13186590cba4a242bc855b056a07ac9ce83eb056a056c60c82e7288907ae0f5827d00d6040c94482b50cba056c32c855b04c613343a483eb1832106c17384f31d223aa400c44f39392269c4c6898f1302505410d8c2483d701ac081872503d61dd432c855b0cba056c94482b5183251120f5c10300d64a2415a826307d601ac08186590ab619740ad9289056a1e648b5872504fa30643a4841b2ab627444e4941513aa318c04889c708a2511a035ccbb1d2e01ac08182632aba3c2c330871503d645243bc84f310723c441f38801101a517c9a0c255062945260f581032aba3c2c330815500d609f43a4877f10721acc26683f5084e107c03b84e7296614ac5928bb516162e8c8a48bac8a5750544eb8ce526625314aa9920b0e46086c11fcb050fb22c1a0f5c1032aba3c2c38a8e9704c607ac1f582b728bd07ae65d823f273a01d4035877909e609f4081955d1e1619840aa87150d663a5c9988263099a1d241f38443067e4cfc9a7950f0da2006412a83150f92200441f8db913f60e5425781eb290208349fa828e847f01ac13e81032aba3c2c38a8cbb1d2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1744246427d8eea01ac34492730d1a01dc397822b046a27dca5383f1088a119c0ae865508de09f4265446f934e263c4e48981065b0e9c98b42638e9201ac3ba87730d121a34131807684fb142c081427b85ce0fba131c6650e5e0834115823513ee0b9c1f883eb02ba19540db8e13088a098c5d78bb717822f1413e941484c7015c22283c908e24e5ca608091099613e430c813514e2098c905827928f2511c85d4279975a36045da4263a9824e5c42094db13f627a46688d81104e2eb2081c01b02b6198a035c8bb020610f4035858104f611bc34b8fcb270a22ec081843d00d6160427a827b08de198c60893c31f96098c213915b02b64ce43be86ab0b62006c1968278a67322ec081843d00d6160427a827b08de198c0ad8c11084e4f0c7e58263267220ca9a9ca8b15962eb458582d317454ce6400939d07d511be03585811176040c13d91b70d1a10f47e5846f270945ce5a9840b164911be03585811176040c21e84f504f646dc346807722b613dc9e18fcb04c6133430d93110cc642fc1e880210e9247fc3bc933f04b24d3c9cf846f1002322c090899526724d4c7914d8788b63e024c1cb3916822cdc6b28b2a8a53015ca4c427d8fb2319a081c27d0206131c13d806b098a14a22f0cbc3167a28445a945298cc60614a66427da80e1c9445d827b00d61604131827d18221a5c34584271066215c38a85e10a4214a49e786ab26fa361c3bb84df0e4a44348b9955a8bc3507c27785e122b6131435586630b62056c00d427d80d61604131827d00ee0554033427da80e09ec03582631306148429493cf0d5609f49bed3810b6109f6131806b280e260c26f93cf04fa09ec2c086651b0e1ddc26f8749221a4d84a9d82b109120fac1fa927329b620b2725c3af189d260e131806b04f622ec2c080710d62507c27794070f02456c35590db02b6392c00f84c529621b5c33286371305392e26280710b0249cc7258339003616c437891958de612b24c1c7810e9253ac8ca898313da1224668943093071aac3a4919513da27bc4f38cd11bfe318ca18937d108249044c1801b055a0cb418a824128024efa4c1d097108206a42c285b10b661ffc361907f0f4a260c5418868a32b20b48fe919513d1501e39288bb04f601ac2c08773283e13bc00f84c50cc606140ad80772962501c2138833101620049ce928ca9631c94a20915f01ea049430d5407917601ac2c08773283e09ec2778663030a1ac403b915b02b6131401087750e4a199413187490c6e0964a53846f0f922014a588bc5285a367ca0354b1a9b620b41fa82e929622d346a98b1ea9b727b44f38cd118c65054a1894d3a69a2102a58d4c109660a6c15694b10b0a006aa60c99f183a32544ee9415164a354c5a954b1a9622f0c5858ccf176952c679189d7192a26a44f4870b26ca3e1c39f87930a8a251449b8acd0c46140a566c24b15f927a65908d53169d11be331815b159a11bc4f4801aa94f213c19e927328e712b425481e7079911be2e8846e959b203c1988acca66f4a9c5c748bb80d61a44131933711761dec26e810326224f3c92748bba66e01ac348924f04f6098c39284e5020609f49e788bb21b6057488653cfa2b64e0632a90daa66f01ac3438691249e1814349827b0b02098c3a493371f964e0426384dd0cc64e148ad877f02b64f3ca39822f288151ce99f934f29c62754631940728221eac9f49548a8232d8c3148b92a80f2d545d78d65176d4f3e19d9273286e0fac4058801273b0ab4566538184f601ac2c093370d22493c13184cd0e92040c13e939d07a2019c0ae8655221a456c158933f07d60fd49399550a66f01ac3438691249e09ec2c082630e4a1dd42728103266e198c0ae815b221a0ac4105933304b6215404c9410a66f1954033423ba4e60ad460d823b26670cf493982e8a63f0b843cf4f8397622c3c5dc8b5716824f6c60f8e24890b2c245d5824b266d0b0e93983ee84f74f3c035827b26660b0c34584851f064c7c9d1861f26972e3c6028b949f07137c69fcc2528c1295669f8b6485874f3c131806b0ca609ec6089333224e0b0c24285810e92295427b87791c5a3e0ca39534397464d2c5854f838d664bec9f789fb19a2309e65d882694ab01ac13d93330d16121426f946104f61dd499984df279e098c03586531822449c161868b090a1acc3a48a55090a4bea161c427184d09ee24293cf266601ac32986b30b02199413186c70d6201c40c581911f06449c988802109be0fb416194230d564efc3c0925f04f627e464a865b27913e0e0358581090a1b1c35881910316063c03893cf2666008432986b304c613343a486d3268613dc99f87790472019ca5894c1280e3e0a9a1c6c70da24e049e79333224e01ac2c084850d6206440c580710042194c35982630e92137c3ba94a705864d0ca6994b2a94f1acc1f78301061a205c42a84a7072a529c5da8bc3175a4cec58554a78d664bec8488db90fb247465b0862316e51216a6d806b0d0e1a4492786052666137427293cf0d66160433291d10e924cfc9a794a7072a1212954c3a71d6912163bf822f06fe4a2c9f789f9192a340c24292a8a3a31acc3a4933f269e529ca3f9465073a4742a6dc26300d6194c86d924ea79f4ccc03586512a0a449a999c06b0ca61604131806702054a9e3d58b92a24f1b44369801aa227) (ReplayFast.packedGroup 6 0x1ac397848d1c5a1dd43a483e5175a2ed45858b53164a185e790824b199e0d1c60f910687cb1dd4035810b0e5e12344fb8e2d0ee6015c3a48a05003a08ac1028c11106220e44058801101a10a403b85830a9a28a422283e50cba1acc30b83c90c0e4d9c9dc4a2987e60c540ad8018940b1dd4085806b0e5e12348c18773046e0b9c41c86578d223092246c389046a304213dc23705ce27dc1f5410b80d61d24085827b091a195c5149433138e0574a588a0529ea155488d91b5037e4b0a32bd149140a53d42aa865724b6446e88d9287a2ba0fb292dd1b5037e5332246cdb3057a12342aa855b0f3208ac03b87f302aa46d44c85149a86652c44e44a2984f6042c0358a290e5e08d4116943322922814a7a85550ca2457403b933b26194526a1994b12512544c049808f01224c649278555261e1ac2514c27b02161d245148a0529ea19442ae911b236a06fc7bc92870032008c3e793ed0eee513a88dca0529ea1574328855524b64522514ca2902161d2413d806b286652c4397910d044e3c8a514c27b021601ac4ea8c630e5e50cca588a29139e544c5d78bbd057a08ac2aa87cf251201dc4208445223528a6035810b04f61cbc4ea8c6313ae3254a1994b12a2628a42aa855b057a08ac3cc928900ee1fcc8da911aa963057413e8c190cc64e4c8da85550ab601dca588016945301aca1989a701260244a89898f00461fcc2aa87cf0f32210415a89f7088a4a2403b9319050a19940c8818b1aa628a44e854338aba508e26587970b5a53d2246cdb3057a082c2ad879906221fca13dc27b0216508a13dc27b02161234359925f13f232549df810b00d61cbc1198781045a08d403595070c0e50cc0ae826306ea52faa19c06b2866098c330952122b950ce03581550cae01dc2c185250ba6132ca1955078cca194c927931904c636549e4448d84f601ac397810b04661e041168235091a541aa9fd24f0c1d12360ae848d1831541ea83865d0cb2055403b95218aa215dc02380410a5d541e2468655221a53c628384ca84f709ec3bb810b00d653c49df93610e5e089c45dd4c11832197432c8155117553c69df947b0c0e1cbc118924ea8f71b1c612542b8cba19640aa855100ed4e5e85d89a6a6c308c43975215a4821e94ab1427d82ba306486d83ed0cc6493c98c81910af61ac213dc749021609ec03592150e5e27dc13e815b07e509f6359872f13ee497c4fe8dff04f61224355947b046e08141f983eb02aa194c32b827d24e6160c2d985a100320c5418b87ff090948563a4810b04f601ac90a815b0e5e27dc1f9427b891209ec9df5215a72e1d24035810b28f627dc1f583f3030609f403b942b277e0fd411b820513ee1e04355921500320c5424e849b26c150ae9278606a6c350ac9b054eba6321beaa15c7491e46275c4ee8c95183a20b4a1586650df65062a3dc9f709120b9c9df827b07d514162828092a72f01ac397532f88363a34aad52158b8e1534284932e84f711146698840821701ac3ba810b1a7e509c90a92c30da634fca1392c302b609ec3978235045a197433185550aba01dc03394b1138d09ee69f94272586056c9cb899104f54e5e2229396a42b042ca138d3f242a51ec36994cc84f71cbc4fb827b046d51ee90a810b0ee61dd4035874928f61cbc11686d3284e34fc00d9506a9b70f0c973547ba84e34fc5298bff0f321e7c3e4865727da06fc1f953ed8d66006400b8fc927da260290ac10b284e34fc3ba806b28f653340ad94db0e5e08d4116865d0cc6485492785550aba019c35889c9296306eca5854db9a7e509ca66872f02b627dc3cf94db0aaa4a244fb94db00ee06441f854db85ce0fc2a66c0171fdd51ee085877300d651ec3978235251253069279319184952c60c780c8a8f751ec08554a78f923e5aa4cd319251151ee3b9877500d6294c983cd3f17fe1e64286861b260e4bbaa13c7ed22214cee8da8e98a6331a24a134d3f8ab61fac3cb410b9a7e1dcc5b5810b17861b1ca3e452b88ce14aa69fc10b0d661dcc3ba806b0e921b1c98c94610ee6042c3638d3ea6334c645d68b0b26762ed298ccd3f0c0e199498c539d882220b2085c773273a042ca9154778fca221aa03c2352881042e9ce8773021601aca03946197a22a02a03c773273a1dd43a4940715162b2c5d68b0b16ce2ed45928b970e160e641a3824b199e376c4cf89a50d761af44ac890301120e2c05d8461111622843158100a80f1dcc9ce87750e92501ca23cb610c522e42a03cf2313ba307475a8ccf2821500644388e906514e76085938180d64df634386068217042c3b9946102164ce63b98c248aaf155c00d51c780ea471a98cc72f1e4627dc4eb89dd192a3074a16882d07ea0b6c1f5844528f51236331857b22ba098e1f683f106160b02085c48d04c61dcc7e5810aa62f551c510410b8cba056ca878a091832042c30d4fcb83ce49da78acf7f00ed12361318c1900d6543c32e8155091a1cbc11a822d117701dc2a8910c891b098c32e81550eea01ac3a4872f13ee09f41f58445272e29c424688bb1792209c4ea89e118c621c416b93fc94e32ebc5868bc116aa4c64593448da72e123445dcbad16162ed45a98b251e2a2882246d3971792209c4eb89d513c232546318871108251649fe8cbf241646a49639479018251da13ec2e70885098e13e826288df)) (q (ReplayFast.packedGroup 6 0x519c3de878326d24c5c2ba816f05361e643cf8e7b0ab6239c3f982eb054d4b5e6258bad041e2eec3e7874902162cf45f689fb1b4a116c5e0943b1616080486c824b164a3b141ca83a515de3dc603592e698973dc4085820f00d61d2496b850f0eee4fb46259433104e3adc0358749104e0e5465d92e78e5e4b9c11a822d0ab6489a973c72f29ea08d42aa92e6a8674fb44ea8c631e66540c41e87c9069e27545fb89d712123344a19872f0f321e5c9b38235045a0a6c885855507ea0f8c048807702760394064837901f20e5477b4c4b966e2cec57b8feb0f9e32bc413881f13ba275460e8c6317ee312a9f6c489293e50bc9f6944f104d52762f889caa89f0e9c95b8b08a887187c71b542f966e2cec57b935d16714b5e7b8820f00d6467e70a87809ee3042c10787491ee2143c3bb9533239e3b1c79189dd13aa30746318bf7189608047df8bec9897298c5518b3715ee1f3c657824b233a25bc41f870d0e8a16546254bdf98ee2f7a7b8c20f25ae042c0358749233e473c9e7845b13aa318c4208fbf1ee233442009366a33f042c8e7919ea79b0c943ff519f841e1d240858b11073a209c4eb8c770f0201ac8cf8b2f0e5e0834118836d249e3fe28cfc10b16224b5c1078749073a209c4eb8c770f02042c0359433233e1cbc1068227050e0db46d7897301962b6c0828134a5af042c10793cd0e9201ac3bb92d7279e4fb62448f32a79f209c66f86290c4628a430386871c6b0e7458d4cdf873a2c52514c39d162d083e085806b0e921dd43b9820f14522d045878b6b1c6a1cbc1068235045a489c2aa855d00ee271c0a980e5019203e45e18bb1069e092c1d3810519be01245794e35978a2d043ba806b16520d24200872f17862c3c59483b30e92083471a5057a3fe2bca514c20f0ee61dd4085806b0e9228a4397820d046a08b491385550aba01dc82b8b0b16ce2cf44e4815301ca032407c8bad069e092c0828aef00920e9466f505780d628a4107872f046a042c11687730eea1d2482b5393869e518a82bd2270aaa01dc9dc905715fa188c57d5057874e489c2aa80770aba08349c9845b20ad4ee6078953ea72f054c32e5057a44e155403b855d20ae27ec42088430f921acc3cc9443298219729c9cb2d166e2bdc4b98feb02a60394125882701922774653810504e2012456d4a298216083c3ba874914522f045928b3d0692100422d939326cd2f7e5ef8c3ca7272c2c1cc9056a6cf242c4fd83db20762102514c10b041e1dd4035874914514c5e200834907b54c3e3178ae8a61b18bc56c4f7b8c5e2b6a529c2491ef528a679189d518c6294c5148b3694a7294c5f64a29a39e3b1c79189d718ee53fc4ea8bf713ba30745318aa315ee2c441258bfb071e11845148a538f92294c3cc4a299b721d048258745217a1c3442e80b12071083e08587730eea1fdc3a48a29041e2d026e1c62f15e5083e5d88bb90e162dac5878bc31526292c569834f074e092c5fd882708b2115c22389d713ba27544e58ca7183a2fdc9b2921b071e1f6c27e80bb25f2021c445885d11de22841518885041e04041948f8c9453042c3ba8749293e28a408587730eea1d246e151498ace01da6e1d54f1b86209c75b83a715f63ad43118afd22371a1c8b74feb874e2bda6e1c9dd13aa334460e8c6322ce3fac88d8ba9069e116c51689d518c60d3c7f583a717ee275c484845b206610146e1511b999e29727f5cb05293a2c1a6e1cabf14fe28dc5d487b1069e25bc5f689171ab928a63a4810b0eea18dc5148ad314962ec45e18b41280a2f145dc8b0f16520d2420086d707663d5c41389d7192a31dc4e58de31eb617dc7b68fea945318dc5148acf175e2f045db8b0d164e4dac1d986d72236209a514ca291b862eb45da8b25167a116c101840114421b1c4fc865d121204eca09511b93ba275460e8c63262d370e79189dd13aa334460e8c6322ce370c5908b1f215f333c57a4dc3a15e370c5d450afa93a29726e1c45b285d28a63328a28992f473c5d68bb516162c9459e8399199e092c22d8dc2945328a45a08bc51652325ca184a29a93e28a47918bad176a2c9459e87d9201b10046a34a2993ae27744ea8c95183a318c416916717da10049054a05908620fc92087cf2aa9202e24488408c2f4d345e14505a49e19721a2cda52259042e035810b068a1cbc24685050a9a50cc30b8c11107210a403b855522ee544a30bc2e727264f3c41c454d8eea20047c245059d1e20c21f2c62316f90d161a28bc3021601ac3a4872f041a123459483e504623044806883887cb0d141f2953a868b0f94085806b0e5e0d142828227046230444189329107210a403b854d10162722282c345176a2eb4085806b0e5e12341f287490f0227dc30b932918220b9c115883322fe215c28289c88c2f2c2c2468b250d1620c4426861716a50d16085806b0e5e123410683e50e920d141138231182220c4994883907ea10a403b854d272e202e3638c188a9b50ac2a886eb215d0d16085806b0e5e12341f284890d561d243c089f7101608ac1028c1110624ca441c884d08523b241a28077104e174c4ea858318c6153447f8a2890171cbc24689f7091208dc1738839106645fc34588570a0a008c4dc898f26ba2602282c9f7046e0b9c8bf850504f611a4233801a87cb0f94085918317861dcc78e43e58216) (q (ReplayFast.packedGroup 6 0xef457390af80d62f4281ec82713ba307487f4d5796e2355c1de8ae71c36333a775c84f1917079c6454e1b934a307448189dd2525355e5b88a7b15761f6499888271b7227744ea8c1d18c636043ee92b5144112d601293310fee1d248c68829096a2b0c5418a3b173e2ea45908b0704360ecc413806b13ae339463b87231dd615cc5ba84d104322d3c4258d57058e3d6c60888371671355e1d987c5135e26cc73d80d9207a355c1b6421984360ecc41389d719ca1c8c268857313ba307465390ed13c221c44ea8c6318ee386c3f1821908aa42ba10cc3b3110e26bc3e2805f24a60d3410c50af85ae1f144d789b3110e39ec060840908f9386e10d83b3104e275c672872309a2277460e8ca721da0ecc41389dd183a412c39f874113aa318c4eb8db9108216540d490bd1e523eac01944b5804a46343bf8749096a2c1458f8b9d04360ecc3d7882700d6275c63b8eeb16e638b458f8b0507662e7410d8e1a9dd71a443078839019645ea70dcb4d104e275463189d718ee28dc53f8abf28621f7c70d884308aa3bac06c840906e1386e3ef87e1104e278443889d518c618dc41e90af01821af423e8b9107ea386aa18cb4d104e27546318db9108206a42299430a87706b4a19c17f03d150c63598637215e1aec5c8868b285f21248a350af94fe2afca2144b5a31a38b40128749282a277460e8d7b13aa318c51087d9298a360465389d71352339476493310c6e4e7c25a90aea7db1ebc86a44b5896a114457c44b58f5e0bec2ca8fb508b6086c25a5247a1aa1e4a8c6c025231a2ebc5d28b0d27ca2c9c1d994caa31b00943a4918d248d4efe3439146a74339ec43f88ef10f20ca413a862d004d4b5e31b92e70f924b5a973c84f0bb21b1c7bf93190ded4b5e41389d518c6277460e8db90e7e210495ac5950352510a923cb0716420ecc41389dd183a275c6728b9f26621f045d48a3b15062b0caaf9479082636b48ebc4631e9b1f8c7a6518da56a3c8c4ee8c1d26621f643d590ff9b5a2c0a25ad0bd0e461eb44708943096a43542a28c289ff33fe41b850e798fe17643439277035a05fc03581e90a5e04ac30446018c020dc284ec507008d41c6964909d15c141068c68bae9a6f213ca6086fb0dee07942eb807698472cb43118b2e88af0ee41dd8ad6841f2cdc3ec8b3882872d14085c623168500960a1820f00d6009469b884d08ae042c3978c3d280a08c41138c11244e197e2aa935488af083c0128457085e311c0a1820f004a38b4a9d44578286083c0128d37109a2e6c5e1810b280a1ddc778402582862f0c5d8820f00d62d5c22b8bbf004a042c3978b41041a30f459492491846357a012c06b0cbe38540124ca181d2183a64bc3e516d500960a1865f0eee2dac5d88bb90e16115c5df8b5717862a4c5258ad30e922ca4a96924913ae27744ea89e118ee242460e8bf710e2371c60384fd09fe042c5a08d5f248e0d241fb81f31eae009405b885d17ce1164613465f8286115c5df874902163e0a22bc1431786083c3b98b6b1ed251f20a1c20f00d6115c08581430e5e197c5d68bbb0f9e328459e8b0b192e27948738202992f2cf45dd8b53192e37d422590411402514c592465f80d6083c0a1872f08ae042c32f8ca1844e08c49138c110aaa20e4418935510ae155403b81831822328232fc06b041e050c397845702161d2432f907121cf10bc7b8507193ca27dc3cf855526aa1a44a1f465f992e0fd432f904185ce08b48708555244d3dc611a8c1110713cce5978df51689195e348827980d6181a0a1c4570912042c107806b0e92195c5d68bbb167a50ec5da845b04be1ddc3858bed16ce27ec4fc89fd1b4a310c4848dff04f21d0474287a709fa13fc70a8251167a2b2c5458a43164a309c5a98d37109a2e5c2df87ff05aa0c9447488eb110e216c604814307fe504a613c34f281235d40cf80b917d5195e03586571c2a309a64bd4711071309e32b84570216083c03587490912325c41c83f5085e41046134c97a53a3042625cbed1675195e10784570216312c3bb84890e92195c4188c97109a01ac30387771849325e5e48e1113072fb44c146578d16195a625c4890e923c8c799942e8a9b26ac4fe4457841e01ac08584570a9a1cbc61ec235045a30449138bfb90721554870454d8a9a083c0858e2d0eea2eb459e8b0b16a62ed42258a2114bb475c4fd454d841e042c7b48e2d0ee61dd43a4854d288e29743ec8cbb21fd15368b38d9f1305115e1078f6902161dd4035874908ae1cbc2a6883117bf20cc1738c1088af531c64b420f98962f140858b4100d61d241078e1517862ca49f9943117be275a107c10b18962d041a78749041e2f0c8738bc5177e2ec45498a4b15a618dc3c08b0f2a760e9c3c1882717f6275c22c8457192a1ef461e8f710fa2221c8329159173641c45be8fd98d061a046ae4f719762092c1d38b41069e1d2441389d517ee0e3c4ee8c1d13ae32545df8caf1d0a1d1438684f901f22efc5a08a9314962b4c7e88b9b20ca216c07d8af307863dc27e8c6c70c3530f65df8b41178a2c3c1d3882713ae32543de89d518c6242463b8bb1069e2fec22b8a4b15a62ca49d08401187a3db43dd82111fa23f62625cc4b175a083c5dd87cf02162cf4035874908b62fb44fd89f9188632544848e8525ae385459e8bc117762b2c52193bf164a) (ReplayFast.packedGroup 6 0x1efc67287c113aa318c421957d165e1114abd8b171d46475aabed0631dd100ce1d38032a93f253c2e14e99a4e63a62019c7491f5e36e43e484b5261200ca9e3c0c506f900ce3a480250efe143c7d7931325ae4fd44138db90fc612d49e389d518c6210c222870313ba3074a8989d719ca315c64a87bf0f8200cc30f8b1b2af62ccc77490278d06409a9fac61f16914b5e98987031f5e009425a877f0a1e1fdc3a48ac513ae27744ea89df19ca3074631898b18ae544c124957327ea2dec5b787c10f7e21b4421845517ce221c4a792d6a7eb11d442a8ac507721fdc6dc949f0f9201d42aa85d512db25b440b83010f394c4e1d393129e2b20fc3e48f150d1a4fd2989c6c7262555ee945957f17dd553e3f6833708ce478c256549f88ea1c0c4ee8c1d2a26275c6728c5713aa318c3c188432af61f04a4f5313804a1d2441389dd194e12d43bf85d92aea3ebcaa7957d2b0a2d1498994eaab0b1d2441385d92aea36e43e494eb16aa27546318843088a21b43a4870313ba3074a8985d92aea143c0198cf91626560e8ae958187da55fe1f581552a7555f63a49187104d55ee23a89dd183a0924381951313ae339462b89d518c61e0c436884321e6527eaaf8219164d43ce64a87bf28f13ebe25a949f1f5e3da4a9e8f6921e655e64cb8afca97f0c9c88e50f38e920e9c413874921e652fcabbce2d168952fe22894beaae3256c3e250f39ed255c4879556f8c3e55baa29c61f28a62c6a879cf690fee187c879956f9c5a2d22879c7490c3e277460e87032a26275c6728c5710521e0c10c8b1b0c3e514c4ea8c63197e43caa29c44508962ccc1c49285182143ce3a489dd183a0924381951313aa2fdc31b94529f5f527c01284b50efe1d248798b0516e62ebc876956f2a690bc67d7884105e20bec137556f8d6655dcab78b4caaef275463189d7192a1764aba884f29d61f2440287eb0fda21047bc844503be12b451c86fcaaeb01aca90556f93aa318c4eb8c950dae2dcc51b8abf0f061fdc31b847523521f04aaa8841197e55d404086c32ade25f2abac7e7136e55be3df8c08a1e7527c01284b50efe43cc57e8b0d132e2bf435985d92ade189c56b91ff197555be2ec86d71536296c50986b30fee1d2431b882713aa318c0359521231a2be4a7587c91aaf355c420518d904e275463189dd183a01a44f0887113ae1efc64a91a90f82355c73d8c09197e23bc5f38327033a1202879c74921da43cca4f80250efe0e9c3fb956f279255cc3e0874913ba307412487032a26329c287918d16de1aec35e888710ea23a4194862d004e2b34139518d8e92277460e82490e06544c4ea8bf718c618dc30f918caadf4f24ab79573955e55c630f8ab6aadf275c67287c10f7e1d244ee8c1d04921c0ca898c5713aa2fdc6318c950c6e55b45b7918d9aae32fc8c6556d8d761af45f38c092acf19fc207882ca1e71d2487990ecaaa3176442794eb23fe1bfc3f587ed03be44ba879c0250efe527c35989dd194e554487955658f9236b2124c2490fca2b22aafc445292645741f58c1b07da0ad411c87ef06f952fe38194beaabb2784aa9c87105ad54fe3138af0a1e71d24a9f90f2aaa31764aa783b9077a2a9c8ff8a96aa9f028c04f87492a8f092c139553f93aa318c3a489dd183a01a436b86371aae32fc1d387490e06277460e951313aa2fdc31b918ca9d717644278f7f00ee0794a75553b856a01daa90c5550d12160a879c9d518c6277460e80690bb21b5c38186b30c6e43cca5f83b9077a2d148ff8ae09bc3278443889d7192a103c6f0882ca1e72abc38189dd183a544c41e90f2aa2700fc01e874280671c0c4eb8ce50f7e1f0462b89dd183a325410d91a70e4630246ae887f09a224d49528f4500662182a83c62715b1355e38189d518c6277460e8069107a06a4564873f007a355a7daca9f07663ed2a4fc0250efe2e74a4f8b02a9ff306c69f942707e206dc00c54b198224a22a4fc74921da27546318b710e9227744ea8c1d17ee527c9c3919b0c6e541ca5894fea3371f948cd54b18b3252c2a83c81f0352069c4208739072553fe36b8a7b157638daa4fcb71270e1acc2ec949f07720ef45a591ff15cd527e31b8749157629ec36b949f297d531e2aa8582a3130c7c8c454bf8d66513aa4fc9dd183a527a8d3c413234d52c62ca824b0e89527e41e81a90e821cfc1248d56a86320f422990f383521cfc6abc5951c6d12d6012877f0e9212d46ab943121e601ac5e88aeb26fa18b45c952d79812170c33f81cf0dc543ce5838ba9173e4cc45ba92d71ed243ca550c2df15414b5e87689d518c62dd45db8843088a20fc3f2886d14762a0c56189d7192a1f043df9479169e187c5c9884f25ae0e541de8aeb03ce44ec255868925154b5e5618a83147621b4421883f0fca32543e087bf28f24b5c5a75479a352282aa18cd57175200949989430a8a70ee48c654318e9250c48768b06a8632c1c1d386b313ba30745839431160e1d24a27c9d517ee277460e824b0e860e44a1fc4f928d150c63a492b5907a36b2952c00d048a140c3a1518d84960e440d394429aaf00946ab8b9d0f562ebc32b8b731ed254d2876c3a7104d355e3a48d5721da4a947168af9197645ee41390ff93aa318c6b250ed874e1f64a65503d8b2a12f42814d57804a2c0c3ec84b526621d2431b8d57207a)))) (q (q (ReplayFast.packedGroup 6 0xc7c789837114063b6a11dc0250e9205fc5818f39163a0ecc41389d518c612d4019938104062cd4035877f256a1acc36d955d0f922104222823b1ff3493c94446db804a1d240bf8b031e722c741d9882713c221c44ea8c6313ae325466884b500664e041018b35171e2e9453d8abb14661dfc95a8b4b230e354c22986db0cfa34bcab64f3982fe0094019938100d62f445324cd38566484a17ec55d29e105fe019865702fe00943bf84b500661d24035938119a62c145d78f3904062c7c59b821b0766209c4eb89d5192a31dc63188431f5e11145a682fd08163fe279ccb9100d62f44773c62d15d1334e3a480250fee1dfc25a8033256a05fc03593811dce3ce458091c904062bdc6698faf907e1f247d751c997a218b456b4fb5a77201da79cc749004a1fdc3bf84b500664ad40bf806b27024e8479182030fee4ad477384750a1e27744ea8ca718c63ed441f88430f921114a4d8faf23922c449b583b313ba307412487032a26275c6728c57194e32543df87c1289e3a8c0868e7b1e7221fa7d7d2b51f5e181aa4dcb3328a749ccac053a18e9201ac7738bd1295e1c0c3a489d713ba339460e8c572a264c944ea8c6310861114abd93a12ae6513eabf956ea7431114abd8a9516653b9e7738a1314b62a6c5868b0115f218b456b8bd1282a3b24a628af513ae33443f187e51f4e32543df84550f8243b67518c0a9dcf143c77394151d9253144eb89dd13aa1f946728c95194e318c62b8fb51a1a2d245898b5504363a8c3df87c127413ce64778879004e3ce2773cbd11dce2b147c4d53516913b9e38189d713ba27546728c95183a318c62b951310da210c222955f2b061efc3e08ee716922a9cabe8b2a9dcf3b9cab78b329e9b2f447c442fd8cca493c41682b507ea0faa0bfc749004a1dfc25a8033256a3d3458290ed13aa2fdc63189d7192a1acc0bf8b910d7a1aec5d78a3714fe2afc035944f28a62cdc101906317a229845748077077a0b1c3df8f3b1dd2210417e8ec4a8a701ac95a955d0f921fac3f688411ef211140ad80670c0d513e012877f096a00cc95a8f4d175e1acc0bf8b91160a2d341dc944f166e51541fd8fa0a89f00943bf84b500664ad47a68baf0e922c1487689d7192a2d343e083b913aa318c66886b302fe2e4451b8a7f157e461c22987bf2ad94ad62aa85d509ce1a3c2c14f4d80d600943bf84b500661acc0bf87491e9a4ad45868b01289e1af435d8a9b14b6284c4eb89dd13aa32543df8c1d18c601a45f3888b126e514c57b9063181229841638076a8a7318c381850f2aba1f2456488410e7e40f41c1892ca89f2a6c52d8a1315f24b5c316941517a22b5a96bc9d713ba275464a87bf183a318c3e080692ad93d3603580330e923d344fd8cd1256b209c95a8f229e9b1d247a690eca56b2f4475b4f4d80d61c0c012877f096a00cc359817f0e92277460e92d728a64ad438189dd183a544c4eb8ce518ae329c64a8841289e080c9b58fb516222ccc3e08ea30d7a3d32a27c8410f92277460e82490e06544c4eb8ce518ae27545fb86b317a25344332924f058e513ca4d8ab72ae718b454b544f97a21acc57883bd289d526e65f8909192a1efc416957315ca0ef4a4d55738d7a2f9c60490632adf18b456d549b966610146048be70346526aa29d2732aba1f24a298840aabb49cc35990e71f5e4a2419e82b51f2e4f8a7d7d2731f5d4b5e3a489dd183a0924381951313ae339462b8c9500d600943bf84b500661acc0bf92d716aa2d2455387c10f7e1aec35e8be718123a8c5898bd12a6b18b456e52d780d600943bf84b500661acc0bf874925ae11441dc870313ba3074a8989d719ca315c4f0887119a22104aae87c92aa254d4101936b1f4e2c42a9ac6b317a253443329534aaa302840518480a9a319748c88ca10c1e53449b6553593ba307412487032a26275c6728c57264a32543df8ca92ada2cca96bc3b913c221c44ee8ca7096a00943a492d70142028c7da848122ba514e2229580a5af0ee43a489dd183a1c0ca8989d719ca315c6688451230f01ac25a80330d6621043e490e7230e464460c92891f2e269c7d389cea30f483c92750e7a2ba181c7d7d187249d05fe3438c7f228e49dca8e91911002213c0bf81ad00d6439c0f493270c12038c0234033896a00943bf8faf00662c145ce8b7325ae1754aba9534a5af2dcca298b4d2a6a4b5c5b9545388ea2b144ea8c630c03555442142198c021c8a019cfaf004a12d4019821916e23da49c3531384062cd210ccf69043255e2488c017122108667b487490431461e15a93130f39086610c91872aed4c4e32a83f0a30f461c5624219aade1c0c56289d713ba27546728c1d18c6315ca8995730431475e2aa85d50d2a160a10cc8430e0620a43c187f70432514a78ac5d50b05265e870883880673ebc01284b50efe00cc5b8938716061d244cb8f1513aa43b278acb4b109e1764aba8c631e29265e23a83b9104e2754631930480673ebc01284b50efe00cc57e8b0d132e2bf43a485d92aea475c57c92d78c4e1b1caa851d795fa2a6c52d8a1308ea32ec4138db913ae27543f187e518c61f04879884280674c4cab992d726263ebc25a803316f62d141d391d6aaff275c4ea8c950f7e318c3e09063261321b47748842a3af1d246dc87c9261229bc5138b6f1b721f8c41389d7192a) (ReplayFast.packedGroup 6 0x365417482b3055e416c9e386630ab6282400b81090c35475e59b8ca91699461e42781df198d416e4b9808f012601040228ca9051e0f046f442858d6600940198779050a2d7c8c393e91ff201d48ea868729163064a8e905b1319461e012828500663aae3bc8ee2989f15546d949a78aaa0a260c78076850b00cc3bc8289050a511c3598ff911fe0ad403a89a704463e5ca7c9333230d269e3598ff911fe0cec15a807523aa3aac0ae827d22fe198c20d82e70ab621542ed8e1923ae038c12e951689e73a8ca6c42858bde1acc8ea87490c6e1b5c3438c7f2a3a3064944815502b60b1c47f905b131e00dc48f89a712d2273c14289d1075e313c8fc42858d0e23fc19d82b500d6256c427841b26660a1425881e709e547e638183af1aa61efc413897513ba378460e9430851300cc3bc8289184947c622283f2a3af09f48f88016a3ab157469f9427020547263e488409c973e5ca7c87c923f10a26019877923a201ac35980330ef21d241448e4b29313ebe4d8862313a5392e4ad86d70d66097c3fb8637056a0cec5ff8faf1c96306465b82231f2e082c8c3c7c921cf09045e492fea0b7509c00c4e4b856a2ffc3328e4a9f5f49cc7d7827e9c9752e482d8b45162e392c6a9505b9f5e0fd44168fef93da33449e74faf85d245fc111862313610a26035828912b7175ca90428992b60a0c144915e91ff108419d88fe996f269c01b891f12d2273c4e889d3075e46324add15d293223fe15a822f05d11b6e0cd86e2896b47545da417f92a21b6a019c17f1c5a00940198bad096a4d0c5da44b582fe01ac0198b0b004a2e8c5d6877f23ae23fc25a86911a9620e44cb8b530c1e2c940c68cb700ee109c59e44b582fe38b401980250efe2eb40bf88ff16162d4c4ad803302fe00943bf806b23ae12d459283d110522c2c7908ba304362d4c5bc8bad0c2e4d4c1258347225a23f479ccc770bfe0db225ad0e1132e20cc6088801056a3e5c5ff84b491ff01ac80f8ba316f238b43598f6900d60bf45cb86bd0d762c2c5658a8b0a1e1d245a988ff167a1c0c1258e2515820d3c47e89010fca256460e888b0bca33d4501c9370a0523fea588427056a45fc4e48c1b1f2e0fc40ad8f8e82ff00cc0128ba3178205fc74941ff9d22368c4e4417f806605fc012806b0efe07fc47f8203167a280c79c82fd139235560ae827d19460fcc36982bb002d23fe0bf80250efe00cc0ff884f0bb21b1c97388ff1aa907fe0128033161607fc5d14f399b66306c2aa92729aab1fb4a668a5d83be1bfa0ffcb2504362f048b98f2103fd26864f68fa70477114ca3c41ff96a62b2c5458a430c2e370447a8fa682ff00cc5e0802500d62e8c5d68b0b0efe05fc5e8937d15de2e5c0ff8b3d04764eb45a992b525160bf4303860d249e03a419e8cd3139108ee35982fd0c0e183492780e9221a0acc1148f9704161fb412d41ffa56a4574ac1844503fe210c50088710476280c5a9423ba6fa2e5c5e88aef20b60c5c17e86070c1a493c07482b5242627220ffd2b521ce26843e48ac116a505fe0198bc1004a2e8c5d6870316161dfc3a48b7903fe05fc11d8b3d14ba1c0c2878d550fc621b476dc78f13f535565cb87c10e061efc5658a431d2a27ec4fc8c9520c601946ae893918862a2c52192a51e8a0d3c4a54a5d80662eb40128ba316162f045bc877f0e0607fc0bf8b970f8201ac11d8b3d0e921efc33c8acb1516290c28786b30d761af417e88ff08b629742aa86631db61e5c4fa95250f9220146a381ad1aa93b6e92c81b7299929763818a5d0fca45d41244a5d97ce222c49b88e10f0630240b39063080a1ac44f689e70cba310c483813b254a0a9c1ef423b8832280cac18bef07d6155411d815b057634fc00d4a039a7e25b24d0c6b305fa23fc4b6958317de155411d496d88ce11a4a6648ff8fd6173c28489a082ff17640bf884f167a23fc36586c9299a1fb4a4448ff8bb255d43a494eb0f92552c6d641ff96f22c2c5a981ff11fe256e59e8a5d1df523fe5858bc116a61f0428787f70e9205fc5cb86790f7e23fcac180750aaa17544ad87c90fd61fb441f94cd13f2056c64a8d9507d9256e42a896c91ff19e45658a8b1486111442189fb13f227fc6218c95131609248d480651812255436d87e315811b6e5f385c303921b8a0bfc5d92aea560c0bf86c924b512d68bf89c883ff2f0403586b303fe15542ea85830cca0bf4331813b04762cf422583fb195228444f387c9120e1e7414d83de847736cc0ae89c883ff1acc5e087c116f201ac5658a8b14861d240ff8b970cf21aec35e82fd0f7e1b6c11d9583096a23fa36dc7c113f627e46218c95049255b225acacb1516290c3e487e517ce30240b380770d623e5c60c89c883ff1acc0bf8b3d04761a0c3408a5d07f6112c3c18acb1516290c65f88410fca07fc47e8e2483ff24243e08e7b1812239c5f381a307be07fc1ee423ba5e22cf20bfd15d02fe30648c886591392156c15e942707e2056c7f7417fa6320ad45ff917f07e2272432a8db2806705fc012877f096a00cc95a823b0d223da44cb9271262508ee035802502fe2c0c5ce8a7b157600cc2f784b50f061dfc3fb8749174a4e045c78f39163a080c1d98b35104e275c4ea89e1192a31dc63188711d4608ec6dc8faf10da210c3f28b4b08aa2f9c2058d53112e256c33e87c3042e)) (q (ReplayFast.packedGroup 6 0x10ac5a241d9908611140ec8c231df642220ecc33b03b1171638180f3006e009401987790e922cb445d85c5123e39bc69bc9fb19a21b1c69b4e6f9df6210c5a1844513370cfc1e0884f251612a248fc5d72ae922eea2f8b588b8b01d427b833b165a17144fd8c4319a241c455286c7045e4a946fe822308562d0a2e2c33b1df6210c5a1844503b30f04215884f095103ce019877928f600cc47f803711762754631883f10861f24222958300e64c2a01bc025006e2e8c5e08e93006e2f04359803301e607642e2891f249e14148c886590aaa01dc0a781531806272248fcb3d164a2eb435982c702be2e5c48f86d913ce241c200845b1a8e40ec98b491f8d762c9459e834915962a2c52186b328ce199433e865d2afa39bc09d939513f117165928bc115962a2c52186b31ff20cec03591d512b60fd420d834716a6185c9ec8fa711ea0dac065860c83b303cc35980330ef200940ec924f23221964a4a85551f69076601986b301e6247c47f8ff881e700dc5e0802517462eb4019877916ce097c3fb874916f23fbc0798b250f82290c5458acb0c3a2cf41a4840109a61e0c381863703b227b44f38d97127a252c63189070f7e30d42f385e5042a2174432886110ee25444be88e710fe1714a8a813d0c4a1b0c02584ff0a3d076659e83490802134c381882d0cca1a040ec87231326266c4968c7d0bee0dba0eccacb234e290c6ae88df069210043c1870315161acc10a8f451296242ca8a813b0cb903ce01b80330ef22d9c5bc8fef0c3a2e5c35980f31f5e01ac98c81d881e700dc7f78bc10d6600cc3bc807101e6471c32e865913a3470c4b4ca090c3503ce03580330ef200945d18b79175a1c0c359874901e627b44f38c4318c608bc59e8b67175a18945778aa5254a529c5f640f3845e0cec03882c706b22cf43bc8b6716f2134c5658a4304be1d24079919113a22d4c4b491a913921efc73d81f11f2e23343e4821f19fe37d27f7c03716f200cc3bc8b670d6618745cb949900661de415a93069cdf1aec35e90632afa3574a3b884092b70ad48bf8223139107664ad807703b24e5c4e440f38cca36546548fef16a500de359802500661de43a48637006e4cc473780f315762e749a28b5f173e2e948fc88270c5218bc5c7925b15cd47e64eb89dd13aa26a460e8c631af6360451082fb0b2a42f427e88e11286359c22d87b321a903ce7378037004a4cc435980330ef21d2431b80f3159e2ebc5db8b6927ca47e441386290c5e2e64578925b8d0e3f2c88d8bc8a3f3275c4ee89d5135230746318d7b1b02288417d8595217a13f447089431ace116c9f640f39cde00dc01980f3006601ac3a487791e824f3a876c1dd27893d069be94608c131084a7240f380d61de43a480f30f561f043a489d518c6277460e89d7192a2b0c5418a3b17522ce43df806926fa4a9c35d86bd20c6302a079c9d518c6277460e89d7192a1acc31b87ab15862a0c51d8ba90f7e01a4079924f0a0a19640aa80770aee3d0459087c10c1228ec5418ac313ae32542f786b30dae47e4aab8b4e9e83183c0778f4081e71eac92d82c713aa318c4ee8c1d13ae32545618a8314762ea459087bf00d203cc304d2a70d761af487640f3964228ec5418ac3067601c416385ef0d6618dc36b868723f230645a7841b109e4b9c0798608a4b701d4117944101de1eac7a0cf4116c539be01280330ef239bc7714d37984a34dc6fe81429cdf00dc01987791cdd22ee3bc8749104e30948388d372982543c93b88bb14122f24112861b024235fa737d445297100de01b806b0d6639bc69fd24f0a0a19642aa87ef0c1d300e69f8c0300313ebe01092b29cdf00cc3bc8037184a01ac359895b263201dc9cb86b326324644035895b00ee1de47d781d99cde34fc99381d924ed300e3f69326850b213c6634037850a1acc01280330ef200dc5af93e90ef22d7c0af8c029fdf0f044278cc725ce0dfc97880f4806f0a1435980330ef200dc0af8fef28c92a962ae8aa509953fbe01b806b0c0e1acc142803702be0b1c01987790e92199448f8cb713ae27744ea8c95183a318c41687bf20b61aec35e8fef1bc6101458f8a9f142e297ca6c4fef94363fba82dcb331bc62c6a7f7cb1114c62a8c2798b36996f209c66f898f8c5238d248fc15f00d61de4a30415f80ea1a1c63f919129164dfa01bc0330ef200dc6124159845e3654111809120b500de01980370ef252e201bcfef050a00cc01b80710d66057c32e951d02b2247ca43415f8d66464436b833b00e21fdc3a48637131e213c0af8f971a7e200c3f686fd03be00620afc08f02be19724c7c25f0876088c65b898ea30f2c54894c623162d088e11182b305d100de35991910dae0cec3fb87490c6e08bc4e88969006e3e5c737c80110061bda4e8c22f067601c403a83c1109e4a2c8c392e72a6e0dfc73780f492d31974a8e8159002e247e92e82af0f3100de12f804113a2263c4e9803712d2247c022912923193fbe035828500661de43a4866524b652e47f7866506761de47dc882d109e0fd49739070a5e3077c379925d27114b9e1e381e70961496e14286b300661de4117925b13ce318c611907117da1f247cb8da3254b44340708d7ea4b700cc3bc8285297208bc19d86b31b2a496c174855d055e34fc4fa86630f2e006c40181ad0dfd496e117833b0d66) (q (ReplayFast.packedGroup 6 0x1160198b7d17864bf40198505006a0094427868926324a2c19e88050ef24b9c02a8045267d201601a803316fa00945e1877f0bb22012282c033178a00d401285051ae23064634919124e6313c4e3450580662f1401a802514722df49278d7108360ad48ea850507e128e60198035178628e420d931925f934fe5878ca18ef23d0251cc033004a2f0c97e8bc51cde35c2402c62720ad00d60198035100a01ac303803500663da49a4480597861a44345934682bf0ac4114928c806b00cc5ab8025174e2f0c5d88bc50a9227b40af83f50f562ee401a93731d8610ec41686652322196403594d10c1e32843e4879501de0dd44e38af304160eec12092fe8a0b19540ae92e5138d00d62828bc50f562ee48c88c19138e00d4601450594722f120afc54913da24944858033178a2d5c0128ba71786292c56987490a0a3aac5a083fb0f5635c43df87c11d8617bc32e813b02be2e6c8318d5d10fe302446f889911d62014594952d19260d247ab92d11fd25452402c6590aaa19748c8806b29a220143ca860f19421fbc90989c682bf01ac0af8d3e9d8700940198ba716822ec45e18b7d1d863d063118b6a9d872d5c3bc8b0f26f227545fb8e249d570094019854913da14145e28d7118d330648c889c7057a53fa282cbc516ae2f0c332933f195214145a04549804a00cc5d38bc30e9233449bc88270ef254b45b5854907c9141673791d50a0a300c74a89c70ab631a2282c15b268e141474fc2b507e13a5660192c3138e0aec8bf4e6fa63239bc15a87eb0fda4b0c0ad83f09cdf0ad48ea8f9722fe271a732c3470e06086c1cc8ccf0986267a72dc30b07d9392e1a4892c9b7b1fb49c445c5866e1fb48f14045a6320cfc11185c5050a00dc9bb92f10089266610d83b306d223dc4788999241224b26cccd9913ad273600d90ca931f1fb4761496da4e6119c25644c399ca31dc7ac895881e7007407a4037878208bc1474033806e195c0198779006e03cc261491f91be435245dc623155d13de86a8d6689872de45b3861d1ed22e5a079c03701e600ca13cc3f7075e11ea079c06b0ef203ca0ffcb3306922c6a0ecc7230ae61f12079cf69203e309201bc025006e03cc9a7415982ea0232079c03700661de40128e5b131e4fac012898f28ca1eaca084037898607fc59e88bb172e1d24019877916ce00dc5e08bad004a2e8c3818d5b15962a2c52180f30bde1e0c31b81591d2a27ec4fc8c43192a24240ec806b0f7e1f048318e7b10ce239c13c8b250c1e328407894bb154a155403b89c90566392a13cc8ad06924da498b894b017e052c2f68081001a0a9a0eccc950f7e07620accb3d0e921994927868f20aa0cec5a9806b1d2a27ec4fc8c43192a2a94a33822f1b7a05620ffc74909862eb40128ba30e0607fc4fd8c4300d62a9413c8d55139a272213cc033004a03cc2618bc103fe27e464a8749175a2e8c38189fb188601ac552827909ee1fac3f694cd037e00d227bc033004a03cc2618bc103fe27e464a8749175a2e8c38189fb188601ac552827911761de45b38e911392057460c915122ee328ca1e85550bb625b419a93fa84f31994927882d06760fd44ad41ff898603cc01b883f10861f2422281ff02ba436c13c44c381e60094019877909862d7c4c793e8898703cc019877909ee130c48f89f9192a18a49c08b9900d61524967905a923f247c261803700661de454a94a8923f130c01b84f701e61a1c48f4cb796223bec589498f8d0e543c821937c923f18bc3638e651f9633e2261c4f70e9222ec261891f13f633444c78826939b26440ad8c02923f22ec27b8037107e210c3e484451d2218a46aa8da31399130e07984c3006522ee9c080f289ef03cc01b80330ef21d2427b88bb2702247c4fd8cd1196d247e54a8b2c91771de42a4c06b1e8113de019877916d22d8407980370e92130c58a938116ba247c4eb89d5192a1efc63187c11d46288c5558d5d14d621b441f88430fca118c44344c391fe09e6927827881e71e0c01b802500661de43a4863701e6290c5458acb175a2e8c5b38bc116f21c0c6ad84f7164a130c4fc883f10861f2474f84451aaa07fa261c4d30e06339464a8c350f7e1f048d382151aba21fc4a08f450a9225641a6886109fa130a27bcbc10e062de427b8b3d0ef22d9c312861d15de2e5c54a834f13f2256464a85f120aa36545a981e7050913de47f877916ce18745cb86c7293103ce01b802500661de43a480f323a213dc77191d129721c0c3c188bb1ab6188c5378aaf144e2cbc58b8e6f1452209a737c3490802275c4ea8c9518ee24243df8c631bc61f0442190311dd223840bc816f06de34de10a95149177288c5358aab165a2d6458a88bb123f337c41348bb93ae275464a87bf18c61f048d3930889ef1de4771877929721de461287030ef2097c3fb87490c6e1b5c48f84f7279e275c4ee89d513c2339464a87bf183a318c438806910da210c45d8c572a26188c557827f162e2d143e0840b075e354c22a8975010e05d496948bb96b211145558a6b14461f048799453168503ce01280330ef23aac07991d08b8b247c4cd40f380661de40798c2483b31f04abe40f38b8a03cc01b802500661de43a4891f09ee076469b8843088a266c3118b2f1df62d120ecc703067608bc0ec89fb1886334483886230d8e2a949528dfd0446) (ReplayFast.packedGroup 6 0x51fc0658107068e209c7ab89d507ea318c5fb8841233a25bc2228e37094e161419990aa900b1b1c3a48c2b16e220144fd8da519a24a4c83a4805973a2e843e78841088a3554a5a83c10d8e106440283ed04fa26641bf4d55908206a422283c114f62aec36b863703ce014409b94b5020e467420c83ed1c6e35542c290aa947300cc51c8ca09aab0ccc0f380510272129c23393c494730114019802521861dec3be8749147235546de88270d8e35bc5788627076a2dec6158b269adf1b1c5de87cf0e9235ba6decbbd1af31f3c7024d55a70235e2615cd55185535e6359803314722ef43e78045004a430c3bd877d0e92399c6de88270c4e2bc46b7c39d164e35bc4fd89fd188637fc03589e319e613e41208d789b9709549654dbd806628e45de8045004a430c3be89dd13aa30746318bf713c633cc27c85951b7a2c9c5678a8f0dae18dc7e880f91b6e0944aa14dbd8d662ef43e78d6e9af30f040f38051027214bc07585b30ba61ffc03b8317006d35be1e08bed167e201463c4a39a70228e26abc9db051d3556273937c98571a1ca14937d100a4eca51cc7b50e060114019802521861dec3be87491cce28e46aa88270c4e0e5457681e700a204e409b80f9020e0e745918c2b107e27ec0358d6e9857041c07c87c90912368ca858d79044a369461589fb2a0535564ea8c6300d620fc92f8843088a1f2417e950318973a446aa93de947300cc73387b50e06011401290c30ef61df43a48a39104e189c1ca8aed03ce0144698813901f2041c1ce8b231aae01ac62589fb1adf369462187ab0e7e2ecc27c82fd0a5e542c6bc85cd044a3aa49b84c4b8d662a1c56386d70c6e210462584450352118420c84a71c6e0ce41998585263250ac9b84d578f6a399c3a4862715da209c1ca805103ce04e41ce8b231a62041c07c8a87147e2b1c38186370f9212243f187e52886068c6d1950b1af207c411288fd185624243df8b3b0f8211b41a784051ade256251cc0331cce1ed45438ac70dae011401290c30ef61df43a4863713ba27543d58c1d18c62fdc5d9806b00d2355c3f1883d14722c8c71b81a71b6f0e746b44d5793aa318c6ab4a398f6a1f243f1883d150e2b1c36b863705fa38dc0ca81a7147235e46cac3a915d935e61e081e700a234c409c81052a1608946158b3b26da47a465182412a6130ae615855b274928e60d38a3918d3189c5764a398782079c0288d310272542c77b8391044a2cec1208a0b857a082a022c033004a430c3a4804518d2282c5d08b9d16961f3c51c8d71874636e251cc7cf171e2e9453d8abb146637f44eb89d5192a318c3de8a391081282e5058ca1a55e2eaa505ca0b177a2d543e78ca1164e492469fc9d518c63452650ca0b173201ac7a64a0b8e921ed45638a3f150e2d445ca8ca116460ebc41389d713ba275466892d7192a1efc60e8c631f4e21b43e08ea300d2282a650c7b50c5a01ac5e88aec98d30114019802518af430c4e3c9c727812a9630f8b7094731eec229956c938f399c9e487b50cb7187c5ca4045a7021b1c01980250cb6011401980252186271c3a48a33157629ec5d28b4b163a4a441d78cd108a23e9a4e3ce670e920094019877b14721b5c42990c30efa097c31b86f70a4a3f445e480f9104e27546318bf7140a271c5aa8db7164d28e633290c329c61c0c36b863713ae27744ea8c95183a318ca898a39177a2b3c3e789e319e62104aa2883e94731ed44168b5108162c8a022c033004a011432dcbab255e2e72022c03310a600943bd80450cb62e845d28b4b166a1f3c50886651471196e0198e67008a214c01290c30ef628e43468c690c4e196a51cc6fb0dee14947e8914f0cb9271e38189dd183a544c4eb8ce518ae1ed4563918d16a1196e98c802500661dec861877d1472196c4fc89c718322a92634c521087a4e124e3cadb15ba4b64576465b8e924c643328c9500d6271c60c865b1bfa2d5260cc22f05fa4a9400e92e51f2e46fc8d14a39a632199401280330ef61df44eb89d5192a318c03589c714722a96244898294730f1411782fd254a0ddc6ca8dcb1f2d271e56d8add19522bc2022c02500661df43bd8853008926660aa80f4900b08bc112931928565582022c06b26220bf40228c190df61974944951d27be06b4210822f26e24eac60d40458d1a1a2498c915d045e0ad48bf9322806b107c233943707d900ce019806b203e271a019c033178601143bc8b6b006a51f22a4c0b701b900d63638034808b00cc5e28035004a1dfc4028b41008a15244cc9348900b00943bf8033161e00d45d38bb10e062f0c3a48045100a271c51c8b29267e0ecc95a882724e627740358c1d154a1b443698e9494732e6ca1a93ae938f00d401994b2900b011401980250efe2f1401a85498d921b2c2ec92c3066e36f46b84045804a00cc5878bc5006a2e9c5e18b570a924de41dc89ed13ae31dc035804517364bec3168af317a22ca4205821b06e2032c282cd791aa501169be94b2806b00d47168033178620145cd80450ef23bc2022c033100a01142828b41133300cc1018b9b178618b48578af2900b011401980351786213c34393bf16d618bc7e58af2808b00cc5e18b7d25fa01140198b7d006a00945e18ca1109e451c3bf404580662df42828b41178a00945d38bb10e062f0c3a48045165210041a489991a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x1143458109175a00cc5dd84f3004a1dec0358c4b0f0620e44f283f524de21945a941098cae00cc03581090ca2196c303861585fa1854570465ba6fa16f43d193d28ca300cc0848657008a1a443458d6f1cba189c30ac61f15c90bf6316862716dd0426022865702122ba417e806b0c0e14963138b7285fb1a2c61541098212011401982fd26aa15546ec42fd804a00cc3bd80450212195c7a7806b05fa312c363951f0cba50cc37c852510090a1e8dc85df0b461e5a084c0330ca2011434a865b18ea0094019877d18220ce4111877b00d60bf434586970cae13cc3a4910d1ade272460286150a4e0a1c30d93852a6e04242ad90aa980b209c1ce8bdfa05a2c6a4e4c2b522fd1946368865129e9196e3a48033008a1a4434588571d1e3b0c3e78657275227546a293908caf00cc32b8bbb0cb641424adc3090412097232dc02500661dec32b8bad0efa01145ef8bfb078e0144279806b0cb6301401980250efa1dec02284f317be2fec32b8bad00d620e432dc2fd17761f3c1e380510d221a546088c750672088c4ad89c9167a041409a8e131946177c29784f917da367c4f14657804a00cc3be877b008a2f7c32b938f17f62e441e380510cb620e4602c41f18ea10cc2aa86612976470c09a465b8d224cf232bc04517be195c32d806b17f630146de860719d936f63488ced8c3e397232dc02500661dec0228bdf0cb631d434a855500d6160c2e394f48cb739bc01280330efa01145ef86910d2a304434b8339044601ac32b802500661df43bd804517be2fec02884f30e920bf430a88271452187c71a461593ba30744f1861509f246e42ef85a10cc64e140ae80928caf00cc0228bdf17f6196c32b8b7697f721340f3908a97bf00cc5ef8ced00662f7c27987491b7a4cd40198ee710ae2fec3a484f317be36f40228ebb09121d246de91fb249227546318df510621a5493787a316713b9e3a4803309e62f7c6de9335004a00cc3bd8bfb0e921df42798bdf1b7a122402880450f462d3c590924913ba275460e8c630c2a37d42e9926f167136f65d58b5116462ecc1d7917a97bf13cc022802500661dec3c18bdf175a2eec5a98bfb07ea36f442b8e959d2a21963e78703164a2a2c5218b3d08960d246fa89fb13f223d4621894b121233cc4f184bd28260f6c05f81f905ea21944738e011b813a569378695106136f634587cf00d6312c9378b3d1bea27ec6218e9497f700cc5fd8857197b20cc0224bfba0f601125efc03317f6215c5ef883100892fee01280330ef62fec6de83f517be13cc02287490c6e01ac625926f26fa3b9c55f8a7f169a2c7c5b99455166e0ebc1a488271eae275c4ea80d918ee24246318df5108632fc65e4ee7a9c6277460e8e9593c613e4a944bfb9b7a2f7c2798045004a00cc3bd874916a22c8c1d7882719a201ac7a78b51189649bc5fd8b3a9cdf20e402246158e921c0c3e7806b0c2936f6022883917bf13cc022802500661dec3be87490d2230443458bdf1d2a109c1728ee7072a209c4ea8c631b7a39ba773cec300a20a3c1208ee713f6310c6688cf3104e2d341d78b1e9dcf36f48738b4d1bea2cda6decdbd1d872e54755c61f16ed3a560199471008939be5f68e679666187c5974dbd8f9241ac3e78fbf0f322cdc1d7829b07ee0d247954bfb88960fdc1a4936697bf00cc022868b10ae2f7a279c033008a00943be8dbd004a00cc3bd84f3177601148288bfb1aaa215a279c045004a00cc3be84f31b7b10bc6de4e05a9d209726dec839078210bca728c109aab1a2c0358d55107135e61e280eb03c623e26aac68b21c2312e2e994c689e7011401280330ef61df427980450066215c5fdd221106113ce3a4868b0d8e1974279911b26fa1484402d0bf1fa113ce345950f087a13cc2de88050d162feca8745bd98d22dda279c4f3100a16f260cc22f00ed20163d18b4f2ac6381c40545bd97562d445d983a322f513ce363868b0cba543c2aa90e118321fbc9ee4045804a00cc9c68805004a13cc5c780450066430c3be874918962c749da8ba517422e743e78a7b157628cc23a825f0e92275c4ee89d5192a37fc63187bd1d4620fc65c86bd233a021c2de88ef2799312e402802509e62e3c02280332186187c5328a3916e130ae7738b9089e70094019877b218601144028c2b09e61d243da8b2725220094019877b218601144028c2b09e61d2462587b51af22eba625c50f0f6a2a3c5678baf17322c9c38187cf0d761af41ce834725fe209c12889d713ba222c60e893713c640f44ac44f3972a2c8c5d58bbd0e9213cc9488bab177a2a1c51f8ac713ae275464a87bf18c601ac3e08ea3107e497c421886d1dd21f2417e844518962cea279ca87147e2b1c35d86bd073a209c4eb89dd13aa32543df8c1d18c61f042794c2b9aaa30ac51c8dbc985730ac6aacb951aaa01ac30f8bd116ed36f63da93249adf2e546aac62d15d930ae3da93c894732f448b792e121c520160228033004a430c3bd877d14722e745d087cf0e92201441f8db913f63694668947f0d8e1d2461593bb133341d45b848058d8e2e945ce8ba10f9e2aec519825f0e92201458e899915ce0ed441389d713ba31dc60e87bd068e39046aa8b710d0e31fc03590109aab1f3c1da83471d0a36bc11088cd0f7639ea4cccb1d14f62aec36b8637078e079c0288139026e) (ReplayFast.packedGroup 6 0x7b60f681870316182a8e5cb5123962d529c0d0430f3938ae7158a0ca6ff3b1459d537d868220529bbcda51ad115362a687929ba7374c41f537395420fc29b8c45116a94db641687b525813e767ce8ba6a6cf0ac41f853559c8601da2abc099012e155c32c5353868e2c7277ecefd17354d0e2288da8a67b13a49374f2b9e562d82977d2ef0f394cd67b58af0a6670d1c76843038606204a6eac3471ba93dae7b58aeca627030423e530b868e0e5c7c8427d8206056c13e8991011d040e04a809702054c26a3a8b349d773aec5b953078f564bf651d8a831586302a893ca3314f62aec6054daf873636ba873cb3321ce2d2272dce5b07e13f7e2ae91270fda3f7a97dc81b10220c1c1a04d9f9082367c6bd423d847a4a42300caeb0f562b9a24cc4990c014bc629a85330afa177a70dce1b16754b961c68ef729ad4b862fa836aa5bf231c11052d9a872360296bc397073e2bd26b4c3971ad136a66d488409f233e4441652d386a62182627c2bd284e1e643f5801902b60fc4627915ca5a308b450552cb846a1ca2962d15d00ee055413152b5a2ba457c1bc823501d601da246c48d00d71cbc0358728a1271d54849431d889a0c742405289868e0e5c94490748207157408152b389f214b2957c83f254f1f247485075868e11441cb9074a54b12c418284aa9da70d3c76952938466432c948c299052a0c0c12e528f86ee08d4a6d528d909e0cdc3f68812a513004c8834d119a222a524d8c017003600644d847cb8f962dd2931c3390462468a930c1dd0df54976274807693b317644ec525b9aba21fc42d88cb01a20dac1b783ab0441493e2249408a2b31ef48ac523f80a253ca0b2c01d02c948d636b8006a43b1dcc90e48838ee6220a216c42d246948963ab93daa4430f1496f52178bc64a3a7e5c7f71f9534f66b68d3c9a0b21246828e311061004e01e8012a27f028c89f4035866600d20b2d26102c9484e0519400a1f300ac87c4f1188ce3c428fac1b52795478e42791f48ddf1bbc8f151fb849648fa8fcc74d00d109961ac8264849b1c3c12645c58dde1712124c751049147ce03a9332932b01d44ca47dd8e161f728eac84f23e535d61a38d74806f0ce401b51bf869252f26c3c3d11b0d46b61ac93d8a27b026490b456b8ad644f28b2c60522c944662639118a3470f1c8d6424d8fa609343a051918fa22f9a8c6c4530fca21128bfc0b32a293d8e2258df51ec650227c1cbb11f061d5c58748cf919e2a428bdc81b1c9e176a8bbc36b1c9623c28a8c8a70295453e6d38ef6a05f32a4036902ea1e7432c1198299052a0ccc12e50e79c4a2c02865c22d0e5142be3ec89cb13f2210282dc44b20b5422e3948727283e07bea82910b0f3d06c60c981b103dd422637890890a6d416e1fd834920b5422629a84c5274d41ee1a790df1c4941d64a58fa6a0b70eb406b8fed9fda3e9a82bc5c3010a0c9a07ac0c5030203d2732c7511cc941462bf881aa09f3c1c8274c27888e309a81dc215187d40b609d9262a03f54cc5df5011977a1f3c5e24ff997421f3c5d34fef812e53ba7f4d4b5174d3f2e24487cb17713ed6116872e9f5f00649f04f978dee16742bb85dc85cb0b8c172837c8caf005c32b4f6982ce01da7accda707213d3622d8b2e9e97482c5944f2b96c61f645b54ee7a68a2e9a75dcb750fb22df274ac2e305ce12b2747c399164939be11882e89cbb242c1ee4e358b52158270dcbab16a238945844dd997522d3c7128b06987f11ec23e82ed032e30fa6ded3f51689360e58e8703163d35565a883f71645351638684d89a4b15ec32e4ceda38e1972665c3f71ead32f66fe8de8887f1e64170843e989706c40dd8136980b10aca724bfb8672129a522ce25175928f63cc82b51ff127265978acd1d8921967e484012449057e210815e900b0d3c4ac465b876628f232bc019003626321c3c743070e24b2279c3c7095d04260a58ccb064d011607593dc806704140214025821200945e1804500d64bf480f8b7c804b00940848ba700662efc022877b09e620147a544f3804a04245d38033177e3d2c084802500662f0c022877b16ae1a2c035937d18962df44cb8b292a5a195c57984f301ae2d041fb940a8caf2efc5ab8bb10d1601ac6258997165249244f0887113aa2fdc4eb8c772a5a4df45be86d7174e292c569810d09e62d041a48f9324a61edc60488b51a4a35d40cc81d482130094019877d0ef601140848ba30cae2e3c32d806b0c3e181c5b8465b8d222a9232bcb9d17421f3c53d8abb0e9218dc36b8657173e196c5738865163a0ed44138db913ba275460e8c631b02301caa28a2090cb1a2c432842f148921965a583bb104e27546318a210712525a32dc6d70f9e29ec55d87490c6e2fec5a5865b163a49241d789dd13aa36e460e8c631b0228842ca81a908a638da32dc0510e92446c5b88e1b1b0213e4345806b132e174c29746578e92355458e865b15ce0ed441389d518c6195c5a58805909a1a2c0358c4b2589195e5ce8ba10f9e195a32dcba1173a355458e87cf17f62d2c92489d518c6195e6fa8b3509e71a2c0358c4b24e104260198109177613cc82846519b062882279c651008a00cc03584f30cae1a44307932926aa1554a5d44f38ca21e0c019810917762eb4279804510ae2d4c65e83f51d29195e32b810915de1944a558b968ca3)) (q (ReplayFast.packedGroup 6 0x13ac14146578032006c00b804700821d247bc94cd0e9a1d643a98faf0cae26c4299853509d617644e9861f13990a0e4e692c3299a1b549f594cd0036006400b898d0e9a011c4b98827197a0e9c1ce83a913023f24141912e92e7006c00c8017008e4e3c35989d518c639cc54a89b912e634344218de9088a46c42739452aa8713e430d55358afa160437e4e878d323a1a082c051078a041c0829535008d54c61fa90eaaa5316041be94510c0a1aa264ccc99104d4c7e0c8931ea9df0644397931f8b02131c98f80768c130f043044eaf801602cc90b8fcf1c5716442a34a0d9d5e2f12061ca0d018638aaa72cc6314e9535e0c29372a97b0fc41f581b71f1d4f0e22283eb1f033e046c394d6a7632e045c587ab17094dde2288b46a6472d543388b44a5d3361c762510981320d02879c24b09fe1f443a24eb38d8e3aca878c82d0ade05b492b509d9a1a11449bb89fa9fdb2d5c5948db51789398e59d8b3513c62cda702cb1b169211446b44de5a9ca01da609c7b71825372e5d8824b0111366e27e84ff17d1315e5cd862d29dd30666cd8b8b1732199c5bd4bf38d9a4a6a4e7c71312b1171e2058fec8667498c92e430f97e601da13bc33f2355010e1e38051297a0a5a01bc043078e014409a8e8b01c2076c01b8277061e186c283910c84ef00dc021929a806f00dc0218051078e04d40778d3104ee3afc3bb877918ad09de0218e8b03b601441e3813501c20c3c84e8051078e010c74581db061e34c4974827705050c3e1128dcb00310a0e01b8051078e010c09a80e101de273c14187770ef243c2141d0f3236109de01086d5004a4a449758c18806f00dc0218051078e04d407080ef25d24c8c2839108806f01441e38043026a038407792e926464424217827700ee08bc01b83391c0909de26d852f0afe20e2021c3c700a209dc3bb8025147204149748333085e4c8c02185071a5a0ddc090822f050601dc25384db061e379429743338b8e4ec4187c107020a09dc01292e902c20f1c0288e6306660c3c1478037044a01dc02184db0aa653c2731d0ab08e6142420c83f1056a0af403b804309b6398a9d8c2770eee4ec2974c3c701d649360f088f89bcb4f0c26585770b3a158a2e3c107020a0f1c0288de50b8e141c29792e92499301e5dd8bad180e2ed2926c3c7249a23e40f09520a49b0f1c07581212a61171e02182251b9642ac284852f0b8e4a2c1bb4de5820e04141e380511bca04840f0924d2156548426d8043044a372a926c099249a008426d825d006e01da6f2ca3904ee1ddc6f281070ef20f1c02888f901d654c426d950b044a372c8558e55218654a4a9bc61f025154a636685d30a5e34e437c5323844a10bc9914277820e09dc1e3805101de03ac09095352a1654a42838532aa6b008411290cb1a42006428491b0aa53542c26d928b00ee0ce4a945531a5162fec03b5529aa4a097414b55258132025419982971572129aa90d28b25ba01da13bc3c700a20de413b8297093623e213bc3c711f20f1c1bd8277044a0de402881e7093e04d4028825d01320c44409861925e138361da834d1c19547e43f8eef12e954762d185af0dfd2ff605a817717f954662f18b8c9e1b102c2288d531f4e3c344f955179b4a3e9a913c72f046a08b4913857b00ed543e348869b16621adc5994e0b88a2382aa81c1230c3553fe27493cca9f7522c5e5c61f179553e60cd8199071953ce3148b64a9df45bc57954eba9562de2a74c60709ce49c21d0c3a115dd296652c88129f5f006c7d754e3829654527fec19702d23ff2a6cc7b10f6621fa4dcc01b002e00644dc54d195f20ef456e54c783aa120227bc8e3128a13da279c1db09e553163b985da9df33be406d50e7a1ce2e42a60c14b03ea0f827ecc7bd1fb24562564c7d31591095e1048256a97b468c102825ca9730e7459154b582960f82a59c2df058152c611994af878a0dda564c2511591510e0a588ab0f461bd255ac76b0eda2bea3b1c7631776510c5d047638ec62ad458553bf8ec22eec5d0876516c91d869df876116cd52ae5b384d317455266a4d861f17222d24a4c8b8ea9372dcc5a28b7129331d346fe54979e362c7a82cc32720b14efe3af93bea92b0144949548b97221d4c5ca54898e52521e1188076a8f72cac7258b12a8f32e443ac8b5ca8ef4f3c5b094758eca2e729dcd3b9166551c69ed8b610ed62eaaa32c3471ead5186256812d0951517e79b8826a89f0cec174544780a204c2a22c051052550564eb9414a74f4d4c9d354438ece2c2276bced7161950f65d28fff161950de5d28cf7175d50ce1e58290a86346b45e48b248e571ddc395542b873a0ea456c5429825614baa05c23105213a2e1e38e8aa8031c9c3978749041a31c66388826a7f70b7425353f5976e1c145d253ed841a1ca29f5c62913614fa6a8c83e0a7c320841ee53dfa79e1d643ad8c8715f54f6e3a9875916c90a6619d822f05314f669da8b26a79f1d343ac8b5ea78f1d4c9e353cd80ee20e41738728a79703bc1bf49eb895627ac25753c78ed62d829e0c22b0e514efe3b58b5e8ec31d845d153bb9d923d5a9dcce2316914ed659f940916a94ece20d832f094d4eae19d88149bd7076c6f553a7974a4b04a7d53a58eca1d9c57d53a1a4e60faa9cbc1cf08f94e56a20842105be0fc2985c40b26154e3e00b801b0081) (q (ReplayFast.packedGroup 6 0x38aa17c60b1fba038a9ddc3972a2d2ff60148bfc98af0d649dd4c1f98ae2f0a048c70301212b263ad8c1e82bb1a6ca1740e98e962b22047c0e9011d05460a8808e82af055c04740df81be023a071c0e3011d0386070808e81ef057404740c5818a023a057c0af011d007e00f80f682c3007c0b0401d803a0582af6cae115c643ac57855eb95fe19c457e4fa59f4a2bc2af4cb730c4e2ba2af3c1c30df157965f088270eb62c22a0ec5cd0a1214b298dc83f263650729b8d3711789578e15d8314abc308b410555df8d6e2e0a981d30316e54a8e25892a30955577622284aa82a7054c04755dba19603941bc45898b121d12aecc1e70df134c60c78e330d2203a416f8d30a5470c1495155d7868e1c0c1cc87511e6957563a8824b11ae23f44cf89f904de25bc12489cd2425574e1028258aba305146055517aa2e44b2ae5c39f068e572aae7c9f91085573604080830fcd572e10d95c89a0334041b455c99f4e102c4e255c781de06ba7d4cb911f522e6aae2cb1308a22ca2ae1c18d05ce0dd421c55c18c0e13b49385269a4d220c2adfc7a517094d0e3e793428caf2c4c57a8b291f7e114432b4f0d868e0eac7864e0392ae380aadec201166d56ee2d6861a8fe32c045c987f1172956e635b8e72a4d7150493555b78d3e31d2adac4472b0956ce57f85e315f93d367a68b7cab63025c04a87f4ab5f2d1c2258b308193032404755ad96820d245945519aa322df29ffc45b27fd345e68b883086070c441814181884a42a41f880c5030234c2ad5c1e7109e12c2ad4c7731c85569e64a8957105a19241fa813b07dd569658387ab160547de8fb8e30ab471f246d051f7886247daad0c72f00d65662ac5c3e32b161932acfce310711401e0759006a2a7454c324559da2a6191aacdc72709c601daaccd5291071489e4da87c699131adc6c64011991220c441980110322489a072c0e5011d565e2178818ab2b03d41bc5593895612c41828342ab2330b4ac7c5811e85563614d879cab17253448655898c5e2daaac3c7eb0fda005a049c097012544be3bc912eab0b0d3c86f8ec4981b30343cc5333a6663432ac0c0ed0322182a4a2c70309a213540168c430bc633cc3e789e31296544c41f81fb13f2255c7e78647017a163c43089450f46151a337c1fb0e961c0c33786730f7243bc39181fb068e435aabfcb651e122da20dbc3f107d606dc238557d830a01da073c0e7011d55ee93983ecaaef107c1f54daf868e36baabacbb116ae2c3c7128b40aae70af41f855618fca11744204f2d8e1a3cb2395c4eb0e55557e26e852c8bc317845e040318d9e00c25eccbd9011d4ab691792acaabb1ca43938235295b13b403b50a381e21a7430546158c2a52b2838d07115de428c5bc5453a8a62e02aabcb5d0d6e2daaaa5c46907d555162348016a99b01dc354833925cd530e1d48af2a8a71d7c5c354338f9a2eea9f5c3c11d724a2c6f2404580e64384022538f8ce22df297ac5d710214bc6939846909594b365be867117194b0e5bc8671171149d657a8ec72383092c66b51b39782374c5e1512fa88a50ca887c2dd068544365d594cb161142ae5a6875b15f141b63148b48922301444884fc9a0da433a7d7ce2f10753e0e0778d18820b141c0824c1f999e307c4e94edf842a00246ee836902ee3b7a7bcc03b007a022217fc83f05fe210a65ac3c719693c1e470885d028e5452759c77717a537a641887271a2f160468b4dbb8ff6120a3e5c7cb16ed35f67c18bbe812702642384091a3821d02047c0930122023c00b4d31884a49d48b44cbd9d7e4bc241acc63125220d2503c6b71df5026e1b6836902ee0b6c04d49d3874e092c8c249cd90da1f8c2ca87449373208440e875b1b5a20f4a3149b18ade19324c6c3af1f4d26063e4879c922317643bc853490cb38c441d4819909a20ea3c7c33f0ef22062374c33f109e33a232bc24b108236a44fd881f0f1d0a0e4208f071d61011e1a48a0680831acc54a4023925a279c6a9401b88a20e5c1a385c6803303b40f18130802f53340208019002e006c02380230cae44343598f791d2e4b0a020c041074637a2020c3950032006c00b804121560e9c4c083a9073a44bc7e481351a6200dc0778c24808f533432b80190036005c023804105061ba44e9861f0c4627344d8910d0ee61de44b986b325ea3de421e8911131a530a374c283299a006c00c8017004a443c7bc86570032006c00b804700821ba44b989b10c5e443489786b325ea2f44303860d1f9248bc34d80cb068e0e748d98f571b7221943e487d9241e26e24b9c5d90a5d1ba67bc86570032006c00b91190dd244bc31789b1221a1de435992f512223adc1258db91bb61f244b946e99ef232f400c801b002e011c02090ab0dd2186a65ed11922de3f2432b80190036005c88686b3197a4bd2141d4cd0cae006400d8017008242ac14189b10c4618a4317910d13a627348978f791b763ebc27686e90c1645bc06580ed1f924f3403b8eb30e520e741a391b305be0b9c7ab83f110c91ba63748d7c9b77181c30692cd0dd248bc372813710360cec19e8dba9f5f006c00c8017136218a44e6910d25ea1b1c31189d30c5e44bc3598657223213c434c916f1f9232f61ce8db9131b1f243ec89738f2e26e2141d4cd0032006c00b8047008214cc29a85d9139a187c88689d31ef2) (ReplayFast.packedGroup 6 0x57e44f0887119e258dc53687f72aa2378416b8c092c4223ac0609638847b00649fc41eb881e19fc64c40a794f2444c536882903d61de405341ebac3e517a053c0a711f600649af86270c024f9c9988cf10606209c3a68a7b157608f41e281eb20ea17d400d423d814e29e48898a6d11f6187c99b85d90c4e1804028853713b2141c27a807500e6209430c8135015608f2412c5070a1201440828135026e03840ee82251a42005a181c01907464d7a053c0a7104a4f9c3a6934515762e7c3ad8f370e9200644148c8510aa29943d9801926be29e488993e719e258dc53693f91aca249c5008c0910e223ac181962d062e3ac4240927b03d50c0e53c911300324d7c53687f705d60cd4181832723563ac41e281ea990b20949f3874d173e3cdc3a4801926be29e48898a6d0bb206bc64290a327f2359450088711a0656c43678815062e0cec240922f2bcd340e00c935f27ce1d345cf8d6513f2325453c911314da17640f48ebd08e2005c3668bf30df23a1c85f8665250e340a75eccf127ce1d3455d9637173e1ecc00c935f268a20949fc8927181223ac6b28a0110e21d6c79b874914da1fdc1758335064e205423d8ebd061a0fd4a5e936e990b1b5c2f78c84a167141caaf41af94f2444c53686d70bde01440d78c8580324b040f58b9f0f664d1455d8a7b26be4f9c9988cf12c6e4fe4b1590751b42249c127951e853316b43fa41af81de0f1414c92a0814f00649af8a79222629b44148827072a587c1dd83af0ef218040f580a700a203bc9258299035e48bc8b74a7980324d7c414850f269e51d46fe8829269e188c47d862f0c0218a499b933f00324d7c67889d519a229e4631807900fe11544c6884303d61b0488d4a79a7ce00649af8829269e4cfc4ea8c632bf2143ca3a933113ba3074b08951313ae3254b1b962100b2103c41686770cfe38dc24c49db88aa4c4a2d5d17910590066414934f00324cdcb1893e714f21d347738a6d1e6e0cfc3a48829267e006499b8a650b56010c8d1803700a20f1c30f8099012a276c9a9829711f62ae48b593410482490c6d4845b26de0fbc54180c701c604d2541c50709ba42ca53cc019266e29e4413861f0c5a23ec3008a392c7d29e6414933f0a1e006499b93e72662275c4ee89d5183a318ca898dc514f22e7c55d8e731af628846c086bd05f621a449c903d07070e0c4ac4a7980324cdc414933f27ce371464a8cf10c5a187c30088fb147207ac7518e792c4516ae532803728fd0066536884f2c7a17648a188290dd2587c41389d518c600640298c850d664cfc41f87c9271220447bf8337004a4ec454188fb245e1c04a6f81e5002e01dc2d58a78990b29b442793e7266220a464295a52c3e3cdc41389dd183a589c88985d92c8255947bf564194da589c88980190c02213cb20862711f5590e3d98e73144243146c047dda6624f9ca898cf12c6e5884b1187dd173d59069179146ac7b444cb13c0192c4d321653680190c023214b1e4e838cee3a0ab1eca6d067e0064300884f10361de43179112990b18bc2ec9112803329b442781e7190a23ec00c8c8b2c7641748898075067a1994a3a963d25ce0fd4945963f193158f6889947514da20a4b0f877f1932204cb1683f5062612b200cca6d109e079cb1e86b3190a23ec414933f2c82587c6dc87c900321c040decf7f245d006642785d70bb217443bf805710260cf419b8077002e06f400c564190524cfc536884f03ce58f4359833f196a4ef49738445037e210c00b89fb1c3233442eb8827251658fe1ce81ea990b079c536884f190a58f63a48f37228632d472c85a306261fd2642d63f0d66079c536884f10521b1c9d8963d267e2a0c4f389d521d6209c1fa8395190a587a541c5e30ce258dc536882918c624a441f884305fe3f3c32387c90342164c3c796212c3e2a0ab1fca6d109e322cb1ec623222558ee917905c994b0d1c6528dd4924f103c4208da1140205d44935639864e120288dd11b27613eee37f880983be213c40485d725e12a0e02c8677193205b43258649097e164c3c2854715063eeab1bc7bf0f622e7ab1ac6cd0d9e005ab19c1dd026d51d69e79474ac6318a4889562f8da61b4400b562d9026393c3fa51438e92450c79b562b96962aec5198a7b27f24eeab14c33d245d44061e1928b01d6440425556278c5e18024e7c351139d589614f8d66ac4358845cf87c125f958863d987ab224d587eb10961f2b49588e3d587c11586302c5d45621961a587e1d3934eac3b213c94584ab09520794b0dc33d00ed5866b0c81b50039586606381b502c1339e19d8ce68bf321b43f185f8aa572c4459e91cf2a55585e10a8722ac2b0e74b09c34712dd58463f18c5891b70d1c1ce841311b63262b07c4511319583636084551085582e0f3884f1969582620590ea9fd72cf41d18b2b167a0e741d48feb162200dc56d5607982a207c6d656038f9e580a39dc81f0e760e3ab02c777252548462ee80970b424842b01c3ab068e11441258da8abe30854af890c6ac031dcc4084e6980d639a441c55ff8f9e3452a86c6912a1957f62cc82f3110d57ee1188e30847746a43d88d5d0476245c42055f98fca57d2605c7bf23f2302aafbc7d72beb114c42055f3869a03441b655f1903a208426155ef834606a4a095087a10e4c5aa8bcd190d3603b47ee92ad2782)))) (q (q (ReplayFast.packedGroup 6 0x1ed4200882d0aea1ef43d28de3121231dc1a491a71fb239ec45388df119a58acacc836b07660884004951b83ea546aacccc95234e10044168909069217dc068895902960684acc5627992a100441685750f7a1e946f1890918ee0d241ac8dcd06de0ed4014817910ce39ec456889b11ce421c2fb80d112b256649f994b588ba117c7f394b4ab334c5c9b495991fcd4b0e64a84010fee20b42ba87bd0f4a378c4848c77069218dc875867725862df45138a6f10ce39ec43f889b11ce0994b0f8dcd06de0ed4843561f992a100441686770aea378c48483492c3e589ab1bce01262d58c65c390eb16ed58ae200834907ba46fc17b8e00ac4f4ae44ac56239bc63254200882d0cee53642ba8de3121210041a495c72c3e2562ae3c7130f66571a5f4ca8b14862fa2b10c7751cb157465218a8b1bc6242498b936905420504ae855c792123cbc3c595c6ac3f18fc77781f5237d571e77083e0a5730b6495c81f6ab4b13b48bd514f8736453c54a55998102052aa76d1190c0d400664a8d531212112c9b4816f0aea0d2400389590dae18fc3424de3959631dc20083491bc6032ca764de3992a378c8008aaeaacf032c1b7820d00d5378e64a8de3159631dc20083492ace17dca765567aace0d24200867118ee566406894ecab330d244ac807b00f2016448495991156238c0a58fe7237d56661a4895900b631dc20088cb03ee0e746e641f78e3607daab3c67115a601ec03c8059121231dc20083490766116c1b5931726d203442fb814b12b222b44728fe6aacb19dc64c555f909a326a70cc337109e079c70c84aea9bf01d403886aea8fb30242b785731b230d9c3014ad18f762b446c8534992da005a7e9cfd3161d4d161d38b0e8aaf471c2ab533782b6305a98fc3ff2a294af64108648a53f009429b4a0d977e2f143da8bc510b22f0c5df8b9b174e500ca9193491d662ec45878a0d19a22f8431683b315e628e45944a0d97a6009450684eb0e5e3acc5e289ed0c0e298435680750af64a7c1169278a53f4cdc6d98236a4f32f44303860d14c2014c04780770a0e4d127eac03301913d7e94f803290b33d7c5b58859178a2d5c5e18bbf17361ed45d3862d0c3e2bcc5be84eb17a63f845e887490cca2ca4a96840b19313d7ea3e8bc290b3216442b8fd525022df26b6c5030b1e16543234859a9be2d045ab885717862efc5cd8b292a5a56b47af8b7d1ada275c63b8d5f10b220cc717950d17862d5c6b689d718ee0fdc1b580cb0c16183498f8e3305c24a1a6b6cbe1176121665dc94df1736215c5949405178654b47af8b7d16822d5c5df92bd04be1c5c6b68b8d17720fdc5258a9317623f2c3a9924924f2275c4ee85eb0bd231dc60e87a926ca00bc42c551f919a088269dc8331bd21cbc41894ef0eee34eaa6fc857178649a49a3546d95fe2c641328b30a66f4cdc5a053f980424a1a9f3c7b12c854ec6173818d00ed45d612487e508a645d29cecb870d6e2e52088c3910222180a9b7c5d309d214da9afc5230261442e39481ef0e4e446427484df0132442c94353458afe14ba936c60b0c0e03b4936534181de32aa99bcde316514c4eaeb899ea577175c95d47f3a6761fca45bc8b703a94b5e0ef92f0a5771a6486752878f321e7c2d4855e9d533aa43f947f18fe22e4293dc0e10191413e8278a069f973f2c5d8524ba0222eba731c9dd13aa30746318a8d17da398a8c8cb9b1dfa2fb28bfc0e5019145e63a68bb0a287026412a918aa237104416c90d0863310bc951837685070eac18c84530fc20a0a889d60d110e245c84d4cab86f608d46558378a10f0374004917ea0eb151c3234ebd8faa1afc6dc4e879c6610d4719823506fa38cc11a86050e5d39b61c48e330d2208d4acc872e9a4319ac9ce4abd80ea2af2681cb150c522c6a671caf5164a2c7c3ad8b1325ae4ea44ea8c631626338c3598d0d1651338e59289dd183a27545fb8ce301f21d6c12595c50716207caa1874299e3550c3a24ce3849657141c84c8593f633449d44657963e2bd4591875716262c7c96b865698ff19dc43f47d38fa64642542c077245e1bdc2be860694f30c4ca364a6d83be005a47dc30317491f768438de2860720a4181934e8c334aec24143039052029c99f41af878a571a053c01926be29e488993e7266229b441480a713ae27744ea8c95183a318c0d78749004a1de42fc93b12b4a583467187dc835f29e48898a6d0c324cdc2ec80a713c221c44ea8c6313ba307400c935f27ce4cc441481af2b4a587c79b83030bf21f7422a80c1108212043e48a18860706bc79b88292c3e29e48898a6d0c324cdc2ec80a713c221c44ee8c1d13ae325400c935f27ce4cc4207882d0cca19dc0ba93b109060c5c40a87c91b721cfc35984f90cb22a1429641af860606ba30cd3e700324d7c05389d518c657e44eb8c952c6e371411e95672c4108f622a8e6c835f4f9c00c935f014e275463195f913ba30744eb89a9266233c4b1b823d0e9a2e7c55d93450f6628847398df508aa06bc6ae9621218a237c2c88601a48e17020d7ca79222629b400c935f2c6e33c49f3823d0e9a2e7c3d98a7b1576029c4ea8c632bf2275c64a8e732ada4cdc2ec86b31052103c8d4882d11f6199433b86f9276231fc0d7943a847b097c9f380a713aa318c4ee8c1d266217e411e93e700324d7c05389d518c6) (ReplayFast.packedGroup 6 0x117c0a54005819a325416c8401105a15d46f1802b1cf6239c43f88cb10ce22b4484834904421eaca8a80bf029602040d096368007000c03f800514ee088462d87ab29c50d96066802b192a1004416857505b2378c43388ad1aba0d94165890906920d6436b884f03ce047495c88b112b23b1c65a8445262e4da40fa80bf0c7e25d40a5807f1e890d9664a8401019a3dd463b834906b22a1c13288d507622e5445e91a711620d94a7b48bd9eea0d6464a8401105a15d406682d90056378c63b834912ea05e4a7b43b19eea099454388d506b23254200882d0aea033416c82cb021a00ac6f1890918ee0d245188ea310ce21fc73d92b91136239c4ac83b10f56421ca7b43b191960b641108009001a22f2165cf7505962eec5438aed04ca23543138a2c8597325420082cb0762001c12f8c7f1c3a316c53b88d49c3b2b8c3168b7e98ff033410680250e5218dc1d88c9508020b2c4168c7f1c3a19e43138ae49c3b28b45704c7f992a0c0c3c18637076210044168575019a0b640158de3121231dc1a485ef073a0dac7b688671cf6226c4739087145b3254200882d0aea033416c802b1bc631dc1a483b51c8218b44ba43b1992a0b2c200882d0aea03340158de306922bbc7608b970c6e3a8c1d892b912b203340158c95080220b42ba82d91bc6219c456890906b20f4423680bf0296400caf7914e87630d6412f8202859703341d88a2d0596083410d8e1c859728b4577839b145a2bbc63b8401069242dc72083b11dd203346f1890908da116c98b81f505962c2c19f8a8b109e083472c86e900aa0a4c8b5819518fe1efc70ec729174531fe015886710fe4ae4456886112b217a40a54a2d8dae31dc64a8401105a04741ce893b9eda22c61a48de3019a00ac64a8401105a15d495c895905b21b5c63b836b0bee25d446a901b14dd04760668c9505b21004416857500563dd46f1890918ee0d2432d845b07664da41b58f6d2272546c2fb811c87631b5c066802b1eea378c63b8c9508020d243a483b1105a15d416c88b10cb6116c1d98f6d104e44e46688a2c916322c452b88d5004a2b8a46ac0cd192a0b64200882d0aea00ac6f1961f18fd22c6313901887633ba4066802b1bc62424200834915162bbc0128b8907622c2c3ba8ba3175a087410a8f2d0e0625643df8eef1dc2238c3d59514876303340128b890e92378c63b84010692086c1d88ba31c8242dc3b98e1d16ce2eb42b980490ae215bc46a84ff0d7e1f8c458893b0a3d2356066802518ee0d24200821b17462e246f183b11c8242dc70e820d0f622ed43979119042e00ac5458211175a3cb443088e3121254540a2885d0ee62d9c0248749109e40c47948be9262e0bac17687e50536005c139879d03be23544018c63108e1acc37f4e1d951600ac70e8f2d17593ba642785d121ea1b5c9618a8b0b0a025c066802b1eea378c64a8401105a15d416c8025171219dc77495d1176a44e4ac3821b102e0cfc58552c38e921614066802b1eea378c64a8401105a15d416c8025258617bc80c8a5715c6588c33b913910fe086cb0f5019819a325416c8401105a15d43a4802b1bc631dc1a483b51c82209c4ba845b20314b0e0668c9505b2100441685750056378c63b8829069257b41da86271c82209c5378b6d1dd2406287ac5d1109e3254200882d0cca20442d786f6823b18fc4ba40cd98ee0d24200836f005237347ba8de312123254416857502f2033438b811d21ea219c89c88ad113652d41da89590f160f6c1f081a101664b0c0a554b59bc63dd464a8401105a15d463b834906de00a4066871702f243d489c811d121252d45e1551b92120d24a5ac95908b61e2c98b50f598ee10046e6839d0692242481990c788b62f0a08ecc77069210041b78c95105a05e433280cb1b9a378c48485f7016e431c167903307c2068431f814b1156226408e50c7816e17dc0bc86650aea032c01488671136047606e83b51fc9033663b834908020dbc64a882d02f200a46e680cd0bee02dc863811d01b9431e64a8401105a15d46f189090692225444d88a710ce1f041679033174e0f8422f863f0295033663b834908020dbc64a882d02f215d40148dcd1bc6256486383b5019a2a2c87a8ba2a18f0d24181878318ee10041b78dcd06b2431ca3fd47f17454b0e87580dca18f3254200882d02f215d40148de312120d243e090c710ce39ec456889b11ce421ca8a86712b313dd66f1890918ee32542008349105a1e943de8575258617bca5a86771eea37341b7802910ce39ec44d88e7023a421a7bad4b51212325420087f70f4a1ef441685751bc619dc0158e7b11ce58ac31f88cd2586199463b834912b207dc12f82651fa63dd2a5ad2c30bde3254200882d0aea1ef46f18c7706b252d4b13802b2a36097c1d982031eda559e36b8974aa3752d4b138c950f6a100441687bd0f4a2424b1f54b5992a1ed4200882d0cca4b0c2f78c7706922e245d195671fc94b0e64a8de32c7a290c3fb8b791fb2237c45391a717864b0c200882d121231dc1a482652a360dbc2fb80d12b322564a5a83dcac7b4b0c64a87f70f6a1ef420087a5105a2424b13963d16fa0994b1fd51b02de46fcb1581f50dea238aa8dc02b192a1ed4200882d0aea1ef43d28de312120d244338e7b257222b446688e712b20884b1580bf2a3558f6b13802b192a)) (q (ReplayFast.packedGroup 6 0x1cdc8968a9e947b09dc222807d00f601e402e805900b63cec51e8aa7187a2aac3ac8ab2987b027c54d807d00f601e402e805900b63acc893874d156724ec65a4a3d80f201ec02d807d00b2017479d8277013e2a6c2338469002e2b4c0528ac7147a2adc36685d123fe2a5c3178c3c947b027c54d833f0c5218b455589b3952e21be1e391aa84ef24ec04f8a9b014601f403d807900ba028402c805b04ee26cc79d8ad3014a2b1c62e892513f612045108aa7158621bc557884110861f24359878f147a2acc55b486f8142028c49d8ad318ba24942408aa70c3e189c55b886f152d31764d9809f15362b4c0528ac70ef224ec05088f519a2209c3a68abb17a62abc30f8627156e2a5c8c18cb110de2b3c54f8aa7081636d42fe85aa814b24ec05180a518b926ce5558cc913652ace6468ab299932aac49d807d00f601e402e805900b62b4c3178a971e761d644378aa7196b37f4664955090df24ec04f8a9b2c16336c56342779276027c54d80a300fa01ec03c805d00b2029402d8ad308a22a9c65a8277155618a43178ab7152e582c79d8ac727b61f3c4374cb595a61144553893b013e2a6c051807d00f601e402e8059014a016c557861f0c4e2adc54b960b1e762b1c62ec7cf0ea621be62e8be084ef2b4c2288aa71276027c54d807d00f601e402e805900b63acc8938277159e352c5638bdb0ebe27746ff886f1e7509de02d805d00f201ec03e8059013e2a6c759912715a611445538cb5156e18b454b83c70f6a09dc5634cb580b6017403c807b00fa016404f8a9b1d66449c5698451154e1ed465a4ddf82a201da6b1d2a101da4ab265ac6e9158d322e4278e4e987b1ba45554a31843e1c8a49dcc3d12760e7454f493b946224ea63fc6651bbe368200cc84f067e27546318841088a3364b0e81df2b0e006463cc7751a85316e0778d85045e4a82518ca31187b0e8c5534a31872a027c54d8a31155618bc3118a97155e0e7454f88b122de428c34c95209463027c54d839d07522a7c01b8a96945b47dc89d4a158d663baa437c0a3014a1f3c3ff409f95960e9c03c807b00b601f402c805d1e762b2c3ad886f00f201ec02d807d00b2017479d80a3013e2b2c3ad954693d71adc92f49b38c522ada4bbc4dd0c0d22c6311862f116124ee55b861f0c5a2abc51c8a9691ab0ecc856448d8e521234965872703de442c2bc941f1c66265a246c48d187922f61708e3091632abc0778a968f8741fc1924685978a4f94a1b465ba75e2e6a1f0c00507663eda1d8c08f0c150d96825824519ea165c28141a183be1bccac39388823b0f0cad540cd878231e203fc07f0cee19d473d407f905a103c3df8e7a80d701dc9178cd4800b10041a4835918ee24246f180cd0056000c5e18a93000a2c3c7e982030cb608441b58ba7019601fc0358d631f2605ac0678af316fa0f748df901d03ce402417b8a1516d6015c5c68131176203e47968dcb0496116443089011b36238c60e8fe70e8501ae03f8c7708020d24001800517862c3c32d8ba7019a08447ad835904063dd45df8a93005608346f1895700d6047443f8eef12b2571c89c411d8c6e213c7e9836b01960d6433a87b10ade2ee408e8b7d2a323eb432386b30c46322c5b5411da0122dac02b872f09ca18bc57981e7026200cc08392a10566561c19e92ef2712167488c406b98ee000c0028bc3161e196c5d380cd041a01ac5c6407f86b2000c5e1800504061b5c63b840106923f4c1b580cd161e08447ad865b152600ac7ba8de3192a2d5c416857502f2219c89c89772c460684342871124b500160018bc306b2097c03f8005023a54b4458400580fe097c00180cd0056378c4848c9508020d245cd8c5b105a0b642ba8867257222b44ac80bf000a00240fa93e8823b000c5e1835927e63dd40018bbf019a083408e8c7b174d04760018401019a08347ba8bbf18ee0d241b583650166032c427833f00fe378c10e82150762047457981e7078e582c7278291157206ec099411d80063dd45df811d17850d9620083491eea000c5df890907ba11141b243b1952600ac012877507622e321b2d60b06c90ec65d38bb11e5a3f021b2cbc305972bcc08ec6e92b1101fe0018bc318ee32542008359105a4fcc7b64003859601fc64a8401000620b463b8359246a3b24003811d12750b2e64a8401000620b463b825f059646b47b642cb992a000c200882d0aea033416c802b1bc624241a48867257222b44ac80bf08be112c53388d5000a0024a6040bf992a100441680cd12124c5c9b481f50c7e001203fcc95000610044168575019a0b640158f751bc624241a48a8b16a6112c98b936903ea05bc73d88671aba26cc4bb807f12b218fc7a2800504be400203fc2d90e361e2c3e140039eea000c54582cb019a00ac6f18909192a100441682d90aea01fc22d931703ea02fc12f821b22721e2c0d0c0cd00563254200882d0aea0b646f18d5d06920d64b11895904063d14ab340bf992a10044168575019a0b640158de310fe2a2c1a492b92c3e00144ac407f9eea2eec4848c77080220a41a4835907a2059c33f816f1eda2e5c1ee8395109e079c22289ea800731dc64a8401105a000c1ce8f6c80073254200882d0aea033416c802b1bc624241a4886710fe39ec45688cb11ce0d94003825f2572256400188d5000a00240fa83db07c2) (q (ReplayFast.packedGroup 6 0xe4601b8b0f006e0f0c51c8afd0c3e2c0401f8b09007a2c341c8868926324a2c3da8b03046a0dda1c8c03714722bf430f8b01007a2c341e1803f16122bfca6f83911dae2c0c1bb837929b608b42c0857b29e203821c8c66507ea4a2c20c90eb0af62bdc4f3834f08b6351c631890714820f6c3e4958d160d0c661fa841921d6344457b403f8bb247fc70c9634807b079c01b83c3109a28b418c403b8f922fb201cca7f15162a4c01e803b00722a1c54d8a8f134a0e741d183a70752240c52f8a6714b6295c8f4803714c629aca1a862314dd00e601c8a57075200fc52d875b153d00fe1d48a7314f62a7c3ac8a6b0eea2f4c3138a6e807300e453b803f073a0e8c1d38a5f14ce296c01b8aa6807f00f401f8cd714f6187c3148a6f1bf629aa01cc8bb007a00ec49f80390e921d643ad874d14d6296c53d805115562abc1c88da513f647244084aaf888a1144b058a6695570e541ce960514bd00e645d803d007600e448089dd23d2298c4138395073a0e8c1d38a5f14ce296c20c8d26807322ec01e8039007e329c60e8cf50e8a29ec3e4881710220c5c3ba8a5b074e09ca49fc8bb007a00e401f85b30bae17645358759155e329c49f8c1d1556147c67a8623099a29ec5378bd1245e1cbc52f9361041a0e741388a5a955f00f401d890113ba47a45318dfd104e299c1ce83a703ce49cc52f8cc714b52aae3ac8039007e24fc28f8623099a181c5374aa38bb2580254bc6cf24c129ce01f803d19ad22ee01e803b151629cc52f8aa3155e22ec53d8a9315362a5c4d28903074e296c4ce91e914c522ee5518a7314be2a2c5558aaf1546213445d4aaf954629cc52f8a8b150e213c555ca770c3e18b45378a3914ad2a9e3148a6a9547299c545803d007e2a8c1d18cd69547299c54583a314f62a2c5398a5f15461d243ad8c8714b52a8e5458a9f807a00ec41389dd13aa30745fb923d2a2529ce5498a8b073a29ca54dc03d007e1d4c9cd4a7394e6299c54b8a87109e29dc54d89d517ee3de254dc03f007a2a2c66b8a7b104e187c314874914de2f4c5354a9795162a3e01e803f0ea61f3c81b8be094e729cc53b803f007a2a2c1d78cd714f63de447e890318ee27846fe92490e922a1c4248729151e08348b84a73807e00f454583af19ae29ec23a86d710aa3de41a388fd1b4a31dc4fd8a750c3e29cc53786911cd124ee3cc82bd087d22ee3da8a8e89b331ac1188e3289a70164335882d0c8e192416d856f02da44e225bc35125a50d1625b892f12860d12052c0590d7e1b0441389d7192a43ac16d86710bc6255c4b1888b17ce24c44a180a500c205dc0b686030c9a188c25b83458a8e1eac26c40a580b222a42f1895712c651f2050cb2f167e43ac598409f8e921c9c5e3407d857a0ad40ab814d00f7154c03b4079812a06da02ec84b18822c9403d807900ba20ca03dc84b18822e8c41888331bd231d43ba857b2b1d01e64258b671066212c64d8b7909a62eb43818c41164a107c59e8e2d06922e242f1807b00f20cfc4968b0b1326347203dcc751096326c5bc85d7284901e602c841f167a31d47168b891096326c5bc85e318822c941a4856707ea2eb43a784d30e061e0c5218a8b1bda2f0c3e48ed9125a208c4cf8993121e584439f87410e4613f40f9821d1dc23c1c81883dc80bb31d442585d5243a2e8c02e8b0b0ef2451202ec21b1a92212c64d8b791c5a2e242f1841f167a0d241fa892d11e20e641b4405ba3da1e5a02ccacb00b6017403c807b00fa016404f912701421d3455f40a1868a2b1c49d882715a6278443880a1154e27545fb80a511761fe456748bb80b6017403c807b00fa016404f912711764c1a052c0a5048224ec54b48bb9276209c4ea8bf7014a090445d8a979546461456948bb80b6017403c807b00fa016404f9127127602941208f3b25fe1f24748911104b90d1649d882713ba307455f805b00ba01e403d807d00b2027c89380a5048233cc569409f927601f403d807900ba016402d809f158e3cec3a98be113ba37fc84b87cf15a5027e56988bb154e027c54d8775068a321c54f48bb95a622ec04f8a9b0eea213c04f8a9b067e0294120893b1cb2393c40d87c922d62024551834f28b928f663a8cc2868b029412080a108a20d1449249d9867e1e3c4d9c311008522ee55b809f15361dd430f8aaf0c522f4c55548b189d62982437cc75106509dea05963a81471a6484c40a19276028c0508451090102fe19f886e814b2b4c13b8aa300f201ec02d807d00b2017479d893b08b602945539551156624944908da518c6388c39b8bec814b09dc551807900f6016c03e805900ba3cec4588aab017e2abc0528ac7013e2a6c19f8627136502fe04f8a9b08b602945638779069e24ec03e807b00f2017402c805b1d66449c3a687031566209c55389d713aa0cfc6a5895918c62b3c05f8bed153e1f2472693ea916301e403d805b00fa016402e8f3b0eb22b4c22d88bb11622acc55348b193b22a7c22d87591276027c54d93eb104e27546318bed14421f2456187970af222c430649d988b60294563875912762acc4138aa713ae378c5678d4b117509de13b84451276027c54d807d00f601e402e805900b628f4557861f0c46189c55b8aab152e3cec56980a5158e1de42ec89d90c2647fc553955115662494490874d1b4a318c55d88411962) (ReplayFast.packedGroup 6 0x31c00e83f102be0adc27c8a7a82bf043454782b709f2186c09191b10efa51242ab40c7821a041caa585a70c35022e01d83c302be203404581db0daa3afc09583788117203401d83c3011604cc075837700ee0b8c16f8229094e2a2c0df8161138e1b52045c80d0a4e00ec0af831514721a9c01b83c3020e1b5475f85a1024614b41bf8a5b00ee022c0c990cb09be031a52dc3c306fe00ec03882e305be586425389c787e24d62406c527062a00ec0af8a39063200dc1e18a7b0c36041c1bc837729b603ac091820d05be08d417196190a663cdc25383f1099a10f4413847324b2275c998933f19ca1c8c984452782be0c5418c8037078613e428385090a4e078403b837914b60dda293c3c3021a2a2c86582b70a4e041c00b84670956129c19b88508a4f04cc0758a86865f432c26f8a8a8117022c11c415f865e078403b8749062a0c6401b83c3104e2754631815f141a214429386b3108611141bb82e30951149e53d8521253a1df20afc1db00760c6401b83c3021a1dcc19e815f0952149c36a801714f6119c2d3c4f9056d149e28493bd14f5057e19e8773063228e43a4882713aa318c4ee8c1d13ae00ec0ed80370786043424a880102be29ec35986d50b4e0ddc16f879d2662149c1f591668a4f0d3c54a951912b1057e400877309f2142415b801702be0ab45f8432f8786203428385090a4e2a2c09b8139020e03ac00b8077065e08a4a4184a6901b1d2401d831514720c6401b83c3104e27744ea8c1d18c62fdc406861b01f20de41bb94db01d60b7c11a82e32c321df425384b107e21114400838d0f320d3c8b3480d87861acc2efc2cd0aae111442193468aaf12ac40684a6859b283442895dd108500ee01283c300760b349458315094a2a5c2ef8a8b0aae005c52f8a39063200dc4e386b314ee0cdc253844506262a4c54dd29500ed2a4e03891c71b46375c3308e0f253a3cdc413938313a9271e54b928b07860de4a6d93c519d9155e51c86d10aae536a2efc31500760b3494584a5152e28e418c80370786043401081f1219613d429689c7151e2a4c2ef4a97820e1b4c30d4a938b46395a2efcc030bbd2a3e79b882713aa2fdc63189dd183a275c8b38127267d271e99b8a5f2c5e005c2e791ba894b0c6401b83c3021a13e428380251516432c15b9337138d0b3601d8315063200dc1e1810d00ea0b344288a772b26106425284f90a0e0adc545802521952a2e0708a7f806604ca252c0730c364e148e18d24859b01d41e180250baa0b3420c933714be271cb17852d0b0242c2166c5d5004a0c6401b83c3021a0b3409984a50a5a13e42838f5f056d129603991c30af2160433042cd8baa009408695a9056e13e429685790b0252ea15bc05900723cdc41389d713ba275460e8c6317ee2a3415b834f17da2a5422d812712de16640048ed4856f2cdc59a91c115ed049e02c803912120d3c5f68a9508b63bdc88a896f0b323b5404380bb0172239c4ac846d07c60b347e3403b862a0c6401b83c303c2076c2528025056e049c27c85070a12005c19b8a7f01c2432c79b882713ba275460e8c63151a2a2c2ea8c03102a00ec8b34a8ba5162a1e03b822906ed29fe1e1937b03b6142400b8337004a0f0c2ea8a86824f009415b81db0786049c19b8a7f0baa14d40958a879036127c1bc4a7f83c228e41e1928b0d6201dc1bc812b0a664b2c21e94ba94f7186c0908378856f076c4e382b7024f58bc00b85cf024d0ade20c83c308ce396c1f582ad05760adc962837901ee04ac97549c78832141c284801708ce396c1f582b701ed049e30d8025024e14d2252c3c3062a129451c8025138e0de4721928a94ef58bc359831510a2283451c8319078629dc9db89fb19a253ec4134a7788323c42252ca390256048401284a5197a141c07090cb138d1296012861b2376141c94f80e1219646da18ac319006e0f0c2178a771c5a29ec0ed8d2d025604840128a7f2536186c1bb801709f231047b895d3092a12945508f3707d60c5253fc613197929ee1e18d2d085e0c6441c842f07860ddc01b8f71154238b460882e30452129c070844517fe3cdc41389d518c6202c95f4a77885e287453b4315862a209c3e48e6294ef00dc51c842f078620e4696837701d61aa42bf85810af629dca7a8a7b16022e445ca8b931dfa4d7253dc319006e027ca7a882713ba275460e8c6314f613e428380e1045a2a3492f86b71e7d29ee296877d045a132c0704a778a1214b4297812325361df41168e8901c129ce070837894df0c048874a6b885e20e2533c3db07c605b48014a63888a20f47a484a694bf119c1f58301094d296e11480e086330e9c18c4a578ba61a2437c4a2d83ce0f0c1bb8379046a08b407094db09b6141c2e984cb0af61be21c8d4df2b250c6601b83c314722bf430f8b0103ce00f4586839122762c2418c86c70df21ed42e98b03127f4a2c9474319806e28e457e861f1602079c1c8913b007a0f0c18c86f90ba64a2c76b928f16050c6601b8aff14722bf430f8b01161e00f458686b3063200dc51c8afd0c3e2c0401e8b0d03ce0e4489d8b09161e2bfcad995eb0d661b3c3668017127e0f0c253830706024adc00b893f07d61e7457b85392b3a2a5249fc44506260c2c42189f912ae1e943238b070a721e7245dc1e707861bec54b8c490d9a174c00b928b2549))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x31aa786c03302613c1e601847c9e0b03c494e80769ddf570c3974ee98eb62bea773c4eb1d663d0a65bccb716513b8603292269dbf008411c4edd873a0d1c3f187e513da279c6d28cd118c6209c31696150e6e1ccc35380891296228405d81009daf085c20890ba9dab292c51b87d914753b3e11280cc9d9b457472d4ecb976a0e745904ec997862e9c97f8bb09d8f50cc5da4ec1814a24b2747c7b30f62129273dd04d198d39de327864b14be19b42994e699d8e3a3c5854e63802e2ae418595e09caf08b48604e4d839e07248a884a49c832a843cc4e3990b61a9a71bc5530f2d38b620493969c3b39dc5b94df798722fdcb034c0992e227b44fd86490c8e2a546044ded872e2a7c6d28ad29bc71eec6ebc80d0949366e3df84a49abb184c2524d4f856a353699d81b69a4f27ec40f8e38896f0c5c93984a880ff13b49394039807212da02cc05900fd2fa602c8be89a4b016495c4d1d80b244e2568c05915a1344602c8ece99db00e402c960e99d701649f34a358072016451a4cc98072016488947d3807201643e94cc780b200e49354cbd80b200e4afe4cb580725752605c0590072302a643c0590072572a62ec03900b24eea620c0590072572261ec03900b23c3211dc03900b208ea337c03900b219ba609c059182530de02c8ede984f00e402c8d9a983300e402c8df697fb00e402c8bfc931b016401c898c982300e402c90ee803700e402c801a8b8f00e402c85c698130164878409b80b2026a601c03900b23ff2600c05921ad2ffe02c8fd897e30164a6c4beb8072016492d485f80b2217a5f3c0591e8d2b4e01c805925112b3e01c8059186d2b2e01c805920b52b1e02c9136958700e49094abf80b2309a4d0c03900b2268255dc03921f105fe01c805902fd2ade02c80391c6d2ace02c80392ad9004e02c8012955f016401c8d4e9557016401c92f8954f00e402c8ee0953f016401c8fa68e1300e438449178072016448b4a9b807201647b74a9780b248e243dc059007221ea549c05900724912547c0591fed0b4e02c803905a52a1e02c925694f7016492a4a77807201648e94a63807201647654a5f80723bba52dc05922b1295e01c913e8b1700e42c54a2d80b242f24e3c05920c925d602c90c4923700e47d548bb80723d12445c03919d5221e01c80592061220601c80591ea121fe02c897490d300e482448678072016476a400f8072003a431c03910c5217601c885c90c300e402c8f0e90b700e4430480d8072216a3bec03900b22f9a353c03900b2222a309c0590072221a2efc03900b221a22d3c03900b22202043c03900b2021a2d0c05910cd155e02c8e7a80cb0164032453380b221fa293c0591811129602c8d5c87230164794437f8072016448d4343807201646a6432f80b22faa18cc4192a950c569d28edd160504ae0958ba2859b36cc2bd93f8856f4ef437b412b975a1c0c5d68b3d16a641ec58540a5869e2cf2050d5011761022e3bc852c807b2f0c59e8bad17461c0c769403b978e2eec5d68ba316162f0c3e7824b08b648b2012c3c3007600fc0f38a39006e00f4363802514ae4a2c51684a51fa20de41bb8123254614cc8449510807b0f0c01d803f007a079c51c8319006e022c20c83150142537c3738a2d1e6e1df49c6882713aa318c988933b0686129c22284691082005c3e494c92839028601d803d078600fc045841903ce28e418c8037014a174c1bf80310df2209c35986cd13ae275400b8c6308ce02842538b8d178a54649668a6f2b4d029601d803d078600fc045841907a2079c51c8319006e4ad479b938d1caa209c4ee89d51bfe307463180a12bb216cc09582b71082492c0528cdb1e09029601c8f37147e2c245c38bab1742092405242b79e6e298c41e910d174104ae20c83c31086111454d93fb07d5028635986cf0d9a497c421801705763002045c03b007a0c6401b810d059a4a2c04580a1104e27545fb812b145a4e348e282b7287e3bda18ac03d03ce28e401b83c3072222ea095c6e50dd622ea050c1e7006e0f0c3a48f37219639ac545408b8076079c01b83c301421d2479b832f0115028618c8a39007600f409582cd251600dc1e1882701420c5435995d929be2a6a050c82713ae32540958c992c62028496680c726050b3601d803d03ce28e418c80370786174c09582cd0df21acc1bf882713aa0c546318c99276e4b321bfcf3709d2022a18ac9d713aa255c63193b7161e2e345a08bb12a324b34324834f07a6518a166c319147200ec01e81e70ba604ac03a8037078604343328581011632641fa959324a228b43be92b3056d04ae5de8b3f175e2f14063c45b19b5022e3a48f37219614b42838a8a807728e418c83150076022c1fa812b01164a2c01b831914720c5401d8419018e56a451c94fa818f0fd4063412b983232649e440c798323cdc41389d7192a20b40508b8b16f62ebc5d2834f0bc63b32045c3c306ee022c03a8315006e0f0c063823909d229cc28384cb2b5215dc29783790256214495140c7841a022c51c8315063200dc1e1822d040e031c91986131e6e1acc41389d518c60dfc166877d0bbe1754a1442cd8a6614b409585d505990dfe41389d719ca13342bc879f26624cfc3918ee71b71057e0ed81070265031e1e18379040e08b418a81f10042022c039803b14720c6401b83c3021a) (ReplayFast.packedGroup 6 0xbb40cb80b302114a6e36f929aa54b2db43138ae2a53f23a4193529b97122cc41fb83af253e209c30f862916da2d6c952929b11e14a961a48b8906d6032c80492a397021d345c1529f9662275494dcc631df62e3294ac70f10b54a4e3748b5aa47b2e245c689d518c62fdc1a391152c2a2d1c5c189d7192a469c4ee8c1d194e28ac3118627247a2bfc3ad8ed704962734309887511d2129401387bb20bd48f64ea8c6317122e345fb9615068e445430f8a35088a189c5718b7f03ce188c5ad8b8313ae32548d38c771456097c1e38e5f2c1623e407c8b87019602243dd87b50f7a0db4127923c93b32e2451588270c461d245ad8b830ea62e1c5c68db5168e276405f4db599da23d46d28db50bea2b4a807cb89251e209c3a4900f15fe01441e28b8325261d345c0528f87462e22944cb890c46189c5ad802515c504be1e380df025d49ae303860b09ce039c03b49b18cea26c2930cf910196402292dc60b0c0e03b427693cc99233244522525996f2495e2f189ca88af115ca6849b192e226c2622cc4514bd4956128844d071549464f0887113aa2fdc22794f908f949363fd87d3033711ec0cd84828deb14cc0f986f4a48b2db43418681145634944ac523d8dea14ca91ccb892467189c5b6522b93aa318c2288cbf2bf24344a3192278d4e0d4c90ec8a1020143461dc875b0496209c5fc91a0a0d3103caa04f8d83aa120a7bac3bd1f193c7e4eb8f7510f62c626b9cae316620ea422d834f0e4228d235cc3a3068e275c63b836b13c221c44ea8bf71be236dc689853301621ae2308c3a308a20eac36c8d0c87572804438906884332eb412f835908ea3cdc10c8c772829086612f8f371e3e2e7410d83ab0cca42b430889d7175e33946b98b730c3e2e44424883b07ea434410c4d7390720fd486883711ae61c8a308c3ab215a275c63b8ce50436199451b840b0f820da4868837106960d3439180cb02f23044266861116e53c7e1ac8bab175a1db412f8f2313c221c4332921d1e3e11445d8521d87ea102c41c8baea1730d1c85c5219810e23ba909cc4f2895484693791ed907257ec39451e7a13220628ecc33f25cd474e4ea8bf718c6275c8c28243024d47064279620a37f0d340a451bb93da27ec6a991670cee3a3a7b9cf73003546de56691b188a231728b3d60d214e184a8acc0b10719454615d91f0a29f063c38046cd802e174436691fea28b007c019425984b2096c1888e90a27f218c44d5139805a00a430151378f821292889c0b302d60522887c14b221b22a43be510b94ea2d0a7e4cfc90afa4842884c85b11c5440e3818c8ea1f3055c1f650f5ac1a0bfc3be4feb9fd6075285ec7d7048e36a22c6c58d2179435e3848722a17b184ca4f4feb8b4e22e24aac04d00ca25527ecc703262636b27b6d22f0c210c264068c1284af0c2412b431b863612aa263c4c70e4d3a5e3de85269c8b39144164deb91c21df26e4c0d101b2375a64dc59d27551fce18b88128dab0e8c5a8465f87864f2a2acc559085e557c9ba403b80762cf2143cf61050e4e720c0c42f2abe326c6a58ce1265238cc15a92850302123c6988d2c8ab3557c6a582091501127641c92ab18e90a1e3e795de8413326caaf8287093a38cc3518691105e156410494b68ab30ad48ad920f250e15643f942879936557c32f9329083e38cc3518691212e0ad414380e300660fac24a848f02650a1e26e85071ca618341438f6d2a0614ba32fcdc92abe42f432f8b3d16762cc45a08b330d6e3fac74b8b36893b557c41c860b26520fd406590bd0412080ca954209878e326c36a88390c0e182c24e8c7509c213b42bc80e30f3e07bc104877b05211b561e3865f2abe326c3528e330d46425c417833921ae18140718e531bd6005c36a91b52a0a2fec90c81210c3537ae0838deb037e3f6430d4e538a16394a86bc339078e18340af81631faa1394263879f03de1dec4ad82909b930f4432f955f21ae0f1c0288dc921dd43c60718033026943be41c8cd518e937263519097050e3724306813509ba00ca6e4c0e30a0e372286bd55f0405431607690868cbf1a4432f94d4a17b1d245e390b7aabe1ca439384ed09ca31d4a869287107242c616f8e329b3336644134d73819635ca0b2c6a31c661a44937816526cd425e3518e330d220acc9fc4c71876631c2844c7790baa14da843c3c7249941963e48cf6a0b709744ad87ed0f3106be02883c5006e06bc8b7504980a20f140d7d007035d40de2ab88ee98e31d9c10d8c70a06306b40da81368a0b102c1b890d101961c8c2668504996b32f4240439984360d1c1cc836918ee1f0465a501da71217442eb92d7002d406e03a833d056a4fe49f150198faa1df2800c6131825130e3a884c319693ff691588409fb313247ec4ff78a4e162a7ecc50b29e93f4e3118b5a9fa3063c21b83789c2b385427693ea9f8f0e9460a4fc1997a129240ccc7510313eb663a932c9f5717644084fa7854620327bcc097012a1434010825c9ee306fc8ec4f6f928212927b6d1030da913663bb84d89ebf1ddc26c8fe09ea303bc719882f1e8d3d261258f109e8f0f1496e4f45a3ce032279fc18d10713ca6a4193d49e2b1a8c2738f149b172e5c35986b71b162e222edc0ef078a08cc1bd4569a5f645ec88485da82ff389c2b485870c56149c0bf4f1194ea369c8834f0f8462)) (q (ReplayFast.packedGroup 6 0xc4cb1a44ff9dee1c8407d832e860b0c145c284ff17051a861a3911489ff4a3c5c488270e164a3c01887c917121b5c4ee89d5183a318c9b2873f09fe2e346dc8841093706a417d8ab6860b213c01887c91712006458c8f652b0e2e2c5c68b8303be4a3c3ac88271b72275c35980051f762cc2018c01916322e241828031170e1a845c5849b0de2470457f8e9d170a2e0c3ad8ddf13ae00145988c1b07d625ec3cb4e9d80622e1c37891c115fe2e245c1875b1bbe2e0c0188b870de2470457f8b8913ba30745c68c2f8eb6333a378c6a117160c0c00c8b190d422e2c1828031170e2e043788c2f1bbe275c0028b310936213c1f58fd305760ad42e885d7002e3a7403b4fd39022205c19f877e985f1bc424d8031170e1a845c5928f109e0c1400c8b190bb21e3c57f821b1fa6277465387ab170a30bc80184ad062e09bc1258b82a00700c45c385d9109e07940ef80171efe3a9e75380769fa7006458c88d517111bc60188b8717121d943b38b5b0f1e2bfa24dc6a1171600c45c380191632126c2eb9273166200144eb86f11bbf4a3c4138b888de300c45c3849b0bb22d6c1828b890ede2bfcb0592f889370fd40188b870d422e2c947884f1712204440b87490936326433287008d430c140188b871bbe1bc46ef80310d422e1a6efc031170e213c63a869f0bae425440b46f18bae213c8ea8819101e4652350c84f220100c69778019163228acadf8b8d1fa6275c78f8c9518ee2cc435087bd00611a869478167082620b48d381790f6a2db41b88b81041a1cbc90794ac806356fc350830500322c645158fd313ae275478f8c9518c62fdc5988e910f2e1e6415d86f1006220b41fa897b87da01f615d82b500fa005c2a7913d1bbd00c651587bb094a25ec29386d70cca00c404286c305fd00c63be85850062005a378d61517111a8600c8b1913ca2e2c7e986a10de23f4c94784750f6a2e043d28b850f2e16742bb855f1fba48f45b64fd397124a3c632cbe117051a865c18b8d171227945c5801914563c7c59889dd1bfe16cc18287cf0ea61ffc3d28317170a1e5c3cc8577056a49cc7408076860b2e2400c8b19073a0c12243c84d0d361a84718869f08625332182c44500322c6436b8b89171a121c5c5830518ca2e1c2e885c916620d1c00288fd13f2585488a8a3498cb2e249448b8c860b2e342228b89060a478c5c3449392de28d2182c3052711121e249884d090e20ca437cc6517b5121e4268c75090e1a7c3804493971a11145c480191632124c1a385c9166221bc1fa8c750bae174c5c38b5b0ed63d5c41389d713aa24246318bf708da25bc8418cbf1b6e05ac886900290df21bc5c38cc316da2e242ec8fd290df478c5c445c988ce5512249c84d0b9221ba182cb8d1712124c1828b87251311148f1ccdb1705443e3dd8d5c860b0c1400c8b1917120cfc2e885d9101e2bfc00b8b5b23aa11a43b78b8b07c22cc2249c493060a58d2880d1e31075124e24884930dfd00665c6910f170e4a3c5c4801913f63344413928916da16c457f92d715c618bc94945b1a0162e2200cd10f170e213c2d887c910822fb42228b310832398452e80189cc30cfc1e084a894bb2e248058afe803316c43e48bed166210645c492ef221e2e1c4208445109e4a3c41389dd183a006457f8e6114ba077c57183c3095500661e0801894bb2e24947882713ba30748878b870b621f2441f86b3109e4bac5ad85d914ba3986ac38e60982f333c5c145b1a21e2e1c5c485b1182e047457191010bb24b32880d10f27122e1a730cb83199e2e1260bd28b0bae4e222d8d2fb221e2e1c19f85b100ae0cdc19e8b89251e398441389d5109e1b5c2e885d7002e4a2c03b81df220235cc0a68c16a5f7443c5c383372c6a16c45ad8b8923fe4be63178ae29f571efc29345b1a21e2e1c19f8aff066e0cf45c4928f1cc2209c4ee8c1d109e1764b1a86ff170607940ef8ccf00ee005c5c2854f0a1216c2730d10f170e213c5c487491cc20cfc57f876f1f562d6a730c749221e39845c3510f97062e245c692ef251e2f844ea8c630f6a2e047a9910f16614bbe4f28b8a9ae72cc45fb8c63171235cc1a79114a5d718bc5c452d38d32513430352cd8c5e2d6a947cb8925a64adc966928f16da2e241d48c5b15c5327664e83b0a5bb0dd430552d783ce028c94590e2a51f4adc944928e80331f2400c528fa51e2d1a966cb89259a4b4e1d38afea59b2dfc5c48f5d16fe2e2479892b716fe2e240d792c58c5a2b8a961c7030bf2302a824d04922dd4ade95b8b18a5732dfc7988b88a56f0e745c452b3867e56aa955c44f0ef94a6e1e287772929443e8878ae3286a4a245b6510f971218bc3138b5b16da13ac77fd0a3253a4ab2568c24b15a109a623a83d104d256bc5c6426987ee2e241d7910f13c221c423e834913ae31dc1b5817104d23bfc6f88d5f12120f6ca0481f5032e02cca218c3ea21f09a45c49249170509a65c48b8d07a211d4ad781091bea0fdc1d78efb197e300c134847c98070fdc1a48925124623d4484836b07b6502417c81a3016605ac887426997122e341e884752b5e042465f8df507ee0ebc060929b04d2248c23d82f3146909a61fb834918ee24241b583db2812046c17c8c0282130fdc1a483af13f627e450088f519a224244388d5f06d6209c1ed940908fa37c423d826902e2) (q (ReplayFast.packedGroup 6 0x2b8a166c44b1712209c4eb8909069e0f6a010c02117121cac59882bd183626441fa81831e2e0b3403a84ed13b233f43938b19041a1d2485d472b971a1cac5c589c719f7425c1168cfb132d271e5c6872b1716425c58c8269093a2d1a395cb8317124a3c39589d7104e1d243ac8db48e574a3c5c48b8300322dfc5158c95000a2c64395882713aa318c5fb91231b8a558430989c7170e33744e98afe9fa71f04605472b97062e243a485b10e9a4f7c57f872b170136d65e98b5a9aeb2f4c5c04d7397120e8c1d483a7073a2d1c5718aff163210bc112865e803300647e98b82982f08bcacf403181963d1a00ccb87182e2c645c680311712188c5ad8019168e189c571900f13c221c44ea8bf718c60e8c36b84511a1a2e0cafc8a350182069c24090d123420c5c57f8241078a46aa63cc44707ee0d1c4eb89d518ee24245fb8d611aea388c1b5802f07ba03440cf814b12b222ac2f2885a982f00645a38b8704d22cc460b91831715305e00c8b4717120e8c0188a2b171a36d45c1403180622e324ecd15d09da1cbc1ba860e82bb232411040a7984e1d0a018cb89006200645a384510746478a018c019168e2e1c0188b8b23062cc41348d05163100c65c4803116b631e400c8b4717122db40188b5b07462e1c801922f02ba402c2288de113ba27546318a2b19a2263458c88410f9227642068c1d182e029c305922f01e201dc74885d7011e154c5f18582982f2e1c5158717254203c403b8cdd0ace2bfc60b8d1c93b32e2400c8b4708a20e8c0188b5b0dae28ac4ec8d72a0172e2463c882693b32784aa9901a82bb2e2400c8b4708a20e8c0188b5b0dae28ac598815d069e276441389d7203624248195003a00619941638b8900322d1c22883a300622d6c5b686d71456402c5c0901b104e1d24317860b27823f740718ae2a03737842ba887ea0171d944138de10f7e21fa801c019168e00c45ad8b6d02ba35cc1fa840b1632400c6a780a6a00708d466e92669ae72e241d18c79193105765c48019168e0e8c0188b5b16da1b5c598826907f632a458c8c9913ce1d942d88d731702176c57f403196da00c400c8b47171228ac5c183a31fa62e1c0ae8b8b171a4ddc80189d713aa27846688c9518c621c44c68d6510822c645c287c9201619949178ca9241e2cc2805c019006205745c585d9168e317437c81c308fa0fec7488b30a0072e24413874d0b622e0457f8fe11bf248ba7e9c0191e3e2e327ddd22f12ed3c7e5c48b4707463c3e5f089d518c657fa4bbc97724d537e63bb8f0e814f029c5c44c658e3e310262ec97707611bc693680e280631acc00c8b8d00621bc44ea8c6326ee210a378d28f18c900c6b1a80310de21d242d88aff066a1baa4eccc7917111bae40986eb10291bc69478b8d00321acc9bb83048dcf463c413443193521e4a182cdf9171100c65c6803115fe00645a38b8907721f24359900b1b7100c600c937700621acc3e4884513f633441828b82806300c435987c900324ddc42289fb19a216bc2184487881631741a3927c88632e2400c8b4717061aac3fa83071bfa2e243ac8ce916b50c169478b8917c22e1c3f6963480632e343e486b3171220fc4fd8cd100624a3c41392a3171221245c5928f104e1b9c00c8b4717061d643ad8b5b15fe3f845b6862715c6403c4ec8b1880631f245c48b8d0d6620fc4fd8cd100322d1c3788dfc80332e2400c8b1900621f241828b87090e1acc5c684311e3e21343738b8b251e20fc6dc89fb0eda1daca298cd115fe2d6c7f08b6d0c4e27645714f1f9e3e0c145c48b8d090e1acc01887c92c6a0c1c37884af072a36e278fc30517122e3401884870d661f2400c8b1903ce2b8c1da8db90de32e1c5c487531705121e5c68305090e2e2c5c387bd0f761bc45c1928f060a2e1c5c480310f92006458c847514561d4c66d8be11b7232640d489dd13aa104c6ff8c1d18c6149c25288eb08c2162c30987ff139a092c3e14e9d80ea01cc95646f1890e2e2c00c8305170e1ed45c087a5170a1bc43dd87bd0dae28ac3328e9d0bde21fc7ee81671e2e01d49564f17aa764a1a74ec48717163a74947830518cb2e1c6328b889d3b0c145c387bb0f7a28ac5b68683094a20ac00c8b19251e275c63b8e9d06d617dc5b6801916324a3c63b836b01a20da45158959248a0844406870d17053a7600c83471631297666683ec8de34a3c5c38b8914562cc478f8c64890f21344188b89090e079c571869b2465121e42683050032121c8a6946c890f2e24378869b090e4a92378c84d0df510c618981bf0b5e005a182cb89060a2d6c3748aff20161bc42188b8b060a2d6c37485d9109e006458c8e9d13ae00145988f1714ba48bc19e841b10361dcc80d83029e2f2e2400c8b19060a2d6c3748aff076600c43e48eeb0d6636e45c64e9d9712006458c830516b61ba478b8afe94bb48e457146f18de22e2400c8b19060a2d6c3748aff0766176442780310f922e34aac86f68de30c145ad86e914b910c65c4830516b61764427843118922b8c6a5923288632e241828b5b109e00c434d8e3116da10c419e862715c6079c77586f109590c161828e9c90fb213c43e88189d3b2e245c0876500621f2436b928f171a209c6dc89dd13aa30746318b83108206a43b2870323f217e455b430597120c1463cc759170525ee19f8c788de3) (ReplayFast.packedGroup 6 0x55e5e2860d1b122efc5e191831736055c26e8ef082af2f14579860b02ca183426686a50d4636245df8e170a52460c1e8803309e203240ab8bb1247e503270bc529174e460c6a58bc322de2f4421288bf01de1a4471984cd2a523ab49bc8aa1132a08344eb94bd0126339488c87230f3a385a736c4251cd914a65e19183051b2e6c6fd8ef083db37ec6a591830c16183435186a509ca059401980c902ae07b409981310a520a34a444d8995e62f145e187f71f062ca41a393f31fa62e9c6c48b9b10b2107c776900f819620e430294009b133464a8b869b01961d246c44f83a86a3e0c42c4fd396522f0c3af87170fee2bcc5e283471fa61a6c42c8209257d3f4e5e1860b019636266c48f569ebb214c7e44f1f869e437c054431b863612ba73bcaa70cd339dc334864a9dbb24944fd911d090232fcb068fea9cbb1aec6ad4ddf8092417a103c2072965375e6f582a4923f247c2e04d09a4460402598c89f17ad0e5e1a383971a1a42749998dab13f627e452181fd11ea255c32486470172067c260885b1156444c59881488b4716bc2d186f898271e5c5f1855314c201da221c19108852e3645384a497170d240a2894b1cb92e260e4845508f92e0e014802b06e114ee2a1853b1bad2e063d6853296ff27546318b7f125a1c0c5d8945519192dfe4f0887113aa318c4eb8c770bc6297c2f485eb11da2174431889b16fe2d045ab83f7011a0dac0e881cf01b92dfe35b8c8d107e51543f190f5110e2caa5b6c427056a513a5adce3312ed1bc6378860a968f2a0c0718033288e03240d681ec875f0ebc88b4b3188120daa58cc21b18e20da4182c177182509a630784ed132d0086293917c80332cc45c48021168e09a458c83051716102c5c680190c222dfa598c01916fe2e241348b19060a2e2c0108b47171a354c5988edd17050eae42083ab1b412cc61348b1900422d1c1828b8b08162e245c6801916fe4ddc3088da095ff1e646fd8797204a4bb2571c57317cd16c605d8866860b2e0c5c4801916fe18b40108b47171a09a458c830513aa318c11e85b124562bfa2d8cb8900322dfc0108b47171a2754631823d2bf2371430988e913c221c44eb8c7704d22c641d7825f26ee3c7c1a38d0d1be20c9c6844305971200845a383af00322dfc30f882716da18a42d88b5b15fe3d7c9514269971200645bf8269258902d605a915884d32e2400c8b7f1eba2e2400c8b7f00422d1c5c69377074604341348b3122de2f442c0915d117e2bfc2d88ddf060a1af49158b8284d32e240108b4707463f4c5c58021168e2e2400c8b7f04d22c645c6861f0c5218b45b68b5b15c606bc8b78aff1d0e2e04562d1d3158911e62258a5708f222a429382c92051402e65f834f024e0024433500388960eac36c8efa9fa700845a38b8d089600645bf928f1e630fec7d0884307564152153c2a714cd22fe07793dc801f003c45f4f179176304a6dac8391aeb0fac15a8e32970f0d3442d402180422e0a515c6bd2b9a20fa143d0fb14cd00865c4801916fe3d740108b8b1456352c5c4828700322dfc10492c4970b1d043a2870d0a0528ae5c48287163200845c58d751a962e1c5c2870b171a1f3c3a983d108ea00645bf8a2b068e0e746578be10f4636e466d89d713ba1af435d846118ee30740438e85119a1e9c3d48221013535d65c4801916fe3d745c48b3100422e2c6a58b8d170e031c14392b692ff169c4bf4d738f4e1292166c2d5064900861438b1900322dfc5c4928f00422cc41a480050802187c4eb8b6d1bbe0b34314874d0cca2d6c9308b80804300645c4828716322dfc5158d7316da2e3401082cd13ae27744ea8c95183a318c7518dc51aea2e043e08e79181535d66b98b6d004200645bf8b890c523f845ad42cd80322dfc5c48ddf0c521d345ad8fe1170100863328d7316da00845c3828716322e3400c8b7f1aea39e44fd8cd1059935d600c8b7f171218a45ad82cd00322e245bf8a2b13ae27744ea8c95183a318c751882d1b8a10446fd8c0b170135ce00c903e80432e2400c8b7f1eba00845c4801916fe1ed45c08eb31e6100861e88aff17120a1c58c928f17c227545fb89dd183a275c63b875308ea28ac1a3922504961ed476b838b071e2e145c081a500420dfc7428caf0e1a236c3dd853310b602bc05884e52071276620c837d06f20f0411c49c780fa1e5a395c91717d90a1e00c8b7f17120a1c01292c4850f006495c41658d4a0592010c021088a2e0c5c68287059a275463192a710810b36947801916fe2e2441386290e921d346ba8b5a850f2e34010844517062e24598872b17021d341668b8b050e27ec6688d73104d0a1e5c18021088a2e34598872b17020b345c58019108621041438d4b08d50b365c4874d00322dfc515928f060a209c35e86bb13ae27744ea8c95183a318c8318fd280432e0c00c8b7f171228ac0108b810e9a0b345c5928f104e275c4ee89d5192a30746318b8d1b8a271c58c89d916621f048919063181527665c68e91057a1f2489593771081271e5c4874d251e209c4ea8c6300322dfc6e289dd183a275c64a8a2b0f8200147518b3118161af495742cd859a425c3cf87990b5253b2166cb8d17062e240108b810e9a0a6c10382bd16620acc71982cd168e352c5c38d73018d0b365c68b8904d22c6441c83f5059a0e541dd837b01de)))) (q (q (ReplayFast.packedGroup 6 0x18cc22a80fd03550f7e0e781c91ab90f663a7851519ed0f5e5a98a430cca19b441c83890aae149c1fa8b2511de1df422a81c9171211fc790832686ab3cf45e14343972e2f0c5a98b8117862d4c22583d1172e1adc38b934f176a1ebc3d68705148624244ab926b06861e3432283550cca190441c83f507bd0d0e5e18b5308962e5c35b8a43176a1eb43d7926b108a27ec4d4895712120f4438b934f27461c143c9927d05420a8c332866d1cee19a441c8527096605141ec83d70efa0d0c267858521c22d9c2b28f14a4d7255c48486b70fbe1f843c3878524d619b4293877d028a193c41083e286ab19241aa91de8c8b208432283e2a4fb1e4c32382a30bd239da935c7df0fc21e14325814502823572826c47f05420c9a27dc957121241340a093e0899f1eb43d785330a4e1c141ed83dd0f1a0a841518145154e297c3be84cf09f622ba1a1cbc316a62cf422587af0f5a1c145cb8a43164a0d241a1926b12120f6ca04878724eb18fc8ef526b97862d4c59e8b81172d0d0e2258343170327e45034343869224244ab83db28120d0c15185e9154d0d5659e835517012ad655a8b090ede2d92931c50324c324d449c885d049a177a62cc62909ad1f6e38587db18b10b163ba833b2782204c16292458462513a162c30d058948f64ab89cf139648e61a9853b18fd380e33885e31c0545de393872f0eee27da874caab28c53f7e58d8b250c3e18a47ef5039a856582c7344fed8bc643a4875439f87460e7c5854133878e12c40c681329fb30d248bb44db89b617542964ded8ae21ffa0f1c1e30d1a1be23e1c68b10610cae3e1832a86cb1d441b240018696000263fc8212071271e8868fec8d5f4e9c5d146ad9d22271a31bc6370d591aa631b86ae8cc318dc354401d8c6e00720b0c63702c1158e31b85628abf18dc2af45658c6e15920b1c63702c5006633080188cb3196400c465d8cba006207bc0f70031054e0a980188d1f1a3c00c46938d26006234bc6970031195632a8018829f053c00c46538ca600620aac1550031056e0ad80188d231a4400c45518aa2006234ac69500311b4e36980188d971b2c00c46c98d920062363c6c700311a3634680188d171a2c00c46898d120062343c6870031156e2ad80188da31b4400c455d8aba00622aac555003125163fb8bc68aff15fc63f474b8e96251261cc7511fb10e663da8398986f11446f64365801a0d92412c3c5104900060008c36870f30e41c346a1873a1a8285ec46121793f268b28fc89d5f19c47575237a20250624d3c9a716793d261cf8f48a46701cc95d522ba4ea2c92756d49b16f1004e00991b0951b3ab454652238eea5222134ce8704d13dd63b78f749f5b01d47d64dc9805237221a2c573068901e6aa58078a3ef21348fb43338eee0cca879c75721e530460168c10980300ac600521380ea4e528f8d3c9178147be9bc8bc29a4b00ac6925143812a450a8f1c77724c547861e09520a3ab119c9d951c78e924f7a8e0d325178101f615e807c8dab1b545dd518f8d4633520fbc2d903ed45f62879474a2f345e45e151598b7a2eea8abd479172d44f6a458b969ccf399c59e4bdf97be2c9266fccdf16cd28a65148b78a23350445da4c2398462cf288bd3f3178542468488bb4a22752a459e510daa5a2f0a880d2db172d43ee8ab8bc09d5b3ab45e150df94ca2e8a75aceb516152f365e68b24a16b137c85a5095a0da2d0a331c6630031420e3bc877723b53f7e58b8dfb16293f565dd8b97175a424c5b34c0797762eb45858757180d36ae8e79431167a2e5c5928b53234a0fdc84e8dab13f22804484887128260f6c716847b01720b2461fc1f9187d368e40a8811066e21525e4c0331791328e4138c2b8e9a30aa640c24f1175313e1fb94dc80072a5400189f8934f2cdc66b8b3484fb0894a7e410388ea1fdc5cb8bc116f22f0c33c8bad02062cf42f0905508960fec65485990fca1b7c35e89ed13ce27cc3098da5120e21c447480a5148a11fc8f783da82072de45cb8bad0c2a2f0423a87f7020600645e18a7517861adc2f183d10cf2290c23a878313f627e464a8957105a46a4269864907ea10343df870302760fb4252894b1cb6229c05e8149032a11c2081cb9717822de433c8bc3020645cc41689e718c6269c13e86172b45269e359962f1fbe4abc42182bb01ee47c2081cc4f02063f7c07b80e11fa9040e627827d2426561c8e3810284fb3204748944b134e09f48e3844307d909f6a2589a7238e110c13e4c81a426313c8e389a70cc61554ac1915d04f9269e6d180f684fb328c72d8c81134e005a081c27d02b6040c4d3503f847a0bfc30950398c8e19340d191e0a053093c7428cd70b2e1fa280dc2d72c712e365c681489fa705243254f838a72192a5b6cb6d22dd385e30f8b449b13184c3e0814109490e8694183a116a53616193885b11d914c62e9853099c30d3429d49c7938e1e625e4c0df019126f62ef89bc934f06fc0dd8663134e03225c0ca43167a2ed40a381410a752db65e88581117e3614910915d246d14a65ab8b4d16a22d4c8e58cdb25062f2465d8cb10bb6050a0abcbc51b122efc6a58b5715e62f0c52583a30a522e9c70b8b29068e3bb44eb8c77075e055c0658c7106da37741b58b0f041a0fd42048ce1107200647198b6d17721c144ac8a5f17013bb65e19179104d) (ReplayFast.packedGroup 6 0x2e8c1a38b25218210641e18e57256a29cc0398bd9107213dc14f820697b30d1c592803517460b7c1e192b517b22de45cb8bc11e3256a44a94bd9814a0b7ca1a87f9868e2c9216fc035174602941a38b25083218543fc86651d0e2f0478c8bfd17b20b7c1034bd9806a2e8c0528347164a18543fc8e8717823c645fe945117ba18dc01a8ba3068e2c9430a87f90b023ed45ec42df82760b7a5fec68f0d2601dc11a91f3056251044d6cbdd011d1fe601a81ab1745161e3a4858685bf2e5c5e18f3d0279073e0799198835718547f08a80827b208435b9153107d00d638b934f274604f459e87f9006a0d1c5da87ad0f5e1c5c9a781ab027a00d430b85ef167a2f0c592838905be073c30a90a901960e243328821078a2c2c4d689fb06e728845d641cf872a2cf45928425176a1c141b984f7040e2ff40c2813b0cca2d4c5e18b97039e01dc34a86b722aa29d20e7cb5317862654117847105d6073a5fec185003a08a43b4c69500ed073e1a9835116160614106866510421c5c2f78b97148608e403a86610caa03dc259803910ba14cc2a281cf13f628046cb896510e21da423e8b6717fa180c28384cd09950b7e09e8b3d0e2e4d3c1c48665084a2ed40d580350c2e17bc1bb83791fa213dc10380f505be01dc34a8161003a0382103c3f11cb6081a16fc35306a20de4065837716a620845e18b97148608bc16f8229161606dc07082eb096621742a289fb135b259462186030e3a161e6678bac8a8b08f465f877c89ef02541038078853f058434a40358e2e4d3c0d58bb517864e8c5d68ce1006a2e3430b40358356362c5e18f3d175a04f459e8bb50e2e4e8c9a787af0f5a2e5c14f86bb108e27ec4fc8da5188626a427b922d07260e2c2e087490e9e1d4407c839509f22d9c5858035074250c402881370712401c872861a89ef2f0c5cb86bb0bca179c79e8bad167a2ed4521824b049e2c2c45d885b094a238c33d90d51852163c2c38d810e9200d45a981cf19dd00d6425833f006a58b214fc5e50bce1c1467087af172e290c14f86bd108e27e44d48545049e216c27b4545972e1af442389fb1b4a0654916839307161d3c3a880f901fa0e545b38b0b15de01445c68f02853f33845218a7b287217943d687050b8235ec3a7871f0a0624d449c89431236177c2a2829f185222344d64d8b97862eb438b934f027a2ed49d18705129627ec5108bc3167a1fe49a64ce1972e1adc2f18ef4906f212c41b413d8e2e06ac5da93a3269e1ebc3d6834f027a33845928b9717861adc35d86bd176a1c1479e8b8d1b153996521877d17d2149c10a8fc49b172d4c6fa844b07ee27ec4fc894b1f3224242f38d8b07b533865e18b970d761af435b834f176a1c1452190fd16a6112c5d68f3d144227ec4fc894b1f3224244d485e719c2362e15082a317d133861ed8d6707f23dba627c6d30da2005a5c6c84b171320cc418869518e92aee22d83d116a6313c67c413d976a1e8c3d687af0e2e4d3c9d181ab069e2f0c3828b9714862eb479e93ff08b627ec4fc8a0123be310c4848871027a0d6487e8b5315822aec5c0891b117623ac25283f9039e41341ed4b8185462e0255dc71f1d0a2aea09ec70527fe27e400a890913f63e6462188f508b6477c50087af0f5a290c5928e6516162e2445d8dc9094a0ffc7e2846d1baa0f6c38f813d15de0a849168cf70482309c5b380bf07ad2e2638282a3042a2e06127888c92a718745b3466d8c422bba334c5e30cce252c8ef897108ba117c73d864683571c5c9d1934f16f2352c0d54343a7fe116c4fc91df09f6242479785eb094a3e9c1ed41b98372058a0d5c717269e2de45da87af0f5a06ac34883430c83133c30543d98d220f64267c63d099e181a31ec65927320062267cf0b1c1e3ecc32e43d98d22182a1a1c69110720fd45da8389068649ba1ebcb25286236721a1c69116a62f0c3828717172e290c8c7860716ce410c32c8d8b0da21b4c00b82eb175a39cc3a78a011ab6185ca18887107be11f20d5cb530e2e4d3c5bc8bb517861ebc3d687a3172e290c35b834306aa06ac0428453108a27ec4fc89ff140236944ab898b10e20f5c26783d905d6005c5e186b716a6114c4228b79140221c44fd88f5167a2ed43828aef0b6a0e2421280ad1c660b7c03c44cf972e2f0c35b8b5308a621144fc8957140221c44ff898b13f6369447a8b3d0e0a133c5778b791786024c2da8389084a02b485891688b6b1adc5a98a43164a50c499980011c5a159652f8532899f02145a98b9714860f6608681d11c4e18ac01083a108fa12040b692bd1d350f5e5e186b708a621144fc89a912ae27ec59e8bb51486199433683890b4214cc59288ad0cda1c141eb863d219233844a543d781021e4c14f8a5f0cd246fc4a541ab86aa1c5c9a78b7906862cf45cb8bc30d6e2d4c5da87af0f5a1c1452181ab0a8220fc4fd89f911ea26a43c983d70cca19b441c83890b42155c1fa8b251136239c1528009069607d41b4836f075a03721ebcbb50d6e20fc4fc89570a82020c59e8a430c8e192c1eb85eb039e2e321ebcbb50a821adc41f8cef13f216d44ab89a916ce192c3c9813b0536463c93783f083570d545bc8343167a2e5c5e186b716a61c5c9a78bb50f5e1eb43d18a43175a39cc4fd8a01188621c41eb83df19de0f6401085c3129e254c309895d027e)) (q (ReplayFast.packedGroup 6 0x3e1a0a5c45b08da0f6c0a582a1059e0a8c3d3885b1c9a2a4c0e4c6bb0b7233ba0a5c5e707b60f7415082cf054622ec42d88e9135e22ac19387c708fe01840e4814a872320a433285750cf620c441c885707ea1fdc1ed82cf1dc10bde5e086790bc109b65da8bad19c22de2006cf3d175a0a7c006816f9616185c125816e84d720c4419869524dd00360068b3d16162ed45d6870b1e7a00245bc829f006a2e8c5cb824b048a1114231846104d6323c6ed8d7b0bc6179c2f286bb133e26943be86a717d231dc4d48903128622846b3829b03ea44ac5928e69011236bc080426b806a2e8c0068b3d175a2c2c3ae8b670eae2eec17b829f048a1184231824b08ea00245bc8bb5172e290c1358b2506862f0433c862104da03642098f9084db1ec43d98e8f17e2155c309887911de1aec6e2802706523bd44fd888111b209b21a1cce1171909ae0048b79172e09ac1e1866c84d72cf40048b79006a2e8c5cb826b0cd90bde5858395074a39a4577826bab524ad2122cb0b175a092c79e8bb5144236a44fd8395074a39a46218aef0832333c60385c11cae4ad41bc87490eba13e407084db16cd00365858bb5175a1c2c79e800916f20a7c5cb8a43001a116c125816f048a2f0433c90af1b422fb4aa68da9080a28041358e8f170222ea122cb89109655343ab8bba82df2d4c1cf8da8801b1c2c52185e30d6e199c4a5882323be19a44b8845f08ba0b641678fcf0c8e051c2a18541072222345f44009853e00d45d18bb502de0d0c5e08f190f661ec40048b3d175a3cf400687490eea5534585400d975a2f045cb8dfb0e4e2d9c276800d1616080c3ae955d1d720e54007c45b1c3d00365d68a4319ba488c5928167000a149c4fc8a211b8a221a004c34317823c640b7803517460a7c5cb8bb51e7a10245d68bc10f621ecc0048b0b001e37ec5b34009975a1c2c1e885ef148633743ba8b251a36002469180af01ee09144fd89f9001a252a122c83f14421acc222865d07da1a3c939400d8e161ec43d98c9513523a8c74785a111be17b425f84bd0c01002659287b10f6617bc521899f192a272c75182451d1e002400688c0801f1c2c5e0875d093a307449585ef14860914004800d001d091660e89fd107e1af46e28a21133e26a438583d105ee091425f8792893b1c2c6d642f78e160f44521899f183a32544d489fd107e28846e286b30d7a09143c98d670a72252432c806517fa3a8c592424585ee375a007c70b0bda003c4618947048a412c6ed899f0d7a1aec4d496250ef910265d6870b17822e8c5cb95b913f627e462189cb1e5a17ac2048b0b1bf62d9c3ae8dac88132eb4adc89f9192a2e8c5218cdd0eea2c947518e8f101a07c42048d1b093a13643158aef0e4e038c276860b2afa032226ccba31d662d9a24ed50b0066402453e440980ea01c4911434382de00d45d18b970686107c934883910961994719869102ca2eec76386b724be27ec621840909b208c45b38bdd0b7e18ac6778aef0386038c1e38a7e88132eb45dd8bb5244a2c2a1a1c34302de00d424e8ba286872cf40b78bb5053e2eb45cb86910d6e38cc163866514861c2c3ec8d4b17761e9c6c689f91212255c4d4927d12b21e3422d864482df00d45da829f1b0205bc5d68f3d16a63594500887113fe27e44d48957121227ec6d28aef17822d4c5d18b971486185c2048b3d1c4a2c2c2ed8b2528623d8c8968d691c5a0fdc92a82d71f2a02e4127847b07b61e341a1883110ae1fdc6fd8ee1064e2d9c2b888e9184e184c35d859a86871c2c52186650d22136435b864716ce0d0c4308c270ae2166a204c6170e162f045a98ba3172e290c7369269164a50c442b8e2d05ae30543fb8ee11616159c7c3926f053620e49228e32875b03bc134416f9b022f0401a8ba3021a05bc59283739d0e06aa0b7cb53172e0dcc0b786171a2505be6c08bc1176a00d40b783ad16a62e5c0e88a43081239dc2b886910d6e3cf46774373976a2484631861706e50eb65a983ad172e07443fb885724d22cf422583f70ca22eb20b7cd81178219947a78b53006a0a7c6c0816f164a15d452187f708122d4c59283ad172e07445da8bad0c2e19420b7c57517822d4c5d18b971cda2cf4225928110ae39ec781816f02f64112781c7f714863c0c16d8ee09e072d4c2258a430fee39ec7708ff1059e45826c0c03517460a7c5cb8bb514863c643d987b11b02199433f853311323c0c08681aa9e072d4c2f78bb51746290c5778f03164a2eb43858d6513f6252c2a4801a9b032ed478c8b53006a2e8c14f8d8115de3c0c5928d5313ce318c6b28bac9e0737ec5b38b53176a176c5858bad1e7a1d7430b839f1c3d360678c80351b022e8a73dc10d074136060868dfb15010a7e01a8ba3053e36043fc8a8103563a1c5e08dfb1e3139de1fa840b10722f02204c40708123b823b4c6970ed1362e27586071f6a2984743927900ea18da6c0c615053f36045bc829f006a2e8c0528347164a176c0778e6d17823c646fd88550ad32f4427694410e4a08d42b44d81978600d45d18b970c3a2d9c79e8bad053e207c5da80a50c2e0d1c5108b2513f632c46218b0b1b0236b41258749180e1ca496595a9045a01dc0a88bc89b032eb426f8507216a1c9c58587491b5935cea18929b073d30a629d8bd9914e31fa16fc7a91ae50a7e05282df006a) (q (ReplayFast.packedGroup 6 0x2de45da8a4309b611fc16382db059e38c41ed959712162c9447a8dd489b7002413b82b706aa2cf45e1845b02d22de44278b890bc602942b385750ae6206463a8e31058a2c2c1d28bed13f625946d290210c0513663c38bec88ff178c77086730282111c485897107c61e3432642b784ee0adc00444478bc63e644a587130f161e24553958a8543242c4fd82a084ef029459e816916f22ed45218b53088e09dc592943107ee11fc9d18bbb0e2e1ea43d38bc31d8e29046d489fb11ea3e647c984bf805e2faa23fc27728622c9459e8b53088e2ed423f934f17821c5c002892313f22f045a98a4317862a7c51088f5090d11fe004884908fe1f0a251c6c7068511fe59e8b5304ee2c941fb9431088e02940b48b79176a290c2f1847f175a1c2c92c8ec117163f644a59585133e23c406c890b04a2093c6e083db041a0b643c384a30f5a1c7c6e484a50e7e140430944a398f62e8a24ec2d927fe0a8435f87ad0c264b7a23fc16916f2178c59e8b53176a2c2c5d682c18e1641ea13bc00904ee4d3c68293a285430f741ed814502821e1c15084a5108e1afc3094277967a2ed4160827719ba2c2a1a1c13b0cb90b0659e8b53088e02940b48009176a3c645dd8bc1178629044fc8909175a496434586c710723e8c32e427796a6111c5d68a451b4a27ec5108bc282d311fc0b482770686002416080a5093a08d4116922f1fba0ec224eccdd24ce10842118cfc858311fc1a1827702d20b045d68b5316ce3374585839f0eba092c5d68bb51786185c79e8c2088ff2ed4004834304ee05a46628bc116a62c948b9943117860d1c3d98717148611448d8801b18822a7c0f98da5175a194460a81710442232c5f841698686002478c8bc10d36181c2768997068609dc78c8bc100121a6c5da8bc31776185c52089fb11ea2d4c6d2860709da280443889f912121e9c3d48717164a50c45588d19019620e45928a4307ea49bc23e847b28260dc419181690de909de0048277056f3c644f28bc084ef0d0c0048e9d068609dc00482b70e5e0b9c9d88f6c856f2eb442782b715de4b5c8ec872f164a2c2c734845d868e08340f386070c1a48bc0658e9506da11144788bf718290ade5d68bb50c1a29840658f05164a0d1c1cd8bc30e5e1c9c911820d0e922c2c1b68c3b199d09de1a18009058209dc15b8bc28863079437d42b789da2eb44278b67176a3cf4218831116161d741258ccf134a307448189fd0e52117423f807705d20adc3029417164a39a41a38c1508bf1114a3942b7909e117c0ef81e715de0e948c28b3d055a407400b8803056d11fe0f2869d08bf12b437d84451ab11176427833d101e48bc67e81e50e010c4642791d90eea0cfcb1080552c5a0c44149443189da213c3928431067e5884911962d06263a02218c725041a2eb427684e5109e2ed4585875d0496333c4d288dd0862204cb168313095a12a40f281e72aba0f32218c317067a09bc03b83952bb639a213bcbb500120d0c160827708131c2c5d64277978613b451e8bc125162c949398b3d000a27e44cf88fd109e2d9c54a86b304ee03e430d84f9175a2f3c90d85ad2c422c2a13bcb25109e47a477b8241072a39a41cd8775067e09dc577434386860022160c00905820d0e9a78cc527450b060048dfb1e3241f45e0429f8c422e5a136cdfb0eea0cfcad2872683932f442728bd122de160431b9451030a08b45e4414b86f20df411983ce801300245e1412f8e521c9c4fb8d170b0220bc330818507e100d626f9355001b0784097400980122de414f803517462e5c5da8bad1e7a0034136814b03920bdc5e088551e3219e4160833506860c32160cb9716f23cf45da8bad174609b417b8bc108121dd433c88552c5a0cec16081b706870fd41a1440997460e463ba8d228687185c6d0430d8eea58b44098313061a0faa17bc70b04d6215c3ba8d2305ee1acc6278e73066a27e44d4834307221a5c34a882f00ee08c4156944e872320e400c926f0a7215dc3c9881505360c4c1f943438ca603dc41c84a324dd0bde3ba8d2305ee055407b84c70e4e488c2c0865885ef1dd432e86630d2e1a5426385611c6a326c03b41c9806a2e8c14f8009001a09b40a58bb5175a1c2c79e8b790392107c1a188390d561a5c34a807704624f447d68c4f05360ac417b844507d2288433189f90a7210c217bc0670e521cbc0ad80f70caa1ddc2629421002d072601a8ba3053e0024006826d176a2de45d6814b133a2c9412f8f3d172e2f043858a43039227e45108dc51cf211842ef86130efa252474791a7082603644f689ef11ea3e644a589ab06de246c0fa8d6683931ec43d987a5148632544e591a71d1e2fc429388bb12be07245108dc51cf211843be41c9849e27ec6218e850b8214643b8414b806a2e8c14f8009001a09b479e8bad16f22e5c5da8b3d02962fb44fc8c9503922f0478c867919ba519a0e4c70b17da27e400a890913f6252c7cc8da508b62e5c5218b8910962eec3d487a705ee11b41ed82a1054622ec42d82df152619ec0b481c885ef116c1fa88390d2e1a5403b82311f5a0a6c1f1816d05be229c45d8a67049e47a20a5cb3d08b6097c3858ba3172e290c5a982f717da20a44fd89f914023e644a5890913520054438839102960fd41fb82db07f220e44198b250d2e1a5442b823300ee1fdca278ee10536) (ReplayFast.packedGroup 6 0x36bc07d81f3101909164278bc323b2091216fcb25109e39a41cd8775067e2bbc72785c92c150b761a3884f13ca2f043d982cf1baa2bbc0f386c70df50b3e5e183d1148623dc47889ab18c62fdc423838b0d6607e4204892c83f320742f385e50cb214e43c990d503f2442215bc20704c2003c004934f27461a2c41b4207801e0024103934f23064e8a103c207164a0d1ca1882610c2e2d4c5da8bc3001e05a45bc800914861c5c15b8bc10d16460c73b8bbb1d8e29043d487a71b5227ec47a8f991ac212fa15bcb25068e2d4c52187b30f6245cc54f91b1003623d47cc802f01b22faa103c2610c2e2d4c5da8bc3001e05a45bc800914860a849a78bc1040e1994344868d22ba01dc11a837d06ee2eb479e80cb072a368416e840f10423a3c6408da8840f0024007826105424d3c5e0861716a62ed45e1816916f2290c10386c70cba19645d68f3d144227ec4fc8c43192a46a474788bb03e23a1407b8749098d081e004800f04c20a845e08f19269e0b3c15b80cb06fa466411a82df040d0b3e5da8009001e09841508bc10f663c649a7861717860f440b48b7914860fd48ae85d706620f9c7da8583059e2eb479e8551215e368407b83510d060fcc32e8e8f1982237c17582a487cf185c5e18bb50af2138c00c80f72bc2432c1208749175a3cf46cf4331a2ba175c5e1829b07ce0b3c2bc8018859f2ed42c18bad1e7a14e4385854d14410ade004800f04c20a845e08f19269e185c5da8bc302d22de452182cf0d062fc415b829b175a3cf438590af144200e44fc84b313520cc43c9853900310cc61f4815501ee056c116919901e63a34158918b06ee04b403b85cb0d921be215bc6171786290c1f5807907e2024c73180f7096600e415b42cf8012003c13082a117823c649a782dd059e0fac03c83f10126398c16fc15501ee01dc2a885d709c6160a167c009001e0984150829b04c22f0430b8b53176a2f0c0b48b7914860b3a16ec009001e09841508bc11e324d3c30b8b53176a2f0c0b48b7914860b7411a82e905360b3e5d68f3d0e1642bc5108da106a20d4c4fd89f9081e25944d48e8f0c061e4c4a0880d0a7e15aa150c68b07110986007816916f2002436b8bb51486178c1508bc1059e2d4c19893a317762f0c30b8a4113f6259407f8b2507121994718869f046a51040658603099a1cba07fca41140221c42f189f9139e27ec6d288f50f4e1ea41a391ad156235a44ac8f2f1ac2372416f852706da203445a8d2504c203fc07d94c68663003c1508bc12306002216ec2dd066206da167c00f05422f04004841f22410a860b48b790bc6003c1e88009176a290c1818f190f6619c45e182cf16160a8442785011d1e229c298854303ca2eb4125923d133e35ec2e0875d09f22d9c2ec881b0a5a0cf492e4543976a05a40078b7906063c643d982cf0a02290c74788a7054200245da83d10bc619c45e18b0b0a62213c5218bad0a86092c91e9273133e14ac6bd875d16ce2a8ca8e87f48a63290c2c38bad247a267a280cbc305423cf478c8009109e0b3c585816916f22ed418188290bc6003c0b38bad0e16140403b85d70a62150c3a48773191e2d9c1a38b250c4a1064577852b2c6a47fa2a1c5d7109e206c40883372b62005c2d785ad2a6a14b45b391ff0a83189457745318bae213c0ef81e700a641c43b984e91546206c29883370b5a005a280c167109e01d419e86a90a02079c83885198bb237ba280c84f12da4bc4b16901d002e200c9de86fc85432f0c0b48b79176a003c1e88f3d0541111e4b281710c050a8633885e305422eb2167cbc31e7a0b3a188c775109e0cfc0ef8d4325e10b3e78c83030eea05a45bc86710bc6003c1e88009176a2eb4150884f067e1ba46a1962d24e614ac18881e5290d0a865e187b314862d4c30b8da11082103c4fc8e8f114e48f2007cbb5059e2f043d887b3014a2cf40b48b7914862f0c22d800f0ce2111c4fd82a1080a2fb454a8cbf1d1e1f84360861289b702cc301400f801e2cf45e1845b176a029415bd0af175909de94585d723fd003e004816916f21b1c40e8b3d1786116c1678bc1269e0adc13b80a5176a290c26d8bad1e7a140432c865d0a7204ec007851902ce3a3c45d82a307c645043c94519a3860d52007c5d70af247fc3938aef0e921dd458583a5001d0d561aa861a8a03116c344868d00ee488c19e8b0b0a0230547e383952b562bba280c8fd1202001460e8b250b0e4b2a26dcb3d08b62ed41fa85010276060c1ee890b18861b1c26d8689260256a466e8659283e2c2c2c3872689b701dc91182e709b514063638b3d17822ed432e868903224a2c2208b2505ce00144cf922309b71ca426cc587161513261cd8aee86ab132446242cf84ee002415b884f014a2cf40b48b79176a0b3c5d1905306aa2e2223fc6b30cb90d5686385e3129627ec411890f0f5e1eb4521835507c60f6c0b68145094a1cac5e1435589b22f0a167c82904ee002415b884f0fee029459e816916f22ed4521871717122f0c2f1845b06aa136c57781e7059e11fc2b385750ae620648fb83950a021e2c26cc94b13f61362280c45b0bc6290ca9783e3028e05145f689fb13f225946d28f99139e180c1c6885d16610b3e16382db059e38c41ed887d12121acc8ee44db967a09dc0048bc308b60adc427882917121c5c3fb80a502d2))))) (q (q (q (ReplayFast.packedGroup 6 0x166c35e87bb0f7a34422cdc851172e2d9c5dd81c30dc215365d687cf236620fc1fa89fd096237fc18b90928a87346c69180e314fd0f9e5dd8b67073b1d545d642b7856e0fd4734839d099250c41ca854307ce476c2a68a290c3e188c58d8cdf03ce213472f88f91076063c055454d873a150c1f3865323b50f9e734839d099250c42a6860100ee0f9c86280ed19be18a49508b1a87cf0e741f38e690a86166a1f3c54d0c0201dc1ce82b707ea50c47b2883916361a941f346018a9a0e7415b83f5286218047b28839163638cc1f346019cd20e742a186010b3728a430f86231636337c3bb859a8c030e74734854d1d6613b466f86070c5248bc58d454d9cd20e742a182b707ea1324a1883950672478c1188cdf05d215347658223056a188c514865317ba038c314860103ce2c6a300c4b1094e0c2c23981bb252e21422a6c39d0a8652e43d28b270c46194c51445439cd20e7415b83f5072a1324a18833f2b562c6c1f38e69056e0fd41ca84c928620cfcad5866c88831e5c907855500ed0ade1ce8b290c020adc220866d1f7d110630084c9056e39a41ce8b290882482ca18833f0f920e540f395ab01465604a70807688830adc1ce8fbf16510fa620f83b38d2220e215bc6011cd20e7432982b707662c6c3148cdf1d66476a1d9c2b70c02194c734839d164e1324a18839503ce0fa41d98cdf1fc2476a1d9c395286239a41ce86010ca62c9c26481e707d20adca5c850f088258d42a183b287d32ca4917833907d11106264943103ce1ed48fe947f1ac63f74305807501c60acc2a643e98cca48bc6a38da11622111420d84a687671324a1881e7073a2ca43008653164e0e541d98665245e351c8ea8b10876718041ce8b290ca62c9c28784c92862079c15b94b9072a0ecc03a8d6307d10ece1758099142e01dc2ee82c723aa1be48e78b110d661b1c22d8a951a8e19dc33a89f9094a242446f846d07b63f9c93a42b78c02194c734839d16522c9c2649431072a0cfc33683b32072213c0f395ab088a028c9398da10cca560430386fb088258d41708313056e4e04181466d9cd250c419f839d09922c6c3148cdf0ef202fc04ad0c51506468c0218205012a00cc071923e8ca750c46a586528cd310247244653873a1324a18865319be18a458d81e7109a1a6c30392f31031194e2648e69073a50c47af820924051806734839d099250c41ca8a290c022c9c3118cdf0c3e2c6c0f38e5f11f202ac0c7807310310b362df82cd2125166e26494311cd20e7451483950c46337c0f388f91cbe02ac2dc859b23b518062649431073a0f9c58d81e71cd220a43008a29072a188c66f8e5f11f202ac8ed90830c8b166c2dc460194520e743008fbc86870d0c236460194520ecc3118cde899350ac2648b248b9b1c0c3e78ef283270554ab9819301be157400c45b980a23a2c2dc8139002e02ac0c695248b73041c74545ad80a21ddc29b45a990d21b8a2a1c0710a85166e02887770b9a23e475f8e708b0f01dc0aa865c8ad705a42b0c55b0d9219622a6c6f90bba16742d1879c8a8703b4950453f8836107495645158a2a1d12298c84d25ce0ce4432452d8d7a1aec41e87ff05aa41fc90c832a8a03155432c44d98c3a28a2263c60703ce213497944bf818221a2219c43326a9117e08381db189640c436981c0815702ac8a24409817e1de419f89b287d31ed4a3f43e78c3e28a21d9d42b1cd250c481c8eeb12223dc405f400d80a2137c006833287371d5c3a98b0a866b1a4499443118d0e3f82186c35907663fd216fcfcb177d0b762e483ec859f023c85195e105564ab215bc775066a204a138c0f70cb9098622a8453156d081e03a80710d5107ce2868bcf17ba183411a8db082d31a243468076823b47dc8f340f3909e25ea007c00902d2003c1308bc3040e0adc4f28bc11e323cf40f9841901e609c416e811c84e31a24346961b0489047657780f3109e0c3408e85d91546206c18380170d9216a432c411d933a2c2c5d6824b176a2d9c3ae9365134a23741988317023903ce4ce8b0b08322f0c5da87490ee60c445d68b67134a092c46e82cf05be01cc03a82dd15de01241d28271041a0df407a80f304c50b7620c884f03ce0f0c16e85c909550cc602483a504e50b7e1678773109e047419e833700ee0c340f282dd002d047620c811d20e10b3e20c884f0d121a3403b833d046a0474a0b871501ea458c80e8e350fea4ef433141f3840e00240078261056e27945e08f19109e2f0c79e8bb5164a0d1c16f81f30d121a349398077067a09143a48775175a2c2c125845f184109164278e4f103617248ca41f3964a09845e182070012003c4f28bc11e7a2ed43d98f1907a205a45bc8a4303e6111412282cf15de375447b8c1d13562eb43858ca50d8e19740fc90bf2a861702188c77509b10c3642786cb23c90b3e42781e705ba0c3400b86cb059e1bf42eb9272861b079c4278337213225b216ec5d10d921bf2122c261178607cc2318461088a2c941038009001e0adc4f28bc11e32213c5da8a4307ea104c74786130b0a09140f3852b002e0b3e0ad83ec848b213c12280170622077c1e684aa848b0cdc254830d079907ce004800f040e0adc13089e517823c6416f8b25068e2f0c79e8bb50f6605a45bc8a43059e0b741fa8413108236a474789fb1b4a3e641c6824515de) (ReplayFast.packedGroup 6 0x46cc4f689e70fca252c63185eb0bd239e45f4877d065e085444288e10551159635b87030f7e39742b289ed13f6348473c82ff1ab915963df87c1068e1c0c4a590150aae14cc2b288e714be1f941548215049e223a2b2c6b7107e15944fd44f3867e13cc40a456598861c0c3a787bf12963a142b245438eea150a0edc05d172e2f043e495870fd6117c0ed8107167a172425383f50b3e07040ad866b0d6e46ca2cfcb9717821acc369866b236513ce02e8bc1067e2c94812859f0b9613cc59e845f0f921e5a279c33f0b921e5cac3880709e5167e812917b100e1e5a28fce6928620d8415b84c9081202fc4ad849f8f32003a22fc00523d50d8e3bc91e31bf601dc0f085b886c30adc5e182b7001e0adc22f8bc1099239a428f805128620e541b086b306c6199424f877717a628a433c8671172e064c0f38e5f23ea197224fc2b708be430a1b1c2b708be430c1b0845f0a3e0adc2648e6928621ddc5e98a290eee2f4c8f1871717822eec028850f164a290c1ca8bad0f9e403459e83631082111424f8b9710a21adc2db81e1066601dc2cf85bb8aaa53d22dbc4ab083a1a7a24fc77717a6478c02881e726de191403b4363868e27ec4fc8c43192a1ef48d387bb105a12942998363126624c4298903d103a22ec127874686c31e0c15b845f17822eec28f850f164a0d1c52184c91cd2430c5d687171d661f3c514883f13f627e46218c95000a1ef48d387bb094a168429988df126625ac498849f172e19e48d9836306c214c440e85e51176093c449874705520214281453192ca252c6a28602893f043436b8634892b178c2e6445fa862127c63a8839056e50c426485b7222e28a4361947f2862127c63a82b71cd2132428f8531172e01445dd8b25068e290c1ca86550d2e01dc19c869f175a1aac3e7870308be1af435d8833092a55dc59e8bed13f6310c4a58a7b19e5117e734849f0d2e01dca1883950992147c02883390d861aac7d6820d28fe0adc5d6870317761f3c4a2845f0b7620fc4fd8d97241116eea1882b70b7600f437a8c0d002d0b0e60682c28deb1a5c03b80990585195633081e10ca91b0ea18849f18ea39a4264851f072a478c03b81e1107219560c788f88b770adc59283471d96414c7688d8c893f1954a1885bb099239a428f839500e6463c34f849f10711aae4ad8d568d3f01448de8e8a8cab50c488b82b71cd2132428f8531172e2eec59283470d461a542c08a290bc61adc5d685cd1ca22e8a2ddc8310d4628a434a85e30b0216ec15b94311cd2132428f8531172e445c35b8e51007916ee64f94308a63213429895b71892174c63a451f856e012c28f8b9713ca50c228fc2b70096147c5bc84c9286216de104800e8a3f0adc4a942c3856a456c2e4865505851456816801887fb156c2e4439d9d0a0c94386885a864b3a143a0873f04a2309a177c755028a05040a385270a661f4c742885b0e1a13f439f422394be0ff442d40658f6a2eea025c2b71776445c33682b716ce2eec1ce806504460adc5e08b6717760c943de84c92862445c15b8bc1164a39a41ca804b13f2001459e800f032615ac3388d6316f1012e33284c92862079c15b8bc11cd20e548ce883f10822fb43598463167a012c2d986f88097111428a86d71486043412f847505de012a28ac1e70ace1a049398b7907032fec6b142ef8cee0bba025c85f12ea149c3ff88770efa270c02586bf127a147c2fd887e864b0adc861424da33a20fc2c5884080cb088c15b8b67049a0adc5dd87fd056e2eec88b83250b7616dc5e08b25068e290c1c0883f0f4a46cc4fd89f90822104c6218957175a14cc0328e851e5a252452f907487030adc5dd9117064a16ec2db8b251782290c3608bad070214544cf8c1d192a27f43de8e83233a3fdc4204381870209446d0877d0f7a104c293467b856e003a192c2b7164a2f048068b3d099250c4734839505df064c007424d856e2c945e09117099250c41118b67177639a41ca839d201a2cf40f38a4304be11d40078193049a0bbc4fc89fd192a37fc839882c85df467441f86c10d7e0c92126d00d167a1e943de87bb068e290c23a84450b9221046d0858513f627e44fe84131b4a310c4ab8dff0a6601943ff894910be0bbc1c98bad049a3cb452f885b0a8e02e4326456b8672106c15a8e6e8327079c2a685c90326106c5fd419383ce05a42b5855524e6064c03b456baa0a005c36586588a9b156c8ad856a864b1ef43dd80870efa23bc2938325082639143ff43e791d625f41928081010a1b0a111d117056e2d9c5dd8b25068e1324a188e69072a2e5c2a682230d661af435d8fb107ce1df4230919d13f636946218bad0eaa09441c98653a87e1d121f3c2b717822e5c5dd8a4307ce50c415b8b251782445c5cb8e69099211d41ca854d04463ec45dd8b670b7e290c12f839d0f761ef429384131d4636844f789e71bfe318c29643e78cfe19f474b422397762d9c5cb85bf1782290c2cd86010cca19e433e8b791d2e2eec5b38b970b7e2f0432989f913fa00146ff8b3d07ce088c336c7cf1759088e3da87ff001e2e8c18b8fdd0c0e182c27680ed01c601dc93982228ca7467473c9019107d18062cd86e319de26143eb87d518c61ef473c910e8b373a8c33f8dce8a9b21445cb8b671776070c2cd81750dbe15322cdcb9717822eec521810d08ea)) (q (ReplayFast.packedGroup 6 0x181c06580ad164a2eec5778b531486007c41c83f5031a043c1eb8db12c1a32fc63b84f11246172c71743cb8d3610d421b8d190c0e0f2c41c8fdd09da063403b84cf85c21e7c259cc0d0abd0f2e0658055015a0f2c9df883907ea063470492430ef64a44671834718ad10de056801f0d3610dc68c80cb0c0e13b425983f5031a49bc8e78f81279a1d249d48f5713aa2ca4631880a89671a6c41c4437815a007c34d93bf1a32032c901883907ea519221ac0ad01931a6c68c86c7199a1972056c0ad21c21a8c8b780c883d32e6c2258b3283732efc2258b3a819302b4870918f0191058e796832e81932a0405690e1231e02b40648cc521c21a8c3b88437084a07a468c40c9815a43848c78a81015a438421a8715015a10947c090e10d461dc41fa85a30e264efc303857d257e1e2c40586b314021be443881c308fa3882056c4b309ee02b4077837d250220e434d86911c661a943518857045218343eb84dd006603240dc81630c3606b49af44b390723a1c71987a9015a20e49409097011e12cc74386910d36168c38988570eae437c6158f81104e275c4ea8ce518c62fdc68387d5191a4eba056c5a30e2620a4267810d01de346445f80ad04d22a8410687a70d22183426687f51e6e1f0c4038ba702ae55d45fc8eec900f3cdc9988c8d19fe4e7a3fac44522d23e023d3d16f099f133c13487a70f5238ca3d3c4cf0c15158e3a68ba6899f13dc267826910721a443fa85a30e26158c32d87a713f6334441385cf9856437a2b1c6050d22463c0b28d3124ce023c3bc85072166173c2b184ca8feb09a42d1871310b22f1c24485b90f851e9e3d394911725133e07884f7231e01dc34d8c5d099e1fd466185a309ee41f495f8f81178e321440547f585624d9c03c801c899f1a6c303918f00ee1b1c26793670cb242fc5f98e0e8f8f136442c44f7907238cc27b92811d0e1a8c35286910d36215c3e380ef0fae2f4482181ef01591f5e94282b5242601e404981610abe1caa3eacf8117362b9459993b9172232fc1a784fe89ef20e474386a30d4a38cc348869b0b461c4c3e3810d01de1bd418a8bd109e213dc3ea88271f0227546318c8d1de11f565cd8b49171e2c045628b3289ef510427b92128f8f20e434d8a808f530df411487a88f872e6c5a48fa91c151ea61be822f2a111e9e35b93ee8f1b2ccc77e8df48f174f5c7088efb1f3620fa3c4ca5f0d4d1e1e577862b172d1dc6870842509da1d1e777860e8e83327403b45a38ee21a6c8b787710d36168c41c8435886a10dc03545a3801e1dc434d87470e8234640788839084a43840f4d5c30c0e327482187971d523fbc0f485a28ee31d1c42b92808e8f003c9408b53198a2e5c5e1874701de45bc33286911c6620bc7a88a750d6e2c2c4fd89f91b4a255c3b88a4516791dc615a9213297a04ec7c1879c8e8f185c5e1800f198a2e5c3fb874116a6290c3898aef03a21d1c3488e3314ea1adc16389fb13f228046d2887109022eb43ab80a5007a3c447968e9b1e9217ac1278d848eaf425c940882f1c6623fc9338d312a111d1e1c489971072029459e83f51fe2248c490890918c60f7453a813b0aaa00623a0ce87001e20e467d8c9d21c109a6743899704d220e4039807506ea33f2395d5870f391c56424923289ef13dc0b047138742488433d46f5886a3d1a361d09516a519ee1cf8cbb16a519560f380a28b970fd4937847b08fa159c0e58ace8b731adc6dc45b78e4e1cbc3a4820d1b31147e05a80dc889b113495544f380ee38cc79f860a898f31d426386a3085e13644fd8cd1003e335430384ed277e209a263c6a3098d1366646869109b213cc63a88430d6619642bc860689e732341d944d98d223d3a264c55b0cb10f8e20c837d06f20f049b9436180ee453c1bc430b8d1205a4945833d034212c2148c28f05221de402a42b7a11a023a151c5550f3d076e4848f2f0cea17ac31f853310b60a8c1f1415f8d5a2fba067c59f1d2203da00fc51f1cd250c41b0833f056e13241ca91170cf601745e08bad019e079c959884f2c160fd400f947f02be4e242eb85d124e6076c36386fb29c205a20edcb670e9e1c0c5928b3d000a267cb0888fd088a0d1c521810d03b61364485890d129625343df85e316f20c2c04087e506490c2e2f4810d09e616dc0ca86c1002e0c2c3ce853920864b3c32545b7865e1a9c90e91e889e705146c444d9964a2cf4002899f2c2223f45219413262e051414d83250f3a1f942af86a709662284197810123d1076e2f5814718e5057eb0592b3067e561c3f58a790d9e11a40af861b23fe4c049d88f7910060a4200fd60b109e079c19f87752c42150c9468c8b2b0e29e4b1a815f0c3604cc00f850c819f0adc1ca94311cd213241b0851f0cf62eb402e8bc10f06445c5b3833f164a290c5cb81db09e61d243ba947f0e0639743df8565019e0dbc26c8e790efa1f0429344d98b3e0adca18836100ba2f0428f8b67164a13244fc8005167a3a4401980f70192038c26c459f8aba1e5a27eccf71d0a13e427e880d015e15745f184ca86df11843f282511ff9033e75189e718c6466c75189e718c639e41a3870313da252c47a8d970cfe104c0b38e5d0efa169c2cf870706de30d406785ec8b3f23843c18e0108822cf422d87dc8acb1c0c72e8bc1068e290c33586b7202a159402f84131d06) (q (ReplayFast.packedGroup 6 0x2ce459d8b2d0f9a1dac2dc8691106116d60a2924e89470fdc1a48c7712123cb44ac8d5f06d650241ed85eb028207d43168863113615221e5c34914be2a9c471931f0a650bb627c9064841725fc36241e98c0e1a8c69a41b58b6a06d45d380ad2b5a44345948b4116ae0fdc0648eed13ae31dc1b580cb1786357c10a83af10b21fdca02825f1736292c3058b7f0d2106d62da80c9015a17bc0da8b9703d2007c25141e9879602b40da8b2516a616d459e83f708961a4430580cb03d21acc42189fb11ea0f5a0f4c6910c0e13743058641231e197409d80c50fde529c7b141b58b6a02b40649431036a07a41058b4b19f227ec6688771104d082e05680c90b6a06d40f48715286217bc105876113f627e450088f519a224244388c53104e18b4378834908960fdc6af940904f20dac1ed81f5028e0bb483b889511be20347978e008ec302b406485b5036a07a467c4715a8622c7465b89fb19a24834413420ba8622e3c59987611df507a6a1886b703fe2d245c78b33163607a45c8874d0e06209c4eb890912b2190ca0441b5836a1a4430580ad286216d410589fb11ea3344413871516961dc63a68b4c8e2b02b4a188827019616d42e58df30de32cd43a68b368b97483458e420b8d6633e20dac3cb0d22181c26e860b0b6a19048c780ad2862197409d93c5018a1fbc0da82b31072186c8e78f810f320fd4ae184f90f92082c12089a718662fb22dac0c91052172c1e580ad019216d45d18b97231e49bc38a926909f6215c35b8bad09e620e415a81650eca27ec4fc8a011b4a21c416387030fee2e5c35b8b2516a6290c00f8617068e2ac499992552bae1bc41278b0b0e92297c5a388ed20b22bba3b2c843088a36d238ac00f0b6b1c542da89fb19a218b405680c92862209c3a483cb28be1d946518ae68ecb53a40b28b468b6b16d438a86b70796463c9378c8d088a12646ba94e88ec327ec66888270eaf1d345c8471581920f2c8c7926f0e2649a442b84f3056a483c03c95868e272e3c5c8874d0f851a6e00584bb14c516d61e5869129d113ee348926910ae20e421a926e87970324a9183cb015a1a6c2da801f015a03245cb85ef09471adc5a98b3d08962c941fb8cf90946413c4fd89f9140242746d284fb10e202c428f8f951a111b9e92987c48b6b17bc05680c907961a6ca1886e70b6a473c7c08cf913f627e450088f51b4a334448488710d8618b441391130c521d8418a8b1516be097c1d783f7281209e41b590771d363df419346e7a8621adc51781ff16922e3c5998b1b03d21c541fb882713ae27544f0890918c621c41ee827908fa051c3218a5711163b6234dc3cb0d22182c30390430c7916d65a48b330e2a1b9a1e5c0c910520f2c2e54437aae21df21e5c0ad086e0f2c34d8ba30e2604340648b97164a2d9c5a9926910ae007c30b8a75068e27e42da856724de13cc15a8d490de21d3c5d646f19e6a2894585820d289d16d600f8b53164a29d45008871068e27ec47a8df10bde35242da469b8796032421b80ad28621c4c34d94770de11c565c7876516b91bc693488271b7227543e48c631d22210c3788445105e35d234dc6b72aae1afc3608a2f171e2c6c8be8b91104e0d1c381836f13ae2754512892d0d4e085452f416396362d2470280fb068e11443508ab102c62aba1e5c00f015a0324a18869b0e2a0f2c4fd8cd1104e18a4395d3cf16c10f2e21b869b019202b4a1887150c520f2a38acb8f16ba1d947d48db88e270324540469b819210dc35b8b8f2aae1d943e14437819220a421b85cb978640140ab443781921a4421b86d3189e1a6c2e5800e8d371a4493482bb10ae1cac2eec55524e1172e05680c928621a4421b86b31a06182c065883907ea12644fd88f51b3907a60f48b4889ef34345a444a396a60f5ca7288f0886b155400c80cf819e056cac343cba2162d720c3cccd07e103b69868b14819333140c380c901da0f2c00740ed8d36182c30384dd01c603b48c7807729d20acc3cf8799181a157c363865d1fde4f121e5c69b0c16061c0658434830f331406480ad0d360f2c5a98bc3164a003c0c38b3d0c16181c0768839087238bc17085a31fba1e64606879f0f92157c2518f62830f1a6c936860b0c0e5704071818709e10f2e064869b015a182c30380ed09ee20e41e58e2f08720b842d18fdd0f3e30342af85dd0d8e1be4876865c8b47410c3cf44f78d36182c06580ad003e13dc8e785a316522d5c5b58bbf16821dac66545a381921a6c27b8f81015a182c065801f0b46496c3a48e111015168e8e7801f277e480c9eb88271eae27541fb8d5518c629045a744f78d36032408680ad003e20a4ae08157277e209c4ea8c631016114471044cf8d8e10de823865887971a6c41c926f0de2061e15e92d281931a6c06483cb109217648678701030e182a1e5c0c9015a1a6c21b8b530c2e2f0c5778bbb164a34641e58b3d07ee043c7a98bac886f0324056801f0d3634647f080cb0796473c26789fb086e2ca45ab8ba7168245e466544cf99a22f1c9d44437a39e007c9ab8bc71f7e41ac7ab83f7166e57fc59d4435815a3f848c7801f257e480c93891cf1f024f5c40589fb11ea33441b583f71aaa2f6c5a544278c160f2e41c818d084e38245ad40c9998a1a6c05683cb0c2e2f0c68c80c90c0e10d47ee84ed001e20e426784f2886b) (ReplayFast.packedGroup 6 0x24402281b916ae2d2ca1880ad168a0e5465d8b4d20d61a8c07487030bc62cac772935683730e8c02241638d7e163c32340e9884a058a022c04516962d5c0568b4501222f1c41389d518c6277460e89d7037203a45f68b2b03da178c4208b4d0e060e0c67940e9808a41ac5ab404581d207fc5a08ba7015a2df45e3882713aa2fdc4ee8c1d13ae0d3c05480f9008a2ec43818cf709f2186c90286c6808b02445e380ad104e27545fb80e903fe2d0471180a9174e2df40dc8bb12aea1c0c3e88b41069e292c4ea8bf713ae24244ac85e50bc629ec55f868b0d8e05bc32e819501fa2ca42aa93c515e6011437a807683ff03a405681b9178e209c4ea8c631f024d5c66d8bc7104e27546318bf713ae2cdc7f1834f12de0666313900a81d307fc5d38bb10e0602440f680ad16fa2f1c41389dd183a03a46d68b0f13ae1c0c2f18959068e189c5948af3084a305ca5740e983fe2e9c0488bc7015a06e45d88b7d03da209c4ee8c1d01d21c0c2f18a4b13c221c44eb86d712b200541a383511652082c22786d3161e0c8c868819909011b4e2128c1706ee0f14ab4420b8fa2178c4eb895712c61f4c105900110ba19cc268864902d6180a0ffc09103da2f1c0dc86d7015a209c4ea8c63140a34547f1883d104e275463195f719a2189c3fd8edc83731b545d08b51177e2f1c41381ff13aa06e46318cbf015a2ddc41389d713aa318c5fb8bab0e0616de59d8a3f26fe0d3c4b785b683ff02440f68bc7104e07fc4ea86bf18c6490442141ff83fe209c4ea8c63248221020ffcbc724822e840568b7701221b5c41389dd13aa278460e8c6310e207fc5d587e5010e184c47788b30da6189c80d81d500be52fa369d0d1049603e467a8c6d140916de53d89588b0737b42db435f8aaa160a0b1cc1706ed032666d8b9c81234afc5e38489001e382c7104031815a058c0648b5317862eec0488bad0f9e1b4c59e844b1bea27ec4fc88f5121200c4592834907ee0f6c14d879f283e0d7a018c0c917762f0c5d687cf16a61b4c59e8df513f224244fd896508960244056816321161e045bc86a30466178c39784cd283e1d1c41c86651c62180c01890708e8f1e7c14d8b3d07ea02941ed46d3819202b40b18b53178602445dd8bad0f9e1c5459287470da627eca694747a29a38c44178d4e8da723d441c8e7724de0d7c369907086bf1cbc1068dc08123032430b80c9174602b45bc94ab277e2eec5e18b6716a6290c0b18bad0f9e1d1c59280910d161b1c32e813b1ec607b459e40918e061f3c2f1884113f6365c4b28c43129630d4048834d06be086c33786028e8f03245d18bad0e062eec5e187cf015a2de40b18715108227ec35185e3014a252a38ac4250712353c71840c9815a032464b46d3a83e138c3cb950529ea36cc01996352b751a8e345816f0aaa265a279c3a31c450326056814308a2032405684f3108227ec66894711bf917760a9865c8b6f25543ff44f389e638ea27dc6d7146913ce3e7827b8c462d82100c2bd21f107feb0681ed8d1617740b741b5937a1f9a0b1c163001d05be363868b0cb1058e0569091019202b4a388c970f9a058c7058b4282c7188c3e680ad1c162d12064ca55015b06d406480ad03da34f46fd8856815b058c5e180c9172e02b45928b53036a07b469e885703fe2cf41a483f7089605bc50389f912120f6c14d879f0f3230344008d1b0e4e13b42af416f815a058c5928b5303fe2cf41fb8349019206d40f68d3d10ae2f0c34888391c5e1d1c272820116162eb45a9844b148a05bc132c8fd0f92242481a42018eea488c3948d2302a607bc32e90252532313a0ffc0c9036a07b469e885702c62f0c5cb80ad164a2d4c5d684fb068e3d2458587750e521c9c11884ed1c6649c20f6c163001d060e9078e3310720fd493784ed0c1e032c2db4163815a03240da816316262d5c0f68b2b000e060c7af8b4283db03240b181b524d2215c0c18dfb1685060e0b180c920d9058e0da82011bf6058c13282010192060c78e81b5015a0324a1881ed11e2275441391130e924fb46af41ed815a03240da81ed0d6e42120f6d43103fe2ccc8ab83f7000e209c3ba89d718ee4fb41b4418382c609940da8201015a0324a1881ed13ae060c63b8b41280a357c3ba93ec83db1a444138a810e92496a0c1c0ad02c61a4410088391c5e275463181830d661b4c62793ef2b0e1e6415784f28307197432c818313a1058e0da82011bf6058c77880ad019206d4a1882010d46058c0f689d518c61adc421883f0e2a11143e48765255e483c937842904f507b64138a810e92570468d816501c607b238ac71502c61a8c06495b922311c560b1862916c109ee67e88890eea09ea362c34b170d058e351826504021fdc05680c9286228bc5cd8b9122ae209c4eb89d513c2334463b8c6317ee21c4853960d2bf2021c47786c50f06058c1a3845128c63b746f883268d8b2e445cd8d6517251a8e0da86912b8109960da86a3040302b40649431036a216442b82651a7a49a475984890cae0804a998b370ea636e4a8788308d4702b40648fde84cb02b40649431036a1c5c2f7885910ae34f493486a308961b141a483f704ca1c543e389fb13f2280447a890910e2357c1b58df10c5a50241ed8e2d03ea088405988cd113a037238ac78d172a347c5ae46c5815a032468146a39666)))) (q (q (ReplayFast.packedGroup 6 0xa764ea8c63005e21642448857053a0a864f5826b13050a760178859091244f470542239642322458d420b805e215c13541ff86920fdc62a8d5e83f3515459b8b1f155e21041798278837331dc970895883330ee485041458e9a4b62054cb2f162e3aec22581091e6500c63118b14805f00c4424802f0c2e0514054883103321a2a054cd05164a0d1c00f8783015a2de45a98ba3175a1c0c8c18b3d07ee02a42f1894b104656d478f8ca51716242c63e825128260f6c6e681470202380447288a2828b00bc00740478fbe219a017c031015a00bc68280a9033207e45ab8b7d17622ca45d385e323062d040238145161d06666828849230620cc41881991c5e06e471841f9806202a40178d05003e212405681f9168a2d2c5a68b130bc61c0c1a3862312b22d0c47e85d923063e0460a8af90ef2339c94c8e312c6a451a0fcc031015200bc682801f0f0621243fb80ad23063e048e781ed003e24844ea8ead28be209c31185cb0de209e418b8ce90e5507b66318bf702ba4d5c65f960d2bf24b941c586a7049e1cf439c8737188a0e1a0ccc849106222f4419415d98c62fdcb068045a22a2aba017c031015a01147c080a9005e2d5c5be8bb916822ec41d185e3069e0b04385892d10462c3cac28f1f11e2243c12781450e2e341459483f71abe16d46a88fd907b62f5c14e815d113d05160568b7d006221243118b6b0c4e17643bc8af31222014428388250a6e13d469c8fae805f00c40cc80a9008a3e0442480ad028a287c5a28b4f16562d342f18d0510660d3c564870b139651ec58983f5104656144fc88f117160da4017890f04a212720a2c03103fe066405480451f02212436b80ad03f2473c0f688270e9205142f18623041636a49ab89fb11ea252c39a8729292e2cda105c7c915463caa0a2ca2716ea2cbc5b98b171d7651641fb8f63021e36a44fd8651028205140a3824f044622da0f6c9d713aa07b463b8c630eea4d5c394820f1e363d2a0f6cf8113ae27540f68c6317ee207cb069357197e4b941c59115041e3b5480581fd0d4e376407d871110b507fe9988031015201147c080ad03f2007c8e781ff143e2d145a78b4b16562c4c5a685e31c961f64ac288f123be1ebc3d682511f261afc3608d5c83ff473c00f93311f0207b475688270c4e178c2e586f112b224b499983f711fa27e447886bf0d820dac9ab80d110cd07e6682803083db3e044eb89d518c651649ab85e3100a083a0dcc2e7181a1e7ca77855e8333341400f40ff82b61b2c32e40a98d1632b2022d183006302a45dd8bc316a601140188617175a1f3c07f8b25003e0d1cb018b0b0eee210439491ed13f608341fa89c481ff02a45dd8bc3175a1f3c30b8b53008a00c407f88410e2a27ec59e848d1b4a29143bb8b0a81ff003c054c0a91f0203fc8e78199203e06e45d89463161d06e600f865719b656f20ccc0ff003e02a40188045015a1ddc69191ed0e5237a439383f51c5e20bcae1820d09be4f340c4813f272216f4af48be10ea6275485d8c631ea62ca209fc0511e1903fe0188045015203fc7c080ad091a1a8c3a487770cf6209c4eb89d518c62fdcaba8e1b26ae4c6c66d8fe30d82066459b40ff81523e040228717015a04fc12f80ff239e007c0dc8a4b16ae2df45df8bb917622d04594870b22622f842f18c788373007c8e78489108227ec4fc88f519a2242441388f3179a06e466d8b4d166e36a46af83f7119d06e6244884113f22d445d98b3b17561c2c08485e31db104fe7c08d7d0cf6122442089fb1b4a334470d95e5037103fe0188cb1008902a6022803101fe1c540548fef1f1e04fc0f681f910724a1471841f9a4de10a42748abd003a26420dccb052aaa319c524416fa4822c241968baa81ff00c402280ff003e32c433d40ff81fe0b7c07f848903f205bc1058b4e82df122478781fe81ff06e40228031015a1ddc07f8b7d177e2ee45d88b2917c20d1c4eb92570d161b1c32e815529fe1c9a07fc1b90062143c056848903f203fc50f8b45169e2d345898cdb0e162f843a9834708c6275c4ee89d52262005460e8c630bca17e4931873e81ff07e424481b90062011405680911e1e1ddc36b8ba9146e2c7caaa884113f636946b4862701f22ba4028936f01fe1b1c1aa816e83f312240dc83d1015a2d4451f8bb316ee49045d58b230e1621041a389fb13f228046d488f5129626a44388df10bc61a2c36381f8837300c4022850f084a0a8465881b905bf2efc5dc8bb1161e0b7c9ae41b9891206e45a78b5104172d349ae8af8837312240dc81ff17c21d4c66d89d713ba3af4ab193c308aa114c4d48c1d0e16371c14d86a70f2612ec50141ff960a1db470541b989122c245d5875b1c1504fe3bb8e43242103a62e984e906bd02a690787991c6245dc99e8838812312244798e0a808b02a41ca8045174602b45bc8bbb17862d4c048801f073e2eb435180e90f9e1c0c2f180a51da24d5a054c045174602b45bc8bbb17862d4c09f8b3d014a2eb43818f5313f63694621894b0152278c2f180f909f21b1c30d413f808a185c5d180ad16f22eec5e18b53148600c40488bc70a1e07b42f181b9108227ec4fc8d971886255c5d6870329420dbc4f18cf31d0a252c00a866f0f720d1c0b181ff0d82191c7e784bb027e0c220ffc7030c26498c46384d1146106e63368bc2808b) (ReplayFast.packedGroup 6 0x27544ac870302b900e60038009005e02b401c8b53172e2f0c5bc8b3d0d6e199c2f18a75084a27e44ab861d0c920a7c5b3813b15de32ccab98e5b198211c40dd82718c36141c93d4039805e02b49a38039000e00bc056804113f63344a4c40a99bfa187c3ab8b8e80830b9c30f84f6807300bc056934706b2001c01780ad0d6e1afc3608a2f16922dbc5c785e3074611445c8874d0e06209c1b789d713aa27843be86a719ca00544ac8bf710e22324450803909a20bf4391810105ae48048d04007801202a4048802f015a0be413882c9164a007c5a98bc3167a0fdc00387751a46422c39487272b52083411884df244637340a988f105ee318c02042c9815a00bc6de80ad0122002405482f904e200bc16482030eea1ca4691823121161c9c26f95a92446054c17b86b31f024d1c3fb91a502123f7a164c02f015a399a138c011091a1dcc4fa8555283e265c94e82f4815309c45d180ad16f22f0c5a980090f06185c0548b25003e0d1c16482f9167a0fdc4218abb13f627e450088f5121221c46a48dc11ac237c4236801520750be604880090612002404880cf06be0be48da8cc085f349bc1f782b505ea20e2164c27101522c941a3801f0c2e2e8c0568b79178600bc5cb8b531486002404887f70d661aec35e832d175a1c0c1af8b3d19220fdc1aa890b124a27ec1ed847b1bea0be41648cbd253d0d7e067926f1d3e0bda054c2710c2e2f0c048800901522cf41af83950cf60e0c34a855510720fd419688430a2a27e2196c6b306590e0e87089970d2e37921afc2711786024400480a9167a2e8c5d68703014a185c0568b79005e2e5c5a98a430fee185430e8b6706be210c76989fb1402369443892e91dee389492a824f01f22c2c48d83c500a223ac09b81c320350d7e138802f172e02b45bc86151786024400480a9167a2e8c5d68703014a185c5a98a430d661b7c35d86bd065a0d548708997124a27ec34b84811bea01dc18b87c919a6167c07086f51c820df21aacda5129629ec97443098d2a10d217bc32d0cba0bd634b807684e302443fb802f015a4d1c6de83a308a209c4733826b069e187c5c78b910e9a37f41b782f513a909c6056802f268e1144004802f015a4d1c17b861f171e2e44138874d1c0d0bde0178091001202a4a1880cf015a4d1c30a87f7144e2dbc5b88b731d5a2c5c4eb89d5068e31dc6318bf724aa0e3460a925305ee21143e4859f1d222f2422042f793c221c435986bb0d7a06442d385670c5a228c93781010cc655cc2ae80ae84e3210442187c90d66167c74882710d2e11020c8c6bb0d7a064217acc6317ee124a135cb6f168a2dcc75684510746275c4ea89e118c62fdc4388b2f1e662a54712956122461664805861304d502a6067842507120fc434b86952a75002601780a9001102f65b78afd1d762dcc3ad85b8815302a404880bd005e02b430a8c25268e43dc17b8a2716de2d145b9936305ce0bd46b98ac908a227e457e84a319622c5a17bc61f0bc62d247d48b9108a2382c420870b0eb627ec580894b19620d1c7ef42f5a68e185461290f7144e2dbc5a28ebb16e64d8c17386b71ae6382c3ad845113f627e45008afd11ea36944d4887119623f7c5588347266638b46f8824f0bd6311429d88e3248d0b9e5b78a7516890b861018e66815302b4017934721ee024405e8c250fee0b847338f810152187c5a48b911aca2b240848b0119622c6a054cb4516e602a45648cb115f90b8605e802f05c2187c5a48fa91722382c17b875b16010b8605e802f015a2d1475d8b731c160bdc3ad8afc84d70744474901a841754e44ee40bd805e02f4004413d81c20dea05ec02f015a4d1c05680bd027a385a0fdca7b070504f605e80ad0c3e04f20c8c08707be23bc80d413d96e22dcc75d874d1c1502f60178712812300bc056885910ae02441708b53172e2de405e801110622c94332813d07a209ac2f186b7072d04f6048802f10ae02f441888330322004417080ad28360b9c21c40bd85c22eb418480ad16f22eec0178b97148602443c1885917460bd410586670bc620fc2e689fb13f204f405e896518861d2c4ab8cf313c6180c32387b70f7207ec0b1816b0976293a105c2f505c200bc5a980910f06215c42c82c104162cf42258daa85eb0b845d18bad061202b45bc8bbb005e2e5c5a9809110ae216435986b70d761af41608b2505ea2cf4196926f005e51aa196c6950a010bd6381844b1bea0d241fb89fb13f2252c47a8c43121217942f387b919e60f6c3db82f51cc90c261708bbb005e19b442c42e1812200bc42b8859015a0c2400888331bd220c4a1881910e920b843e4832d16922c4c2dc826b165610e491a82e785ce34ea196c02f10ae024418482e10f9237a43a480ad002250c441389d518c6216419685b91bea09ac73342e1906220cc0c887990f2e0b846168076865b3d8468a4309805e02b46de8bc7005e2164184832d286234fc413432d815a00bc42c830928620cb430f8fe2865b2e547878b9086132f1c017885710b202b416083090d6e187c7f18d70861300bc42c8f611a7e0a8216fc7990f2e27dca0f872e805b00b4014802b22da285a160c8310d2a487a14ece53002d0246007802f015a0a741508e17015a00bc14e82a110b2187c04842a1969244f46fe429d805e2164244885713aa318c14e82a11691)) (q (ReplayFast.packedGroup 6 0x6241b9802d0312067c34881aa833f0d540cf8053005a062411189fb19a22a042758f2503d1088e244822313d62c043f88b91103a32ba1aac02d000e15647f084eb2012463c77386910d4a45dc6d884b2859310cc41c4287800e3acc2ac42718d4e297c55b419f8312185401681891ebe2a020c5c20d10d5032655080e1047201d43cf86610ab900b60c48007033e03245ca802d004a53ca016c0c903122e5475580c903160624016801f1676116c5ca819f000e131c1aa418b831203245ca8271033d03260c58189171e067c00380c9004a303a064c18b005a2cd422d801f0191062e003819f031600940c48c25000e10bc871418b805a067c0868189003e473c5ed89d713aa318c5fb8427050e1bb435b83d90c3e062a143c2c9031200b41708189005a007c5ed819f021a473c4eb89d518c62fdc21382c90852097c5ed89d713aa2fdc6318909197246744b7877d0d4e22a446982871ccd10a64ea8c63191a187c7a64427966625bc1f4c45b20162fb2164c39f033d00b60cf8007005a0b24012943514a90b2601682c903122e54003841f033e007c755835596462ecc0c483b317422e545e386b7068e1c1451f810d104e36e44eb89d50fbe3cbc4ac8c6317ee17ac73c80ad060b085451242c9833e06240038355005a067c0c48b9504e3001c1048eaa805b001c0cf8189084a09c40168b9f003e0b243b18b031e46277460e922517390b260c48b8f1f3a001c1f48b8f178e16e2016c271033e062400382c9084a4c84016861f29cd00b63af801f1e46275c6728c77005a27546318007083e343c1d9801f0ebe088c75e83048593067c0c4800705921096012943518490b26138801f03124d2c00382c907d3095c1f442c997b6275463182c884e3067c0c4800706aa09c40cf8189171e0e7c55243e98c3e09fa1cfc209000d09c60cf8189000e0e7c138819f07d2001c8608aa1225630342e443e98312067c13883e9084a095c5ed89d518c632e430f8bdb13ae31dc3af8ce5005a109a212cbdb13ae31dc3af8ce5005a27546318ebd0c3e1094213cafd060a2c5a212c6b7000e107c3b243e997b6275c63b83d1000e11d44148a2f16020fa458d834704361edc04d43e986aa001a182cbdb13aa318c8ce8bf70ebe0d1cb0a821b18e2184c18290ba84e3001c0cf818904e20e7e00f8355804a0604612427197b6275400382710c3e0d5413f435f989e0c221aacc63000e107c12b86b70ec909c6003819f031209c4012818116ba188c13f4271833e06245ed89d517ee318c58d9615068e28bc4ee8c1d13ae1d7c003820904fe188c5c8870313c6256400a85f9097a498a0cfc1891ade062486f81890c2a09c475b818917b62754631819f06aa136422d956e86ab318c1aa419f831235bc0c490df06be09c475b8bdb13ba30743d1819e872f178c3338834833f1d8c2449331033d0d7e0c4835f0c290e26003841f18360e221c1c6650cb90d7e1af82711d6e1d8c0c480070302095c79186b70d821afc4eb89d5171e2e545178b1b160231dc631919d07050d7e0c4835f0c290b06003841f05820bdc34b869500ee0ad494283f1091e56521c4c00717de4a1407a89d887070d1c3098b1886bf001c20f82710ec6060479189d518c61d92138c18904e21852143cf53230a3bdc1a7845b050d0d565998f531721062e0c58b768613132432e815b002d0bf632c865d141251ba17cc2f7000e1a5c34a807705870ad416142f7a63a001a138c18921be2a04154801f04e235bc5ed89d518c60bdc34894e90c810bde0c482c993d64d2a138c18915020aa400f90df1946275463182710d2253a41644271803e062413882f5a76e1adc5998f6117d90b2630593b7199a11fa154c007231e4faa14fc6ed0d6e07f2138c007083e06242138e330eca1adc9428b91172a111466d425787d2001a123c189265107f68c88b32833f2c1c6d68ba883172dc44378b751e9a29020c4c9e5000d037e2938557089a1df4466838b048e0882056c85d0153227c3be81012171024612782a9112500be796929512b100465b98afd16ee4d8c3e58cae80132fd42e14007800e00bc0568009003e00445218b53172e2f0c5bc8b250d6e199c53a85e3068e188484e933313f23c440fe89570c8e3f3c26080b9033e218c01cc8a30201004601780ad268e00bc0568dbd0012007c01c8007012200bc0568615184a0bf47ef87732b5211441a387290e4e083426f80110c3e2e44a318b011a46488c06f813f0312062c41c4011868e11445138b6f05ce2dcc78889fb13f228047968acd049e23d44388d2310d638b4057913f01b900260048039000e024401780ad19ba00440548b53172e2f0c5bc86b70cce29d42f189f912ae1924323829f027614e4577879f0f2e27d412b95870fd612349688425196611dc53c861d04e22d9a054c0a90122002401c802f015a0f4499c848c8153002401c8091005e02b430a8c251cce1dcc44183891a9a4b2c3939355057a137c0c28bc88073001c0488009005e02b4164803901522e5c5e18b7917461adc2f18d491da502a66c39347015209ae1d18dbc81530f443c187f71b7a0d3c13580a903da2752164c2c916a62e5c5e18b7917462c9435b85e31a924cca164d347059236f468689fb19a202a475642c9803e1e0c3fb86b716922dbc5c78b1b0bc60d1c054845113ae) (q (ReplayFast.packedGroup 6 0x275c4ea8cd1192a1efc6318bf72a0e00b40c186710bc643ac16d81872352459c2524187800e285c5938b13142a30220c1c01f0bb22ca436b86c71dd6078cae28841146a1f244b78441239d06060038bc31782290c30b8c8716a5059600394a282731d9c10d88d513ae339464a8c772be21f048d387bf2be6129460890d6823b001ca9f40c9883a04e202ec00711f500b6003935080234f4c008862715e62b245744011805a2df2003c00713ca004201dc5c9002e077c255402d95922dca008c007005a01740648d4b00222e5c5e1803b0d6e0cb43488996807700b402e80070192352c008818104d2047401d40c9801e01740038d4b002102f6109826e80bb02f401680c9000e059402e842f1072568411682350c2a0f0ca6d8a730af61604a1140c9817a047458580071746059402e8bbb0ec62f0c06480a5167a060c5d687cf2205060e003805d178604743b18bbb161620745d687cf1db63d4a064c165005a0474003818305ee0b043b486970786430411480c91a59060e01680bd000e05945cb811d03061854535842d2182198497180c88307001c5e186b716f2199c1f18d2d02760f0c7e7838912ae1114ae74165801e02f60168007006b00d430a402d817a001c0b2805d0059059600780bd800e00446a580070022212c05e8189033e04747ef90f71cce4d1c0b28b0115922e4205ec011000e352c0088183030e00443fb801f023a20a479b80bd0f06187c5138b1716e22bf45b983470406517ca40824b05a631c44ee90bb0ae6329c554817717cd02f608e86b50c3e02f20c3cb9116de178c58d8347171e0474580821b0ece28bc00f800708ea20a4381892d030e264c47883d10e46135404d419f800e212c08e88331062564463a416582ca4d1a0c4cc9f000d061e9a3952702cb48d4733412f9eb62f9a08ec007025e352c003812f10960594334811d184a003c08e812f000e01746128007067e1de44258e7d18ea28720b2c615023b001c097811d1a96059208ec00703ce0f1c08e416582ca04ba0c1cb8d000d059600381578dd241c209cc5c9095904be008800f025e001c09c82a90ab104e6003812f031204e401b8614827300445bc818928ad04be0c48011001e00b609c8011005a2c2c5e18b97164a2eec521801f068e055c5bc941b05f24ca435b861d0bc6199c0978749175a1f3c125883f191e36a44fd89f90e1a118c6d28c4312ae02243a28fcf1ada058c05c926082af0044016941b00222e5c09c800704122bbc20f93291c660ad40c3862b20122d9a09cc011164a00b45858ba304362f0c5dd8829003e080c1a3813916f22eb412582d319e63ce44cf413980222e8c5858b2517762eb43e78c38805b00440168b79172e2c94003801f027218745b387770e4e348c31084df15de00cc006413980222eec5e18bad0f9e0d1c5cb8a4317461c0c0ab82f9167a116c7a98da913f6093c47a81391295055e35b849482733e4c78b402d8f0600445e18b97164a2eec5218007050e2e8c00f8347175a15645e387cf0e0600b43488e330d6e0b1c41f85cd13f627e42f48c4312122894742820d0f6e3eb41e582b5167900b68778006802300b40c48011268d027e1e181e101d604e2016c09f005a06240088e87183d027e0088189268e001c016842f076600445d3809f161e0e9c85689d517ee277460e89d7177e1d7c0168a4b000e2ec45468703244a092c6578bb90fa215640c0850f004a2d04579834f1d8a2ab4796850308b203ec930409f802206249a3801103122e6c9d79221005b00b40868011031220a49a3809f02ae501204fc01103122e6c04f8eb31de1027e00892bf005a00440c4839f268d00b60088af3002206248024011805a067c00883ad0312001c01ac0251849004604f81891d86060c04f803502ca187c0084183806a059400f81891602095c524403582ca007c04f8035033e00b40c480070356060c8f1876903d207f44fd8cd11796209a0fec6ed0d66197432c8e132372421c19985ac83d300d40cf8007005a060c8f18769048d06ae0b2801f006a067c0168189000e060c8f1876903562754631932903f906ae5f08b908307062404f8c2482cb00b401a82f9013e067c0c482e1000e30948f187770355027e01a8691005a027c0c483350c81027e3488007050e20e463a84ed0aaa3d0a01ac189013e3b0c04f801f006a187c4798fe30b7100d600f809f031200d458d8b0122020d1c85e8a491d7a27744ea8c1d18c62fdc4b786a7126e060c2878b9126b63d845c24035805a001c0cf816523c61ddc0288d230e4e00d426f80328307062461241658312309404fc165164607a40c4802d172a0c340c186b7044613ac04f848484470624a798b9483d305940c48b95005a3acca79416582ca007c111829f005a06240f484eb0912027c2dc41e9956a07a42dc429f83124404791825793ba307491b4223873e067a0b2c02d050e3acc0c4801f02ca0a7c4fd8cd1044637445ae4165803e0594111c02d050e3acc0c481e928e216e20f4c7cd22310596003841f003e00b41438eb3033e04340c48a2f17263bf458d8b5d068e1dac4138ebd1b72403cae0860d13ae27744ea86c102ca13947978c1d17ee02bc0568b910e1e0c920d5c7690591067e0c4819f1add060e0038287216e09a43a48b232a66095c0c187c90b71067e0c48615005a) (ReplayFast.packedGroup 6 0x60c3608c18865b00b44ee8c1d163e360c79b884f025e1dfc7e687c925ea49cc111920f245e10c4542431f909e1a1c07f914722761b242e2801685f32ca479b8b1f104e275457a8bf713a509d64278118837b0c0c04d412f830e48bc34c833d023206849789586823317640de81868137001c5d78703178a2c3479b802d28be275c4ee89d513c2339463b8ca7183a318c438832d01362ef49258cae8137001c3c18baf161a52347ff85730e0617e40348b270dae17bc3fb812f167e026c5aa81192c1a1a1c0bec6c7031104662ef89b50f8a101c18f8d2f02fa037408c82748137001c5938b0d175e52347ff85730f061fdc0978a4708ea0d1c04d412f800e291c17c812e865b001c5d78703178a4f946d643298692320a180ca5f0c5a000217cc3ff19250bde34384ce83ff001c5aa8b3f292607fa176ca5f12b10b86003931082132d242288a9e80c7318c2288d0d108232fc0d3886680bf001c5aa8a47167e524c1a483f7021237d477d8cbf180609e44ed847d05e632f4474832700be018c6f88bd508f10b4e228848685931e6452c881306020d02160c0071a81048609092768553490c72d429f82f621fa143cced1685085e87c801681bb017c10b831f1e260dc4241834d03aa48c406e427b8a0a2d5a134d60d1992245cafa4223909e553cb1a418d8f82209c4eb8c951d061efc2ab88ef065214cc29387ab13aa2fdc63189dd194e086c13790bb2c2a090c415877d14be1afc53b417b82f205ec1b840c983ca0322025c337002d00b6003802d2186001c016804b1ca902ae2f1802e8117424c5c2404b805a012c00395368097001c0168e55000e00b4025808b14662e9458e8b4b28622f1c4138cd119da2e9a045c02d0096001c5e391db2862209c4eb89dd13aa33446728c1d18c6341c04587b50f822d445df8bab0f7e1c0c2fc89a0811750c4055404b84463e7c0038223011600b4025818c8447001c0168bc7011611d436b850f003e209c0c689d713ba27545198ba517422e9c5ce8c951bfe307463191a70f7a1eec7fc8cdb0a4e20fc0d48223145a162c89387450ffe429c12583e68447021483f8582831b2f1c41389d719ca341c0558223104e275c64a91a70f8227545fb8c6313ba3074b0a92c31f1502ae0038bc7104e275c6728d0713aa318c4ee8c1d24962f145d792ff108250dc41f8703035216540fd408b800e476c016c01f000e022c01680ab16a6040c00740ab805a022c5cb8b7912a6001c0458b25005a2de430a834708ea2f045d187f717862eb40558b0b067e102402883c70d56127a055c7030f82086c261408b803e00b40458b1716e22df40038b7b16de289c5b9874d104e275c4ee89d5192a30746318bf70f823a8c6e281fc811700b49c3802d1f7a187c5c880070e061d3430f8a2f17324d1c41389d713ba275464a8c1d18c62fdc3e091a70bf2584c605402d803e00b45d18bad0e062de4592808b29d602ac1a3826881572de45d690710e062c94427834704f62c2cb0591d9088a0fd40dc88fd04ae032c709818d06d602ac478892d0bc61b1c4b4866284af379c94b408b805a2e8c5d6870316f2095c045875116161ba4134c007164a2f045a9917300460dac7c888f10be224b2011c5fd0bea008a045c00704ae17640168ba3175a1c0c5bc8b25178209a426685f30bfe17ec4ac892d133e279c4788d5306da2d4c10d8b0b0f1e0bb40454269800e095c2ec802d17462eb43818b79164a2f04134827b16161de402889110dd214dc27c9173087a4d3c0dc899f1b1d09ee381821b1ffe31bc4c985f5125909a60038257005a2f0c5d18bad16f22c945e08a4315de035c6378b0b0dd22d4c30b85c684af00b43fc42478dd22c2a06cc4130d0603647c8402d805a2dc470e8b7d16e62c5c00f800716f61d34513882713ae27744ea8c95000a1eac60e8c6317ee1f045978b750bf207f40d5ce8308261b1c64c80cf070502a62098c9902f23d5a016c0a9005a3e7a0c4c0cf0cb900b600380a9174a2e9c5ce8a33005a17640c487491e6e189c5738051122214dc2838d3924522d2c0d588fd15a607a62fa801a8357001c5a58ba5192a001402e9609166a4a641af4189800e2e94519862715ce06ac41389d719a232540028b3519da2d2c4278eeb03ce1b1cb1a90eb07ea14aa09cc6c70bb2451c37c865d109e50ea054c02d015251dc0b2827b0272007c413413993ae27744ea8c1d18c62fdc3118b6b192a469c3e0947719ca341c10440a9805a17640c480a902721d2479b874d0ece01444888bb1146e07a429b850711ea34e49148b4d045b1c7c8b84139805a062405481ab0272088e5d887031496209c4eb8c952be21efc3e091a7094a22ec109c34712b104e60d5882713ae27744ea8cd119ca325460e8c6317ee341c3e091a7027207a4104c7030bf207f6b0a8c0a83d31764582877900a2244429b85071a7233b49148b4c8153001c5e28baf000e1c0c3a68a470356043441389d713ba2754af88c1d18c62fdc2fc834712b2179c48d9615015106aea18830d033f3bac48880bf1ee2582a0c4c02d003e04740c48f370e9a2ba45d88a3701ae006c3748b4c83130474ab4882713ae27744ea8ce5192a30746318bf71a0e1f048d396150c4e4b0c57441878bb2451c38085c52c6900b60188007163a2ca42e58b1f164e285c00f882706de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f143a68703104e275c4ee89d518ee26a460e8c6317ee17e403480ed1042494c0d583d1031225bc2d385df010e3f5c4a488e7054a06f43c1874d104e2754631870313ba30742fc806917ee20844b785df136a169c48a889b13ae31dc92987c500c2105c1b581d98c5a15220dec007178a2edc9f28685097a359a0c4c0070e9a209c4eb89dd183a275463180690e0617e45cc95b91cf206220d5c007175e1d3441389d718ee03b4410925313ba30744ea8c6300d21c0c2fc8bf712122e6459f91230b4e021c45688e7294a461477b8a21191a093c15341898bd206f2076c007175e1d3441389d70e06084a04dc68f08690116003802d0136097c0c48045178e476c41389d719ca341c7c587b5177e05648e680071f162f1c41389d70f5600148e289d517ee318c4ee8c1d0f6a2ecc1788bc7192a1f0467281aa808b062404d86d7005a17bc07680450e9a209c4eb8ce5192a31dc68387c103b22ca45ab8d530f7e07f446d887e83fb1d3441389d7192a1efc3818ce50f8231dc74185330a0a085413d41d98e9a209c4ea8c6313ae1fdc12f81d90d0e056458980050f562cac5a780ff019e197435986c91086454400b41598e9a209c4ea8c6313ba307403487bf0f8227844388159018211546f09037203505663a687030bf201a49618087081e23bc0ac8c9883b31d3441389d518c6277460e87030bf201a44eb87bf192a1f045fb834116263a0c0fe404581da06245d881d9169a248c58f840b13f2276c47e87f706061e0caaa83470089076658f8b4d146e1b5c01685ef192a00143d587c11aa62cdc5d487bf0cca076443f80ff02ce561c22041d9963e2d3463b87f7005a08b464a87c1146e1efc74185a1115a01644dd85330a4e31dc20591350f5600144ab8ce5104e14144ea89e119a208546318871131a297c4ed845312b23cec1a686c50d7e209c6dc89d52b9a318c0a490f50a7a193a076c02d109e06340768b2914960764381829f0f06026c19f884f031200b416588fd0dd22dac3178af323b2079c32a960b05da473c1fa8445168236dc1c580f9049e4a5c09980cb00ee0dac16388f1120e24b43df831f8bd20f2a165c00516820bb416540ed83b21d3414f809b109e0624016882713ae3394683818d0e9a1c0c41389d7192a1f044ea8c6313ba30742fc86e9067e213c17c80ed1d06302c0ca86c12b0e210c222831f06674e2480e85d71d310c7eb0583059ef62cb2076c2f90dd22c4417680ec85f31d3441389d518c6277460e82f7080a559217bc7c10e9a1c0c2fc8c0b0433116c54441d9853e026c19f884f031200b458f821913ae00140ec8b370d0e03fc06795870cba006437786c90aaa4d220ecc189163e026c01681d9000a2cdc1768ae9192a3a0c3e08c77146e0bdc3df871b094a383438442f7946e1efc2998a37068e25641828a5e85db213c8ec865524e50a7e18181888433209c0ecc6e928ed06f60038c7719ca1c0c3a68a470bbe1a9c4da86c512b2494c52f821503b1063634386c720ba451c17e4189800e2ebc381874d178a2c9c04d825f0dae00b441389dd13aa30746318069037a06345aa81891e1e2ef20c4c00716aa1e0c3a6882713aa318c4ee8c1d13ae31dc6728b270fee086414f86870d8e062402f429f800e2d54381874d0bf201a45938a472c1a1a9c13dca5f0425086600387030e9a291c1a582151bba0ebc1b4872302ee2b8a0c6c0070dae2ebc3a68703104e27546318bc513ba307403481bd0bf2275c5238219177a492c66d818d1b71086600386e916d20bdc00387f70f062ebc381874d104e275463189dd183a17e40348bf713ae31dc67282190e461c1c2b99615000e291c2ef86a7136a1b143734219800e1fdc3c18957175e1c0c52382152c2a169c3538219115a297c030857512b23b642b78c7e8433087421b41bd800e2ebc5e2882713aa318c4ee8c1d0bf2275c52393e51b7221040c6c1a90d4e2adc1a38e8505d9026e17c81bd01363cdc016945f13ae339464a8c77031a2c3c10d827b28be275c6728bb1161e086c3da8bbf1ffe3cdc64a87bf000a2d043e08d0713ba30746538475109e0864741852711d604bc8478b6b0a262a3210cc687063e03fc196418d81360be4a2f89d7192a1f0479b8ce51a0e275463189dd183a31dc0de86d7005a17bc0c68f8b0f6a01a43df8b09043608648e68d5306820a7a10cc007005a026c0de82f928be275c0c68f8b000a47144ea8bf718c6277460e821905e31a1c363835f0cb20aec2338555274108666728c950f823cdc0d5cd071d0608220c6d45f13ae32543e08f3719ca341c4f0887113aa2fdc63189dd183a0014016818d04320bc457b8af90356102c4ed92c285e332543e0800518ee339410d8505165606ac1044219969a2c1410c8d52831b517c4eb8f3719ca341c4ea8c6313ba3074427818d0e0617e4178958704ea0cb63bf804a85e332543e0819503be1b3c60586fb1d061a1a025c84f2b0e204440985d10095063642784750fee3cdca2f89d719ca341c4ea8c6313ba329c0028b05166e086c09782f1031a0bda17cc007037a026c79b802d23b6285c5948d83163e209c4ee89d50f7e307463187c123f20be4588832d16260ccc17b8341904e27546319167094a0cd6207956486672c4c594882713ba30744ea8c630bf247e43e08bf7142e57146718d0d1bc2) (ReplayFast.packedGroup 6 0x1eec893853320fe0bec49b808a822b1a1c32c405d800e01145d28303000e01145d2805d16962e9c5ce8b1d146604544eb89f9104e11448d88737108104560038783008a01745a587f7163a2e945198c9518ee354c2ba86af22e205e416c8d1c80bb001c0228ba5060601740228b9d022a001c0c6805d109e01145d28ba7173a2c74519802d104e275c4ee89d519a2325463b8005183a318c5fb8e83166a429c0978b5f037a1b049a9919b1e5a1df435388c903a617ac4ac911b224e26c405980b906da1cec8fd81f683a70cbc1ce883d071506f6427812f16be209c4ea8c6313ba329c5ce8db910861f2422281bd062e0cdc19f833d2c6a2c0c917905d04963dd457341bd909e0cca0c6c05d01da00b208acf370dd24f3a076c84f031901760038045174a01749608b1d16962e3c5d380ed000e2d2c5c78ba513f20afc98240ed800e07ac5d2405d808a2e3c5ce802d00ba1d2479b93cf21be025619f822c80bb001c23a8045174a2e9c3fb8b9d163a28cc41389d713aa277c64a8c6313163a8c6e2805d0b721adc3358d212b721f9468e85710dc618b425f405d800e01145d38ba5173a209c4ea8c631b8a2c744eb8005166a2fdc01684750fee28cc02e809b019e49ccab99353012a466c4b7870d0e1e1df442e80af053e06f204ac007008a2e945ce8b1d005a17bc9a9809508220b6485d4095800e2e9441389d712b227546318dc523362fdc4b785a71fae184c459877d1192225c64a8ea313be262c4ee8c1d194e31dc8938ac30cfa15c404a822103b221aa04ac9b9049609cc371838f022a074a048c3470e0614cc2ab8a5f11ce08540484045800e02546508007012a2f1c022882713ae339468389d518c6277460e91db0252283438185f901da472c11e81ff20224dc442041ff992a1f047518c0a81db001c0228095141a2f1c41389d518c6277460e80690e0617e46ff89d723b604a423a80ed20222ef46dc94370d7a184c2ef88e912720d1c6578959059a40f2076c007141a2f1c41389d518c6277460e89d719ca341c5fb8c9502521f047518208812b001c022809501da2ebc5c88b1f17622d3420581ff13f255547d08d0c83ff001c5d7840b03d732543088d5281db001c04a8045005a17bc3a6882713ae339464a8d0701da2f145948b9b16ae001475187bf1aa64cfc5a086650cd6033c32e8c4f000e275c5e280051682102c15d83f3088a1ae2076c0070e9a209c4ea8c6313ba30740768b2716362c4c3e0823d03d64b0a076c00701da2e645aa874d104e2754631823d0c5a1d3441389d518c6277460e87030bf22fdc4eb82131042114442085b11b6d062e0039493144207fa076c7f701da1d3441389d718ee32547518413169232640ac821b02f503b63a688270f8227545fb8c6313ba30741044095808a00b407680950316094c5cd874d104e275c6728d0713aa2fdc1a382a5054f39fc1288ec8854b001c3a6882713ae32543e08ea30f7e155c4dd891d0a661294002933f0e061d3441389d712b22d044ea8bf713ba30743fb8783054a11142e4838b1b6e161412780bb0fd23a8442d42a58e9a11d415284650716093c52f827a854b1e0c49b87030fee065404195870fd23a4439f8e85097a140c52f84fc84a71d3441389d719ca341c129427b819e026cabd42538e9a209c4ee8c1d13aa318c3e08bf7068e02a4104418b81da02543a68703008a209c4eb8ce5192a1f0468389df131627545fb8c6313ba30744ab87f7005a17bc5948b1b0f7e17e48fc82531042062c33f87ab105a05b40b9800912de1df42d3827b119224bc7eb825f043e1c8c25c8c58853f1574359866284f7208457a922b04960e3c25e80bb0bd9002633f86b70bd2192c37185470c520022129c04516362ca404a874d104e275c6728d0713aa3254076818b20c619fc5888303105a0fd441a81fd819e0fb472d85c9189e06ae2ad866283172ca43a688270f82275463189dd183a2c6c3a68e79258502560768045005a2ec40c589d71946209ca2f83c70e9251dc19f80952355062e0d5802d0bde011458f8a371722325463b87bf1d461f04299889903fa1d2479b9477067e094c4fd8cd1194618b48d185490315094e01685ef008a2c7c5c881ab03fa51dc79b833f0e92208412982eb008644545fc8ca284a700b42f780450fee2c7c64a87c1146e2e443df8ea30b4206ac63b853303fa1d2479b833f06023f5c0028b3728ee1d9c29389b711a2094c3d58ba91456033c557827b088a328c4c891a30552010a13dc9d517ee28dc293829e83fb1fdc41389d518c62fdc3508c950f8228dc3df8ea30a4e26dc41389d518c607f43d58a2a83fb32543e08a370f7e3a8c2d08957000a149c4db84a5114e09ec7eb88d10a6622640fe8253104e27545fb829f913e20841c780bb0c5a040213dc82713aa318c35b85b90f5617ac33582ff0fce164cae68fd283fb20840ec8c70835700b40228b1f172206ac3a48f3728ee0cfc0fe89d7194608b61e380bf15060144021825521e107f60d583470e3225620d5ca370fee209c4eb89d5192a00146318bf70f7e3a8c3e08b370a4e12944db81ab068e256499887050e12033c51581bd0d761a8479d41bd9b724abc3e480af0aba1e8433182bb189d06ae63186b70f5619ac5158a76831318a401340ed800e11d43fb8045005a17bc5938baf1732)) (q (ReplayFast.packedGroup 6 0x822048c00101160aa405b80692226024405b84ed09ca1dd4691917b067601dc0a88bc91501016e3ba805b2446348cac3815101ce533a05bc77509d63f844588df918d601dc844828120a1022e0458001016e13b454083c7244607842a140b7800202463ba8726811b0cfc3ba872704da348c68d84ed20b649cc911815117920fb402a848f052d022e000877517a501a600289d7104e455c3148b6b01062d82000c04500022f0c5928ba3054a290c1a3806916a6185c6324069808a00045d6802117461d3c5b38751048d0006022800106b500b69078ea6800301145d68ba3164a00043fb8021005a2d4c5e182a51486185c0c0834706de46c400d8c371882093c05b821d00d217a452f880d11da0c9c7588923192a3a0c6cd40698d0e3dca032c0990fd64072000c045001e01145e1802d004201141528ba30f6a2eec07687bf0f821e0c5928a430bde2eb43818065011a0d1c1b7806913da279c47a8da51886252c63185f90bd617a44b7861317d2129410a8a4d000101a6427812f07a22eb43c18ba3054a290c741882d07ea088c0348aef05da4174b1d877f067a0912034c4a506de0d1c381808b012223f44cf8068811b2c941528a43167a519c1a48be513da279c10a894b120e0c7a032cba3175a1c0c15287b517761efc3e0878308ea290c415867701a612940328b3d068e0dbc1cc8b0b05da2bbc04580910c7223f44fc886d0e421df2045c823125625644818c1d00d327e439085f90c2501963818005133e27e42fc806908b62a243be4021808a0d6c0328021055201145e18ba3005a1fdc152917316a62e5c5928a430bde2eb43a880c113f627e450088f5192a21c43e087bf1d46022c2d0871f11d6226c1b48371011a0d347fd40c196a62e5c5d682a522e62c9405a8b3d054a290c007871f01821acc35b80cf0cba19941a38d0080cb0084154804500ca2e5a05ac23d054a290c1a480051bea112c77d88fd124616647bb85c7016a219a032c04517862e8c0168bad00ca003c152917316a62c9452185ef022627ec4fc8a0111ea369464a88710f821efc75185a11136185c1eb8d130a3d044e3fb8b5317860a9452187c10f7e030435986b70136033c32e86650d26354c03b89ed13e6436c6218871088a01a40c0819081831efc3e0823d1b8a463441f903f07be1df43e484a50116166c4f985b310e21862045c7c10f7e3a8c2934065854a1eac0b54021808a0a945d18065008a2e8c016818d175a1d245e18b970e9e1d445b38b0b012a003c57780211649020e00288fd08be1cdc8c2400380060a92010c7830e9e1fdc1528a430e3e022c59e817b004227b44f388f518c6293406040218d6e0a943358a4301161efc3e087030fee3a8c069819b1b4a03044fc89ff1316008404283470122252a010ca430fee0a9433586b7010600843be86e3022642e2041c083038e008437140c181a61adc33587bf0f82371417f802103561df44c280c0833726244fd8dc505fe066a060c0c10dc5022e002808b13f2034c6e2912308b6465c3be418d808a00b45d1818d1759001e00382068393001c0e44455800e18da227c0070d5111360038da28207001c0814443800e470221fc0071f4910ee00385288873001c7ae4437800e110a219c007127510c60038a0c885f001c9254429800e4cd2213c00726e1107e00391ca882f001c2f04413800e46ca203c0072afd0ffe003932287cf001c4e343e3800e4fd21ecc00728790f2e00390408767001c8e243af800e4ed21d6c00727b10e7e0038e548253001c0944389800e10fa1c1c00714e10dce003936a86db001c9f2435d800e47c21adc00721850d56003942c8697001c6bb4333800e5292180c00729250bee00390fa85e3001c86e42d9800e291a166c00710a50b2e0038bb6857f001c42842a9800e2152152c00717810a7e0038b5484f7001c5934253800e2bc2116c00716f5086e0038bbc8427001c5d74209800e2e620ffc007178907de0038b6883d7001c35841d9800e10ea0e9c007174907360038b0c837b001c59f418d801e2f0c5cb8b250bde1e0c0b5817b000e2e5c5e187830e061fdc5e08a430f7e06344f689e713e2310c631898b0bf201a40d58e790c26259c2b280070d6e2f04335858d0dc6073431941ab98c6034c73c877c831b001c5e087bf0f822e5c33583d10f062f0c3fb8a431d4620b406985650b4222b429986b70e0606344c3899f13f217e4034819b9086008436d877c831b24c43818ce5031a3cb44ac84d72c2e297a0c6c95718ee339463f835d06b643348b6417b84f6033c2e486d1035505ae0038703164a2f045218b3d000a267c4fc85f900d2448c043877d11ce10041a487c101a63a8c33f89e71f223404483816b1a6d034e3e08faa811710041a4867f01a63e4202ec19b1f1901160038045174a2c745ce805d17422f844eb8005166a32543de89e110e227546318c77178e28cc01685ef174e3fe43d2883f173e1acc0458b8f031a2d2c9b695f70cca1eec1a0811510fe0c2432e855d20d205ec07b8873041a450a0c6c007173a2e845e38ba71ff2022c5c78cdb174a2f844ea8c63107e06a435987a5173e11144eb8005166a32543de81790f763a0c75e919d224d05e634381150612155474c408b800e336c5d28be113aa318c41f81a913ae32543de89dd183a37fc5198dc51d46) (q (ReplayFast.packedGroup 6 0x6ae3748202830705a437e405f82421fdc0d5805f030608548c342379bc234a44ea89e10d020876631887105ae288468e42158fee04840d5805f0306081e61181e1800a275c413808323a1017e13d805f04be066a0c1c0030bb206ac36381211d4a078458b8b1f16262c44225818324162c8450882058ca207e633295e683072c4400181f915ea1d6c0cc8d2913aa19946318bf7027255840c141f980021764363862715b216b40f184e9244507860d58ea500061b5c0f081f90406209c10b80050106248c4fc8ba9160a2d34a2a8283040d07e60f081ab0006048436b800103f200144fc93ef000a27e447e83491f0232fc88a9615156d07e6363820483c306ac75287f70f0607844138215042e001449189f901062d344ed81f8842f2cac59b819915ed08560d5812103c2209c000878300061b1c3fb8205000a23f449189f901062d34b0a81f8840f276c51a42058bb22cbc31395a915b6078c91141e193ae334463b800518a633b459541ab8242000c000817b230e0004001817b0242071c000800302f606ac42786c70242078410188270e9241c461181e7000a1bec4fc8169067a116c8e488128407275c4ee8005183a2cdc57b8c2f1671078619f80010eea000c4278e592c5a0c4cb0590708357000c090800102f606ac58f8b11162a1d6441389d517ee07840f4c9d315e907863ba908a83570004001817b024206ac0e3c165045906ae000800302f6422c3a4882713ae0014611417b909e1b1c8a38519067a05a2090c003024200020b5c75b0eb22bea090c6871bf6182c36380bf00ce19646b18a092782048430d40bf8d0e1b1c17e4099872250ba033c6870d8e50bc17e40438d42585448b909b0c25000e00080030086080c04c8b25178605ac59e8b79172e290c15286210c3a0d1c5b3877300ce27e405f800e80cf2d9c3b982a516162eb4521800f1cf2371412580d908ea19e43fb80bf11ae23f460a808908c2184c2d3887511d2228c013810117ae417c2f380b91f220fd42088067094a1adc4d8883f0e66252a05fc7830cf21c5c3fb8c9512ae20b41fa80670bc61adc2694067817e019c19b8c4e8133000c9a38099008605ec5c88b1b041228bc5a4808b160105ee3fb80010e2e000c02180990c3e05ea0cdc427070505ee58b822d144e2dbc5b98b4515fa102c0cc875b13aa278464c8c6310e219fc33e86d90dc239cc6978d1c8133000c9a3804300061fdc0bd819b17222c6c580875b104e27744ea8ca7183a318c5fb8b9116021d6c10484750c4e188c9ad919b2c2a3b5c4e680988337000c021861f02f506466178ad682f71fdc58b8b7315fa1d6c41389dd13aa329c6318bf716de371457e875b045a11d43168629159a466cb0a8ed70133184c5618a988087000c021809902d72d4c06fc103001d026604c8000817f02fc1fa92731a0210d410685810e6102fe06780672ae61b44627905b0b921fb4af14099867e2de45cb87750c3a18545b383c7017e468c028820504ba02641b184e92111010e00193470006010c06f8b9116362d24517820916de05460f48c3681bf000c02180b78c3e36f458b822d144e2dcc2058451236218441d58737193102d61168005165d010e00180430001024645d824f0b81010e19f8775184a18541e380430812026422685d506c5023606789910f321e5c220859f0576156c20e821680cf033c331855b05b9016e30f822c8007000403382a514862c945e18bad00062c2c02d8b530117092c8d8405b80ce0004592800304062f0c59e8bad172e003c58580011bf62d9c3ae8475164a290c15287170fee1e0c0bd86b70cd60d1c02d89fb13f227fc3158da5188632544ab898b182a3a8c69084d308c6118468e881d0ae258442d4405b907e02dc4214003972e2f0c0018b5301162cf41548eb3001e1dd43938d1b09da016a045c2a5000a27e405a40039786000c759808d001d000e5cb8b3d0eea1c9c6918d1b09da000c91186b30d6e1a4c2ee406780021fdc045809100ce2ec40ff8b9b16522d5c587840b03321d6c64c867f0cfa07fc5ab89d713aa2fdc4ee8c1d18ee2ec4587875b081632643328a4b0e2e3f845b5834722e23b5c92882111a3a1f6c06f4067811602440338b91163608245178b4916020664089ccd10211019e04582030122044c0008067104e05443a48bd280cf0aa44ea8c6300ce37ec4ea8c6302d506365909563131a2d3a0b5d1190c525522033caff0f921fb441f88410d661adc22283090136033c0334113837a3a945958b3716662bdc3ad8611193102be34980768123022c101809116522c6c58f8af5162202bc3ad8b212416209c3858c5f1f990246000828d0116080c000809106e6082410981cd1bf605443ad89dd183a02bc66782ca815f00046fd811302f5024600080911bf602bc0b58b9122ae2e4c5808181904e277460e8c2e82d700046fd8151000202446fd80af13ba307488c86291d6a30bc5b040af800237ec23a87f702f609640898b9122ae2d74580935b104e0d1c76b89dd13aa518c6538c1d18c62fdc2308463139a0e3c56185a704de0cc4451820d0202282c5ee80ae8227000408989fb19a2054641386291d6a1d6c5b041138d6e323441f80b7a55e11143e4920f0d5a08dc67e841d07d902466fd91128117022c1548001016e340c000808b055202dc04880c18582) (ReplayFast.packedGroup 6 0x209c64c833d07ea04fc0cf81a1244606e61e684b0833f0b14101413f909e079c97384ad15ee11148e79462812300040098665012207fc594819f1681024600180011bf61dcc009805f01220b6413d8213037a08b41a485e303720a7c18083f7040a11f423d862703860c5c12982070eb6073448880510a12141c9b78017089e063c09f8255044e5112103c5e30692209c7ab89d713aa034476c8f2d18c61c3c42e8a56837337ec11685e30692084c3b9804b06da0b2c4e591ea8123000c0008dfb0026199402f8091163e2c4458b85e303723a945898fb9193228444f68733239e252a0dcc0011622285c3b9866500962c840d5875b0dd22bd20d5c827193227744ea8405183a318cab08cea81230004048819fa14a2f92048c001031a37ec5978b370ee6012c0d588270c4e1d6c56d819f15ed004e048805f00021c5c3fb81b90026285c594827b163e2c4458a8b130eb2112c0f8c8271a5227544f08de10cea0872009c09100262ec40ff8b4116d600143ac8fb6802706e4048805f00260b64109829f037a0c040fb83490eb2209c4eb89d51212318c1d685b5214e558477d8643028e00bc3534013837202440098206810700144eb8083104d004e752805f0c16032c8e78f8106d63e444788c7d18c6241c67c863b0c724da44118b371436004c59541b98122017c0018001109e06e45948b1f16222c543ac882713aa318c89486071fba34ac276855f048a516a0dcc003109e024402f800103722ec40ff8a4b168256b45b5800508021d6447e899f0c5e188c5798b7d1fba34ac32a860b0abe005c04c942f019609141758b0f03e22ee460a870b1fb21f6c22c87888373024402f8003000206e40de81f704da0a0e311822c84db07dc42786071fba34ac276855f048a0b2c13682798c5e094a136c21301322b240e641b98006213c048805f0372308c002907113ae27e40f388270df61d24359804b107e091e79586231d7506e642780010c16181c7ee8d2b01962f3c27680170abe0cdc0dc83050692001420089f91eae1d2440987c9062620fc88286b31f86186a122d505002d06e642781e71ac60264a17870127820aac40187490f3a080c4134091800600046fd85d900be04840dc8b2904f62c4458b8b131d4a19c42259055012216aa0dcc001000604846fd805f03722ec40ff8b412b5a2df45ab8ea5000a19c47f68d2911fa1cd497441b98002000c090805f031a06e41a48dfb0ee61764109829f060208b41fb85e3040a09e423e831703861be43598ef50596561c3754205924a2484668894b18c6209c3998df48373000c02f8001024206341a48dfb1d4a00144eb89f9104e06e43598efb107e2d345a287331fd906e609085d90df2070c00289231f0211f40418b4c831b00046fd81bd166e286c5978b2b02b7178c61b41218bb2213c37b9635066e1462048c6b32bcd01b642780f324e6476202fc06d04da2f0c02f800300020a0c007406d80be0484001800100da2ec45be824516ae2ca400180010d8e024447e89d70c46209c313819916d61d245798b0f0bb2078c48880510a124dbc03b833b04622054897824122d644b40ad844505e1024636381ff16522d5c64a8d530cca19740678bb918ee2ca41f383470bee272a036c06d04f62c7c0908b1700be000c00086c701222c4c141920b1642063441386230c4e06643a48b1515b22bd42ec81e3122201442d695c50a124dbc707820500ee198c1fa823102b63ca400b418d93aa318c0bdd5c510810246001800102f600c2036c26d0242000438b809116e62d341098a372aaa2a7c00d88f50bfa0b4c0368d5281230a341368121012208b41b682cb02ca0a7c00186c7000217643b9818d0c4e066412981cd03c60144213936f068e01dc1238da8831b43fc14f409180060a34136812105ba02443118b4316c6102c385954913f20d1c0dc40918002000c090805f04da0a3416e8091104e189c3ad818d0816176436382df0fb20b0a16fca3b02a106363b985d90d8e2b7457c81e3122201442d685090a0e4dbc70780770cc608c40ad80f72286005a048c0030242017c136828d05ba0f4436b89d7192a469c4f0887113aa318c4ee8c1d135231dc66884990122102cafc89db170628d455b818d107a16442ca870b0f663a3c48f879281232754631849913ae32548d38bf713ba307450f8b4f27fa0d1c35087b10f66272c4ba809109490b7636b8b451d764d8c5ba840b05ba2d643ac88271b7227744ea89e1183a318c43896112bf2276c55b42dd8d8e1764161c451040b08146d0428d84da017c00180010507033c363865d0cca1a24346816908820ad43e48d4d07e60fd42228da12446066a0c0cafd16ea1d6c0c0408d8a9a1724046958701fe1a24161816884db017c0908003000209160bd90710d8e213c0f391ff0df6175c2e8816924e617247ed405f8242000c000805f17622df40ff8bc316522d0400288fd13ae188c5b585d90ee609149f88b5703322c3c363805103c64dbc03b8e23048f08c419d8241288909165be8bc3042b188c0bd8b6a80bf048400186d700be2c945d68b79167a08f40078001164a085442782a5000a27e422d88410f92588416f423d854a00144fc892308020d245218b5301b22b2c2258df513b611f465f87e51fd508560078183909e1dcc2ec804b0a32077c365833d0305)))) (q (q (ReplayFast.packedGroup 6 0x209c0e0c75b15ad06e65a28a27236d04866fd81210357047411641218242178c3138add033f283c61b412181e637ec5a28ae116ea102c228810f1ac903ce3b985d92056561c94c8797102a005c2d282810a69037651389d713aa278464a8c6310e23a0c6a995f922ce199433a8e8f094a2dd46979299038658d437c4043800600046fd809700be010c06e8a3704262dcc5a68b050ce230f206ec0010006017c04b804303360004001805f012e010c0868dfb0dae011c2f180c9104e1d6c57c8a13186d032633889d713ba325460e8d5315f230bc4f4902b2b0e3e12023cb45144e2bf4205875b033232644eb89d513c219d463b8c6310e257e4b0680dd0681010e0868dfb0ee6176428786d71222142400b929900862ea451b821316e62d34aaa867108162a7c1a3801b0b5636846d280d129f2011a021c043045a109c16585e314420d1c3858ed080870324338804300524c2c50f40438bc630dc2f18b4f0e160d1c06c894b104627ec48180431d1d03265a28a270c6230dc8d889670bd617a4127880c816b2d145138cec812f025c009805f000602d42348171031655aa05ac0970002000c02f801300622dac1f28b6b016a032429f922f067a03cc6e14097812e004c02f8003024211a40b8818b20e1063631781f683171b3c0ef884f020e47fc37d81c10bae061422741718d9e077c42780a30df658a49784121812e004c0018001024207dc14181f7016a14fc064922f067a03cc13c4121812e004c001812120e2213c0f386cd066e14ac4b683f51a8642643a481338cca3262090c003109e000429f80b5019248bc0c5833d0e92209c4ea8c6301e606e437993890f922104222909e81e7213c0f395ab0a5612b400b963508dd032629f884f1a56182c00b85c9066e518484f40b58a7e213c3ba82ed031634ac30585c914b9025e00180010026017c018c13f0ee6213c0908031012e014c01f809124e6125c8284097824237ec3b985d9109e14d49b78509089e005c19b80c88123213c77581e70a5658d2018c1211bf6213c079833f0f1e113c0f2951d0191004e02f87f700620a945218b2517862eb459e8349000a100447e892313f2004c5a98df5089631043f2847b05a2459c4748a45064d004e0188b3d164a004c02f8003000204fc0ef884f054a001447e8349175a2f0c367809120e247fc08380b50df6175c19f8133089d024636781df109e2eb45e180a30df61a747809223161500c6009805f000600040188091176207fc5948b412b5a2d5c752800513ae209c0cc8759161e2dac6fd8b7d27e219c40ee810700a22a747c840918062004c0ca805f0122025c16c827b04260a7c180834902e207dc3ac882713ae275463b89091e5a318c6af8329075e558485381f5028e38e20b8c09704f60244018829f07ee0d24180821305b2004c02f8003000237ec11685e30c4e081412986cf08f611f40ee8107040e1d6c0e6805108d604c470981c0812f0244018805f0006000438b87f71d4a025c50b8b1f1626112c0b88b150eb207c20b8c44b000217643b98dfb162e19c48758a1113e61f244388a1908f5025e048803100021c5c00289231f02020c51b8b4d153e23d416940918062017c0de8b1114362cac048821d104e33447c08a9e8123063458840318026025c0018001109e00c45d88b29027e2dac311862f16fa2bcc32a86cf020e358c30d80710a1a2f3c9118bdd08ba2c3a018c013000602445888171162e04fc0184171963e077c42780011bf62c543ac882713aa1b3c5fb80a30df61a744e9922315e90246009800300be00040488171033e08b409f8164833f078409fc1df109e04fa0b8c1df109e025c2f78dfb02e2084c36780a30df61a74917833d244607340cf8ac907ea0b2c699861b141214340f78bdc833f07dc0e681ab04f105c600289d7104e1d240ef884f0d9e1bec33282448123077c4278091184604fe2ec8c4c812306f459b81df109e025c0008dfb043a209c36789d70df63254332869d245e20b419e83f5027e34cc0f9861a8027017c00186d700260a945218b2517862eb459e8349000a100449189f9012207645a9823d08963becb068df516f2171c62092c708f60b44065820d02e20c5c65e84a525420ba433a829b0fb902460008003164a0a9400288fd06922eb45e180b50eea024205acf0116150246025800e8027017c0018001002602440cf81ff016a09ea0d5c34905b204344e988fd18ee24247968dcd06d611b41088147227e41da0c5d22f067a012c40d88131c9e58b412a86f322d60c4c02a84af1d2a0a4c1e640b5842607dc3ac81bd104e275c4ea8c771212318cab090a7016a0a7c0c5960d1bd502d610981f70eb2209c4eb81ab0c4602d20d5c21303ee1d6441389d517ee277460e81bd245e07a41fa81ab109e012c162835483d3084c0fb8759104e27545fb89d718ee3734106872903571dd44e981cc833f02440098665000600040cf8a1716522c7c5888b150eb2209c69481ab13aa2c4c5908bf7109e561cb1081e8833f02440098665033e2ec45a08b6b08021d6464c4255a45e1c9c9e08d1b1036393c01986e5179e186a0cfc091002619940018001033e3a9464c8749043a09169f68be4843b2cdc3ac8b2c833f1994000819f08022f9464c8203841a404a0cfc84f0cca000459b8b2d18461d6434c869d245e) (ReplayFast.packedGroup 6 0x93c742838f01fa1f4a079c06917be0004218825f00d250ac23a80f3145e3d845c88b95227a2f8466d834713ba275423080a91bfe318c3de87bb021501a608e806904f60c340e68001042657944ee8c1d04360d1c4ea8bf704960e3c07c839b086210bc6dc8c6d0e890476034810d08ea0272064c5170ffd027673480010862027458d8a2f1ec22e445ca913d16024d6c6dc95e519b60d1c76b89dd08c202a460e87450f7625d204ece69000203247df8bcd163e2c8c6dc8f2319b6277404e89d4819339a4064811d160a0d1c524876d217a02a44ea8ed718c639e465c92d4823b39a4000839b2bca1f3c66d89dd13aa36e404ecdff183a318c35d86bd0f9e18a436e809d0a5a1a9c125893717090326734800117562c24af2875b068e092ca3189dd13aa3b5c2318461194e307463189cd0d4e2b0c43c818904e5031e5d58b3b16121d6c1f04069803e097c0008475086201a421782090426086c3a98cdb018e209a034c069000210c400f811d01922c6a08ec47500d2000415f8431003e0f1c12f80f3145e3d845c88b95227a336c413834708c211144ee89d5015237fc63187bd0216159c25b8dec8217149c42f824d0ffd03ce03480010862007c064c04504be11d4000861f0c5209fc759947116c22d9441387cf19b6031e4ee89d51b7237fc63186dd0a5901a60008431003e025c0348333016b084c04cccdb0435025e00f8001163e2c8c0638b1080d3000421880691ec2117c5994069800210c400f80450c3e18a404b8eb300d22cb204bce671fc6117a045c6290411000600f800080db325483191232585017e3358b6e808f014c021ca810ee640242758fe1031e14dc2ea8454804708b430f82088027141c4d140038f063472000c05f000600040118b251786004c5a98bad14860a94021815b16f1010e52182a501163dcc0648b0a8027000c0118bad17862c94009805f000200c40219071068e011c92c8bb5284e1b34234818a808f267c47e803116ce0d1c0368b0b182a1d746678445176a062ca1386cc808700040018013004605c40f9800e8047025c02f80030002008c0218bb103fe2ca45ab840b008e07fc2ec87731bf62df43388c990c4e1d6c5798131161d010e0218099230e026402191d10132010c04b805f0006071c079816b104e275c64a81432c1202d2079c1d920e1026602180970026000c0008099163e2c54ae28759104e27546318a2110822c8406ec7c91d22483c08540998002025c04c8a3704262d34aaa8a9f068e33446208203104d026600180230086025c02f87f7013205ac0cd83c9104e275c4ea8cd118ee318c85380dd08162e0c67640dd82d6209c4ea8bf718c627746538057032a2d0c57c8ed70496466c5618089066203e4b198adc8133000c02180970002026421f81e1026618bc0f840438046025c009805f000600042ec87731bf60374af481310085037600180011bf61dcc2ec8023012e017c06e819b045a04c408e40dd800600046fd87730bb2008c04b801300be0374079804319c503ce58b81312a0d037600180011bf61dcc2ec8023012e004c02f80f30816037402181b90ce232640bdc6270381010e6fd87730bb21b3c0ee81070df2186c0038437008601e429189f70e5903766fd87730bb204c406e817b0bc6189c0cf417b88162b8451391b108a21cdc087884081bb102c4138c990ce20372098c6cf03ba041c02886f9000e010a079c6cf168a189c56e81dd020e1be430d80070086148c3934043a6de0a240984023812e017c0218bb103fe2ca45ab840b0046011e5b58759104e32644eb86650ce231dc5be860b01960f9a011c1ff16522d5c205805f000600046fd8b7d0ce2582464c89ed0eb623d458780f317720f9c38583470045010e04b80130086011c58f8b150eb244a441389d518c6000c00081f31e9605ea023c043012e07a40238a3704262d345b08b051e4e3344aaa8a9e808f07a402180970026017c00180010336011c838816b104e275463189d718ee33440f981e1081657e45c191bb2ac62a7a0f9d58703e63a44085d2a1255a304c07340478dae043410280470ce2042c2058c990c463ba2102cd63058e07cc0fa840b03e21d644138c9913ae275433a8c7718c62e0cafc834083eb2d0c57c8b4f0eb2082c79341f3ab0e483a0f4c043000607a45b0930f000202648e841e98086025c02f8003000207a414f81f70eb2209c4eb89d513c231dc63188712bf258348b388b311d209e414f825f0dae1fdc0868099084e08b480d83471ac207520f4c1d920e2076400081e1081607a40f8ca2308a2102c1438cd11ee646c441386650e6e36820f4c7750eb232643328fdd0c16181c69180e709da488a099c40b15be283c3ac81331ee507868408adc83b3000404c80b50bc6188c5118c37168502d65ac80b50eb241ba04cc09901931a6434e92228087025c00983d100be00046fd8043142e09ec58f8b13162e19c42f180c915ea1d6c0cc8c9913ae2754206840f12c6255c63195f9214e5834090c3410efa15cc2b788a91b21032600180011bf6010c58b8097163e03cc7a58b212a0e1c2c02f8003000237ec58b85e304f619c45898a170bb224442d695c509f213346b290af1b42249c4fd835306a210345f8885b0a7622ba021c003000237ec04b805f008657a4090819b000237ec0dc80c90c4e)) (q (ReplayFast.packedGroup 6 0x1df2006c0510eee0f1c12f8475010239e4231885f13f627f46d48da51bfe09041c687ff052a03e42d98227001a16b2098c45f167903260028b25068e0a940008bbb172e2eb40108eb316ce097c5e187cf148611d40988bad17762d9c3aa8b970b7e290c15289fb13f227f46d28c951bfe032475187bd1faa1eec42f41318eaa16fc3e78e79233a371441f88410c2614b44e087bb0f7a325475184a4823b0d1c41380a913ae275463b8c6317ee1ef4014811c821746743de810a823b4674b0a806881e719c42f188271d7a275c4ea8963192a318c5fb9139012e4674b0a877c819339fc88f40899972443a034cebd221d001600280c9039a000410d821304f601a412983b517c2275463189dd183a1d4c16c842f03fe36e442081a917ee318c1da8347049626e44e6808901f62a6a064c00504f601a412983b5008a06ac759818c80fb189c11640698002001410d827b00d20c340c489d517ee277460e81cd04261d4c21781ff1b721acc1258653011101a600281ff0002032403e821b042601a400f8cdb088a03cc0fb82830a7e04ca079ceb30105032600f804480fb00140de8001000a086c109801f17c227546318f5303fd019e52d8649028e2032002c01f0009013616a832b0ffd001603380690dae11d4000807d142e2f3458f8b29104e3efc3d28cdb13ae27744ea8db912ae307463181a9000a1eec75e919b1d0a1df43538a5f12861ef400585271b5a19dc3868c990a8e05b4326400b904e2754631919b0c26253c474877d12861a9c4ee8c1d1d0a297c3dd8dff13ae255c3d28131065619dc3ff8c99009a05b41ce864d0016151a002c07d163e019c0348b2900022f347df800519b636e40d4882713aa318c4ee8c1d0dae032457a919b0496062a064ccdb088a1e945908db90d6605e458b80b92a0d02168888799020200ae15a8168805300a4015886a80fb019c03e808517620324958806900ce01f40428bb101924f1c0ad804481930d1c41387bb1d7a02a44ea8c6317ee1ef48ce96151e750216034800500fa0f4403384750ea62f843dd89d713ba275464a8dff194e30745fb87bd1d0603cc08e8b0f1b96292c1258527068e0e2c48c8935034a11941bf80851d36294c3a280c9170904765f089d7192a3a0c3de89d518c631dc3a987bb0f9e3af441f86c1068e466c6288d5c81e72f844eb8c951d061ef44ea8bf713ba307463b87bb008a1c5c12f818f14960d1c79680f315e604740418c96823b14fc0c940f3868e149c3a9811d01e5064e2f7825f0e2e043409984451496155c2d08347119a226c1c5851f049e0884435418f84be2f844eb8c951d061eec23a8be113ae1ef44ea8c6313ba37fc63b819a8267079c1e3838080fb001403380690dae00040998bb1068e063c0c48b0513ae27543b68ed7217a31dc6318bf711b6585451a844507961eec79d858529ea155493983eb00fa0fb20c7c133008a01a40c78133000a01a400080b9079504ce03486c7000a0f44022806708ea1d4c5f089dd13aa30745fb813303262c3c6e5824b068e518c07c81a506fe33c20c9cbe113aa318c4ee8c1d0ea61b5c23a87cf19b636e422281b9033e064c06341b999b61d4c3e78db903522f844eb8c950f7a275463189dd183a37fc63b87bb234e0d1c2308c51156e04c412589cc833f06a456689cd08c22ada0c9c6871ac650bc115932e8267019c5f089d7192a1ef44ea8bf713ba307463b875300d20014022871704be064c525834711b604cc05c80c715e62df46d787bb012e155c08e951e8327097c5f089d7192a1ef44ea8c6313ba37fc63b84750326031c13f87bb234e066e1a38c510261064e3d2825f0f7a1d4c23a80b91476236c3dd8130831f2ba4063852482670004a0140978f7a1eec8d38526800b001404b8b28800b019c03481330312275c4ea8c9518ee00146318bf70f7a314c59b8af7031e3a0c3dd8527239e092ca3180891682069485390bd0ef9063e0c489d7000a2cdc3a98af713aa318c4ee8c1d0dae2d043e78cdb1b7206a48e7824b217a062e4e68ab6831329245f08b0482670114033806904be04cc59b800513ae209c9e3815b9d66020caf44133a39e11d43a98be10f7602a44eb89dd13aa31dc0028dff18c61ef46298b4102631d4c3e7919d0215040607f8561002d031e3438fe1017d02e61e3819281070f1c0f3813080cf00045918bab00d2020c18695e51612031c02289dd183a019c57691590c5e2d947f090090d0e1a6434e922f1b623f0c5f98bbf0abe30bc8ad8bb280cf00045df810d00022eac5918083061a57944ea8bf718c6277460e8ca713ae255c63b80c716121d6c0228a3f00d211d46178bb304b20d1c1258ed728c6236c8cd9615011227342d386a70efa2b0c45188790a4e09cc13780270a360834287921b0e8a282c52a8101103a20f403380b90ad9020e00f8001177e00040348045013a0f1c0f38b23175604cc7598d6328e2020c03a8339104e2cec93984a713aa1114631856b101504ce000809d078e079c52a81318eee191434f409d95da45643178eb316c901a6034809d088503ce2ab8533119a04c204ec069000211d4a1580f3013a2c6c5178b91172a44f4580935b15ca2f841a383e11dae518c4ee89d5015230745fb838f01fa03ec1bf8dad1d0a1c346f1409d88ea03cc316809c82630884706885a823b) (q (ReplayFast.packedGroup 6 0x277460e896f2585002600f83b316562cdc50d8b4116662cd43fb87030e9a209c3df89d713ba27544ef8cd112ae3074631898b0f8217e473c8c0b0cfe326418187ab07ea05cc0b6807f0d6e0024604407f80020f041bb93eb0aaa07ba031c68f189e1402022c827193227744ea866b0cee30746318b91145e2e6c17b8b8e80530ecc59b8a1b16822cd43fb8158803f0d64000401b8af6181a002c6750cee1294553807e80030004002801f054a290c5928b5322e62eec5d68bc306b61f3ca188617068e30dc00d91b10f4a117c4208da1188217dc1208bb5167a043c332820d16f22bbc505942e803f00040029431008a1c5c00f81ff16522ec45df8a4b16ae1d4c924840b068e27744ea89e124a2326485d80a91bfe30745fb88710f7a49543dd80970a66149c74288cb0efa0884125858921a5007e002943100521b5c05c8089003e02d406480b5003e0014a1880890172011438b80b7146e2dccaaa834719da006c31388f51b4a03441698d6900c62482064c00528622d345a2875301e606e205ac01f000a50c404480b900022eac51f8b5102a22dda00fc01f000a50c404480b9008a02d405b8a3719da006c66880cb104e40249e340b7800a50c4787401f800a50c404480b9008a000451f816f003e3acc6689471104d02d60029431011202e4022802900020b345a68b5120d61d4c6dc811d0d661a1c1888f970229025e6dd924d02ea149a014c001000a10c401482a514862c945a9917317762eb43e78617186e006c6d080cb0bee19947f24029800210c40029431017202240148a2f02260a82014c00108620014a188089005202da044c0050002109c05a4029812e00042188005286202e40b7818913ae27546688c9518ee318c3de8029140a042475186bd233a022204bc00108620014a1880b9008a3acc04b40b9800a000458f95c519b62c8a04bc005000210c4a189471104e275c63b8cd1005204243148286803f00140009241153e2d42002c01f000901fe46f9514809b29a4152402185620fba006c68901d10016002807f16f200045dd8bad001a2c94010804d16160e6c0648b6701720a9433885e317861f3c5218347049642f406c8c8f1b521c34387846301ae1afc3be8be9012e03444f689651886180c288874481af0a943388bc30f9e290c41f841313f610443dd8c43094a43cc30940c9800200145dd8bad009a0e6c585802100fe2de41ad8717001a2c9428780b90bc62f0c3e78a43054a0d1c12590bd01b2323c6d4870d0e1e118c06486bf0bbe1df449c818b012d032615286710bc62f0c3e78a43107e104c4fd84110f76372429989310a6102e60008005054a3c64056c083015a0ff48ad40ad8106013e20d828a809b0084002807f00022eec5d6835b001a2c94152804d1e322de4577856b010641c42f180d704be2f0c3e786d714860a9423a850f068e036406486bf0d8202b42d386a70efa22e443c809703ae013c4f689e7114a2a6c07d811e815b09442308da881071b1c0b485010b0d013612f8021000a01fc5bc800117762eb41ad800d164a0a9423a810d01060d1c5b3804d01723c62026c755054a03645e187cf1486178c33880c90d7e1b0402689fb13f223d46d28c4312963cb474287bb015a3494af9404d8eaa1f3c8ce80870d4e1df4477809713da27bc4b28c431bfe0e7402680d10a3a180a064c2a50ce2178c06c8bc30f9e290c41f841313f627e420887bb11ea252c2998d252be602aa03fc00500020d6c5d6800d17860a94010853f00fe2c2c0718f1900022eec3e78b25019248bc1a3824b051611146d440e3800200145dd8bad00fe2c2c006835b004214fc5e187cf164a0a941a38d63049636a4222828b1e3101fe0068021000a00041ad8bc317762eb43e78b25054a0d1c03f8f190a7e03242b5922e8193182c7ee8ccd2ae60fc407382b5255901fe29f81e7078e358c09983390462475422285c92c6a21046d489fb0482369414782570246186caad850b01c50086002800117862eec5d687cf164a04c4152400d819218540648001000a0034a0d8b0b17862eec5d687cf057e008459282a5079a0d1c1258da9088a042c3c087a5176a05e418d8e3d07da01fc3934179a2220aec18383f31c7a12ba085c005164a0a94000900909d6032c66686070cca3e441fa83ef14de12a2064c001000a0034a0d8bbb175a0e6c5858bc30f9e008438b82bf172e2c9452182a5068e092c85e8da9088a118c0648b7901b2187412587cf021627ec621904b1b5a1ef43dd870d1b9205e2085c7cf1b8a042c3538097126e062e4f68c431709032600080c90f021ca439389f709da4e82064c005164a0d1c00082a5201213ac7f080cb0cca3e441fa946114de0fbc78c86ad0e5e0b8c892400d8192003430a41798cf21eec0adc7cf094a149c299810b126227ec62185311d0a22ea006c005172e03245bc8953000a0a940008bbb0f7600141528a43164a00045dd8bc3172e00845d680c916f20d1c00680d9021a11d40ad89e718c63a5c085415b81b219e43e787bd012e12943fe810b13f636940ad8d1119de1aec309825108c20e2a0adc6bd29f21802085ce7902b5003606c825f0f9e11d400689c113f21eec085400d8a1e036433c87cf0e2e32543de80970f7612942998931001a056c4fd8c431d0a22ec4ac85310e1a37220add19d1b8a) (ReplayFast.packedGroup 6 0x2e745d38b4b166a28cc5b88cdb01762e843a48f3728ee187c5c7800116e2189c0688ae6805301140648f81000600a45d88b7d16822d5c381874d07f60d3c7f6882713ae27544f08de1121200545fb88710f821eac1ed83dd187e3b12014c001008a03247c08003005201b451b8b4d16e602e43a48bc71e6e51dca9e85d9016a02dc068c825122102d636b8b4d07f61b1c05e89e71242475c037c1f908f901b602280c900521d3441389d713ba27546728c1d18c62fdc68387c1016a01b405e40299f022cdc50d8b2b0e9a00a441387c121a227744ea8de1183a318c03792c2808b000c10981bd03fe074c022822d0e061d3436b834f104e275c4ea89590bc602f2064c00301921b5c0688b9d174e2cd45198b7101b2275c4ea8c6317ee02d405e40d98002209c3139477004a2b9a05ec45b069e318c5fb80bd15290346064800301b22ec45be8b410e061d341a7882706061ed44eb8bbf12b2178c06840d980060364071c00116e64744313802515d1028659b845b069e318c5fb80a1017b445465f80bc81b3032436b80030e061d343da882713ae27744ea8ce5183a318c5fb8d0723f217e406c82f901c603a422d85b681d31d3441389d719ca341c17c830301a3034406b907081cf049c127918481c73d341a7849281b3000c06540d780021b1c42781e707860c2c37d40d180021b1c181884f0bb204fc0c386ff012a128418540cb80022cbc6118627004a2b6a064c001000600d205ec96f156d02ee66d8237104d02e61fd88271a5227544f08de10d02318c43887c11df637d44ed8fc108f5025604a83028153188c2034095ab0e205a004c1290c3e0e7a001c0030012084c0de81ff039a0ccc9c9400980063cdc41389d713ba27546728ca7183a2fdc6838009176255d45a08ba7161e2a343da8475069e1c0c12587c1182a0a9c1c78dad12b211642cb84bd01762b0c35380bd10b500260018f37104e275c6728d0713aa2fdc6318909192a002404a8cf9019202e405a80a923ae0fec31d846c819300049ab87c919f21acc85186870c0e0c0c08a8501208630c462e84330452499a04ac0031e6e209c4eb8ce51a0e27545fb8c630012032404a887b043202d458280a123a60d3c5f691851dee1afc88a81b5048603ec3be8f2f10b9025600080c908ea275463189dd183a329c79b83b3166e2bdc59a80950fee4b5c8fc90a704961f040ca813f15b62b0c1988b2c8193000434386c70c16181c18181150a02410c32e8c3118ba4f1411482b31fe502e679b89d719ca341c4ea8c6313ba307459b8b3516561efc8fc87c1068102564ee8c1d07662cdc57b884f185e2ce4ac3804b02321dfa001c0090006084c0ff81d30e061d340de82d90dae209c4eb89dd13aa30746318bf72ac217e41a78a95230a25bc4ac824f04e10226000822f044a48bc3a0407f80020cfc96b83c11336398466c85d70d324b740ef8d2b271245ac14840038002002404a807f21460224a3b806b058e01d49f58c5b1f02000c2b18bb08007251405480b7173a000c4f689e71b4a318c8c2873726ad000e5198ca90cee19d40018302816f0fec3a68ae9069e02dc47e892314a23bda05bc3fb192a242465483dd0e3218fc4ac40a9943e2d3417c8b4a8113002404a807f104e275c4ea8ce5192a24245fb8d0701522ec45d3834f1e5a1f043da8bbf01124ba45ab824f07f632a43d580048113022400040a9904e275c6728d0713aa2fdc6318009012a01fc43d80b5173a02a41a7845b0f56057205ac21905f2429c7f4834f08b646148058f2d09fd02a60008c6321462d340508bab0782213c3598c0515090256000825f07662cdc50d8b41166a1fdc0ac8b2b01134b5c19f80890c0e48bc181842b03420a12044c0010e9a209c4eb8ce5067e0f0438184cd0e460c0c10686e90522410c120895b13024bfa03fc00104be0024343916f00fe02245e3813928ed022600086870c0e45bc363882713aa2784631887101122e9c3da8115177e04e482140898dae0c0c04483fb1df6276c6fa844b08f616641798ab681130004343860722de1b1c08a850120864fac09c91cc80ff00241d9802901da2caa004c04500123cdca2f89d719ca341c4ea8bf713ba307464a807f01122ec45cd8ba7161e2a34381834f0f7e418c3e08dad182a149c2cb8aaa81133cdca2f89d719ca341c4ea8bf718c6277460e8089173a274c5814089992a1f040448b9101421efc8319123069e445435d8d5c81131f0403689d3160101fe0008f3728be275c6728d0713aa318c4ee8c1d166e2d045998b350f8239e46e28c0b0cfe32641fa840f1656438cab74045842606f40ff81d304120ccc3a6882713ae27546318bf71082448c316900a8013097c0048029008a0004a3b81af14ca1d345d883fb17222ba4801902e808b00041fd84751f02209c69489d713aa27846f0866519ca318c4388d0708f611f416b85750a4e295c60f4009801201fc04480450e922f1ca3b80950b9d011641389d518c601145d38b8f08b63232022c82713ae339468389d517ee318c4ee8c1d008a100c20280a9176210c4381834f0fee1efc3d582a712b214cc2ab8a5f137640a2054c2f917221adc050407f80022d345a58b571f12287c3a6916f069e199403f84051931025e3478cd48113000418193eb0aaa5414031407f904e1f044ea8bf718c6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c0808b166e2d341fd834f01562dcc33890eb1fda28444f3890702ba1e4454840ab800237ec5b0862f15d2176c58291d31e4d022e0088f81005e000c05c80b701160fec05580b5104e048c4f3892121d632a45138b7528b20b5c33b834f13f2076c85740ab800202dc1fd87f70e2e1e0c66e80ab03322bf41a790eb03da279a045c001000600447c080b9016e337404540b7816e000205cc0111f02000c08e813100021c5c66e8dfb008e209c05c89dd1446284c6538d0a8263000450d811d00223e04017800319ba37ec10b8af7008e2cb44ea946321a237dc631881f10420d441a983870fca5834613411d800200447c08003016f2cac1a7946319ba2be205ac44b13ae27544f080b5192a318c4388ca9214e288410c956105ae15d497e40ab88960fec4eb89e1016a325443890eb1952289c05b408b805e004450d8b2f042e2bdc33885e313ae2754668875b1932258c631840d081e429cb0695f90682169c4d88573115a136c0a4402f802200bc04580a19762292c5a08b57177e1d4c54b408b800200bc00880031f0210ec0458a37166e2eac5478a97031251c4759929b2bd1022e000802f00df00447c0843b00061c5c66d8b3b147e02e4a388e750eb623cc584929b18d100be00080110006022c0178bb116822df47c0834f28c62c3c311862716d64a6c579406d88924602017c01100da2d3459b83fb01162dcc7c0802f0dae1b1c05089e71242475c23e86230cca070c9038b6080db00447c0802f0dae022c363811d01561d643ad812313ce248403689f900de308c8488f2b16862d64508834f293901be0088f8100061764098813307f601bc654413380022d1457c862725362b72098c001165e2bdc313929b15b501b69ab8a2127fa1f94714806c8247318c5fb935727fa1cdc279820e823b000401786c700223e04045800319ba02fc4fd8da519a2048c41387490eb6471c31392cb0bb2003456b81e300ed02fe36386d726ae33e465f87c90fca167c3cc8797156e15542ad8195002e49fc15781690bba01da055c01100061c5c41389dd13aa307463193ef01561c2c6bd8a210bf2126a055d48f16722d3c51d80b8805f022c9a38011011600bc08e875b015602fcabc411d81163094008808b104e27545fb80bf21ce187c09140bf8002000c94d86148117000400180bf00020044001808b17622d045cd8f81069e18b4a318af30bb62c3a045c00301161d245e980ab800200448e3802e811700440178f810552000c38b882713aa318c51088410f922bfc1078ed501722d3a017cb37169a51547988b908023004410981ff0116000400881ff037a084c0018cdd039a00bc116802315920b2c311804b03ed00be0018113000200440018cdd039a00bc0ff81bd0426082435b89d31b4e2a52017c01103fe084c017808b84360ccc66d406781b2110a017c001002207fc0de8213000633740e6802f045a0d7456482cb03060592017cdfb03ee044c0454011800600bc5d88a4b168204740088bbf17c21d4c4eb87bb192a255c3de94030f0604c45be86710bc62ffc81389410a660d3c796913301561c3c0a380671c56485a098c43101e6046600090a32aba038c08c8780802300040178b41000633740989347161e2df47a08001004a012c0084131805e000c06c81130cb5047608e802f16822ec45df8be113ae3254001813116fa409c52587bd0f76149c1a789dd183a04cc5b58151161e43cc874415188621b1c09a86890a02500a09ac0012516311a099c001004a55a2098c001086202fe188868722de02fa08ec02f000604745be8215268d049e8a58000823b044c06c810b812e2a02071c4ed00ea01ac07140e989d23942071c001233e5572068c00109da139439280e88197038409a402f8002000c0178749019600040178749000633740238bd3004a014c068804b0261032ea388bd3004a038c3a99158817b41e4584404782d62d843b78b04805f032c41389d713aa32546318bf7008e02f410c811d276e1afc1a7845b17da445477b810b10163f8c30986a7070a03ec3c185e317fe00bc0da411d800202f402380cb00063374068811d00a6049c8388131909e1dcc2ec8519154614d419b8298824f012c838412396e63d344e4411f8002012c03b8235253a13bc8b1941680971dcc09f804a823b209c4ea8c630432043408540d1806a000205ec82713aa032c06886d701790456000807703d64b2c94e865d0a4251ba085c9d517ee318c1f489d681cf0ddc00040d1800200d4023c001104e032c001810b008e428c9568075046a10ac089811901a22eac51b887a81a3209c4ea8c6317ee275c07381150c5e034208cc00109d63c14804411595aa0002089c00121464ab403a842b046a213c19e8bdd05d2256ca0b82cf1e0a58d439486051a5629b493b404793aa318c02382f4821f362c00040478002000c06c8cdd008d042e00180d90213025c05f8a8081e7385400040d193a62bea065c0cb01a2000a074c08f282d036600083c32681025e00084eb2012025c78240d18002032485192ad046a10ac32f8adb0c5e2cb4275929c81930004599862d14722b6a05dc357101902e666d88271a5227544f080b518c621c451080b785ae15d468e40b588963782036c9db09f5011662e80008053000434785550c7a07bc1bd4003800601140648f810052) (ReplayFast.packedGroup 6 0x4343916e81970094008800307a2143c06580790342292c5d391ef16ae2df44eb89dd0bc619c464a8957183a1f048d487bf01a62ec454685a1126a1c0c4568d6d12b212ec63f41a18a1e1fdc0b2c0111976043479b945f0146275c4ee89d519a233946538c1d18c62fdc1818d070f0605945a58b03173a062e125960d2336429c2289107244e46820b2c0111976326416d895712c604343df81612c1a103c06992c310ee55545828aaf004e41844204161803e0b6c00183d1168a2d3456385e32336429c604817702da1b04301864d01270d143be407980020044065804101de0004001860b245e1a7434c830308420ad41f581b700f20fc4049898f02c2157a051cf370ce20ffc33a8a2715fa2dc40518b73020b1f048ba83408197000402080030606033c0be868902d2457474f407186060fd4015c0cf005605f200cc0030002199418180cf003100ae01583f08083010461280250082032c00080ef0006182c5e8858108aa510427880711dbd032e0208c250002000c07780a900021a4c347830300ee033c90940a9a2de0002020c025000601049a380cb00b5010601280a9020a017c0088cbb1e6e517c64c89d713ba275416d8ce5183a318c68382e700824e1c30f86c11b7a2e440a2c40f2585041600180cb800203bc3058bd109ce0c0c8ae8455288201c40c29573047102a600880250006016c79b8cbb28be275c6728d0713c221c44ea8bf718c6277460e8dbd08a234346f08cbf0152068430f9189171e48ec5c891a1034e302a054cf3728be275c6728d0713ba307464a8afd16e22dbc5b987c10f7e0924559405b800203bc8b7860d0d261a3c26e8077288208a407b9212804b0004012805b18b608b40b280010006016c62d802503a60f1402887790bb224440a28537098a0b2c21e8db3020a032a02dc02504120b04000805b004b00040128c5b0152325ca3b800118b6097c3fb80110316050c771882713ae33948e88d0702b102a600081ab004b0094612801101910096000801120924d1c3fb80010022412412f80a9004905160ff80111222109c10984f90289040600088ff019e05a400cc0190202155476641af8d8e19620d5cc5b030506a600080cf057a55cc151915c83431fdc054cdbd0c3e09ac5178b8f02b22e42012c0010022412412f8b45144e2dc41d1815916e500460008003015200440d0802500021064a58805707861e0404f41a593ba30745b58afb16c230bc5b140a98002000ca1a81a5015208b205aca55016a38fa0d2c00100060044a1a879b0153000400880a88343000421280028023068400880570002000ca1a8419184a079c42781270a56041c36641a18002000ca1a83c3083200dc9598c24833f000420c81fc82d726b400040a382d62d1201ac41f077610a2001c003006a3e0405183a30875066e3a992b0827b2bf41de8ae0806b000c09e80351d6d04f6000813d006a000c012819b0c460e9c57d419b874e2bf204fc00103ce4b2c865809f2b362a2a054c025015104f601a80031d6e03a651c8000816b188c7844035816a066c07481c720e2000c01a80b5033603a41ca81350146050209ac0010466079c09a872f0afa160427186f9027a58d415c827c8337000405a80a30006063c1cf8037015102d601a80a300060e540ba818f000208cc1bd80f1255a10ac05a41938c4e0e7a01ac0a3000600d40c78a8101d300040748c46831f0ea421440e981d24a2a01ac001031e176c01a418f8002028c01b81290c52101a0c6d17f000105be0e683bd04a5028e051800302de32ec1d0817503170e8465d81830746050a0c1c00112221de4412417598b600020b7c16f02e905e61d1829e82eb09ac001416f8002000c1d08cbb20920e8c361416b87722bf20a7c29f0772073209bc7970f320b242aa855b298a4bb2064cb6d0001028e05180c904a6063405180030192094c1de81cd0dd2028c22180c9814600440fb814f0146004406040a3800203244278003072a028c75b9345004a079c02b8137020e1b3419b84b1095e0fd494584450afe4262051c0c900060e540ae807f01461ba496440a387522b8203fc00102ba0cfc42790a3011201fc14893591572077c05193ea82bb0004b0592b302ba06fc239928b0bae38620aec00104ee4aca0a9c93f000105463b98e6a81930004064800302a23adc01292a882a3000401a800302a228e4540415180020cfc1ca80250ef2530c9f585d509ce42cc40a86070c1a1f24332940f056d03260648e66829f0004311862f045a4b5c1294147ac1a01a20a0ca550f4a4242099ceff000104c6000929d1e0a02bc30740bb800245bc30584390c0d001633b8675094a02ec002405f8ce2017a062c0010b3e1e5c2aa8799024601dc1c482b3018a0df2091c59f029e4c9c0a9411d839e000206ac0010cba196407a814f0aaa478205cc1410ce60fe406a40b79962000205ac00125ee08cc1e08bdd056d02ae759810e81430004077900880b708240d7805a81330d3c762838d01fa0cba045ccdd000100be0e48c24802300940004003802200bc10981ff0602000c04c406f9bf60632001c001005e00440018cdd069500be008808b01420004045802f000601bc51b8b37175621ec4138189196251c2037c00100de022e00080110006022c5d88b411f020d3ca318cdd161d022e3fb802f0022)) (q (ReplayFast.packedGroup 6 0x1a4c0e3812100ed028675780da8013006421880090142004465d8019045e27ec66881891d560a82117c011003236f422888411fc6187c7b040098142002405b8c248143002400c821101de02840e4860b0f021a4c0f64009845a0064004422d8022006400180ef0192182c306858105c206d40e38aa11a9900061b0800084573ed40004229861600020afc15f0001089e15b80008297052c00041c983920002112c27d0001088664e8000843f3984000421d8762000210cc9d90001085e96b8000842b3b3c00042118bb60002107ce570001082e94e8000840f44ac0004205a4f20002101d2b5000107f6aed800083f329cc00040cd819a00020fac319000107ce965800083e332ac00040e581ca0002047c08f00010386070800083df428c00041edaaba00020f5d3eb000107a63048000806f00dc00040c38186000200fc01f1801078e172800083c34b4400041dd9af200020edc01f158d076647f800083af265400041d59afe00020e7d4350001071ea2080008387499c00041c1a51600020dfcbd1000106f6a6d80008373007c54341b5a2ba00020d5c42d000106a68af8000834f3ae400041a1933a00020cec891000103c6078800081df03bc000419997de00020cbc01f077d062e00f821e82fb0df4000416186f2000206dc01f01b5053e2108000829b108c00041438832000209bc3750001048611a8000818308bc00040a78466000201cc225000100be1e08000804b0f1400040238786000200cc0250006006401180cb038e000c00c808b004a0734109875b004607fc008829f0bb206644ee8c1d01d60d52011c0250032008c05080c0804b000c00c8025005e2dac01c862301962df2042c2a9019e509c09b8d4d189e1e54331402f804a00640458047010a0094001801901161c5c3fb802f0196004465d882713aa2fdc63189dd183a01e45a28a2715fa2d645b980b32c1a466c1259265182a207c1a980a680f3188c03c40cb800203bc5e88d6309da501a017c085004a00640178000810b000c01280190116004465d882713aa318c01c81a1019621043e48085048d032e36b8cbb104e275463189dd183a000c22295550196558c24c81f52a921f6c13040cb819e436c04140398022006401282a900723092059c451168900e60008003011600440778568804b000400c801100060f4465880a1197600942ec80390166292c5878b5716fa2ec412585e30ce21d6c0cc8c9913ae27742078957183a03ac5dc89cb26ca3a3c3c28bd8816700040598039004a176436b8019196200440018cbb014204341e890ab0082178c33880cb024227ec4fc8a0112ca369464a895710e244e48d482d701d6050c3ad926517521ec474785a1114e22e40a2848104ce48e4883414583aa06740cb8fce8287255c00183d1160a2c1c4e589cf1d1e0d4c61440eb80021dcc65892cb04b203acad4815125a2561c03b814d1791048600080191962000c0598011019600e405080410ce242ac01285d90dae32ec3b9810d07a2583465f88410f9203ac11f8ed50eb62ea413487e111661df4454812113e621c48c481450286279a0a2ca192239050e4948bf703aa331c2408c7f04ce441a090d60d0f6608ea075c001284e4b2c9be4071803e19c42f1800307a2275c4ea8cd112c632544ab8c63227243ac8d4960d05b601c2065c451215502ce0008011003232c465d882713aa2fdc63180390142143c38b87f7021a01e45a28afd03162dca03cc01f104e275463189d712ae32544b18cd10022043400183d10bc619c489c90eb05b6017cb0691a900c201c665f823b1a3a26c42b9856f0c060d9c0598ef880c3209c4eb8c9523522754631960d21d60b6c2f1867112c644e44ab800307a2114caaa90a70241017e00f89d7192a43ac16d85e30ce2258c89c89d518c6255c668800307a22d340b08c092336429c03086c10efa244c20a4039804a00e400c405b82d205f201cc0010bb21dcc36381e32b524b2c03b4025803202849a38001004a006465880a1007201067aa8afc8073009400c80011962187c7b340258002006405080030022009402f82a9196232ec3b988271932275c4ea82db12c6325463182e70bc6187c89c8dbd09ee583422886bf0476210487b87c90591009600082a9196200940d480cf02a204dc0708f452b0d009600087732b524b2c8ae807702aa03ac8cc826280330064020822d0022074c012814f039a42b44ea8c6313ae07fc17d829f021a109c65f805b2c1a084cafc870321a2169c00a803880b700440a781cd215a275463188410f92277460e8001039a004414f800304260d5486881a9019e167c07c927a80830004008801903a600940a781cd215a275463189d719ca07fc17d800301de010421388410c161f245e892a10d321334a20820d241e0f8c39140418032030400080ef002200640e98025029e073485689d518c6277460e81ff05f6000c020842710821f24950920f06a90106001805b002200640e98025029e073485689d518c607fc1048427191900660658079192e01e4008802501960c5465d882713c221c44ea8c6313ba30744eb80410dae00640388c9905b63b8c6728d070022050c8e8960d028901c6008810d0ce219dc1ff8675144e2dc43e0960d0b4212942288d0d117221040ea8cb480330c540088cbb000600640388c988343) (q (ReplayFast.packedGroup 6 0x17e2138cda806b00640e982130e06007410d8003085e02f40518caf0399007601a801d00320a7c0ff836d1c150076001814300be006410980350012094c0ff80bd0182014c1aa899f19ca18bc0fb81ef00d6007419e84cd09ba0f64106817d05d20ac404740c18146000a05ec0190179017e00c803503fe0db402f8e0b053d017e00c803503fe0db410981d30012017c0e6816f2995017e0018143006a00bc10a816100be023a01ac0190012094c1098035053e0eec41389d518c603040e6800904a60a7c1dd81ff03a6109c686824b21a21acca1f8cd6818302f400181d9245e07fc213860703de21043e48e91008902f60048442806b006401a81cd0426000c125800902de11d405e81ff0fee074c12982d907a242b44eb89dd13aa0dbc4ab8ca7183a318c66b89cd00aa1a9c309893711d201cc82f820900921adc64683650a06297c34d40bd8112000a051c21503d61a641104021a41e057c74885c9043203c4016401980320c0a00ec1ef00d605c40a189730c1a141c284808f0b920074010409b801204f45be818116e50256004956a810704e426740198012006421481930032020c0048429000618b43178129080e07bc117806a810700640018143001210a4316862f0252101c0f7806b009e0ad42e483f1217e2fca034c0d30ef9006603480950106006400484570146326416d945f13ae339468389d518c6277460e9315081e02bc05a809b2ad502d600495e8815f00244cc40a381464e3a041c003019e02bc041814f1d3d02be00480690c2902560018143003201a40578223109e01e400480b5027e1764ac38017012a1bfc7488bf30942030a05ac069001241c2057c0090c29026eb0692c280d301a40018019015e07bc12c809b0cca182c303804514160af4a138137036d02be001808900d20064004845728be275c6728d07013619ac33a8b4917222e3c58081051735026e00c800908ae000c64c83f5267606dc55081c28113026c06781b51cb60fc41af82b5015d01ee0a181f508d20802034c003033e00640048eb728be275c6728d0708ea0f440348665193201cc86f807b0f7e059c0dc407382e201cc196407b8012000c540845500ea15ec2c08db3040901ce427812e80d3000c303860b01e2011474882bd03ea561a022c221008a01dc15a85a2803300640048069032610a2034c0690032097c00487f707424ea44eb8ce51a0e01cc00493150c4e2bcc573815915d101ce0048ae1168a2df45b8807316e5019619f8065007501e623382bb040d01a6001801904fe00243138f6b02ae185202fc00303d207ac10a8143001203b4347855104c638f432c819d0da2172200cc0190f6a2e7451987bd0fee0c0c12f80090006063c9c58ff919b611442318b4b00be3af42dc800a803300645d58ba100d24e2a039c3bb02b101a651f800915da097c0018d9502b22d44316802f019a069c0448b9480330c0c00c8009006a0e8200cc82713ae339468389d518c60c0c00181d9003200d40348b4d1762114453a884117221f249178e9118260872034c0030606209c4ee8c1d03b2097c004807900f62e9c5798703016a01cc64c83f50c5a01a45cd407380e60c0c332866b173601ac1108607208636ca05ac00915e601dc07892a1200901ee4f0887113aa318c181878302b2114453a8de105ae2e3c68e81ef229101e6181882713aa318c4ee8c1d00122d5c56e8b4b214e1f0438180551816059c33b807719320fd43168b4900d34a840018d4d057a023c27085531c6e36fc26540558d82118c4214035800607640048143005e0cfc10a81eb0432089ca1384e10aa6132c12e8e530a0e172402a821f13ea0a5a00cc30304be0024001801917562e849c5805f006a28fc0ac8b5080bf050c017821503d607a410c868f044e16ec99d830909c23a2200cc003001204040ec809b019e06d40f5807707da03c434981b08023032c0e4400980220064004805d82f2086c0ff842719b6084a004c019016a0024013c19b0179002600180110032002403480cb00ba295405a8cbb104e275463180270c462d145b995ff16f9017628780278006004400c800900d201ec08680cb016a32ec02e8c99104e277465380c10bc6275c4b1913913c221c44ab82db0dae01e43dd805f081e14cc2d088791172009c0a2831d01c22ec46c98b0e81c3209c4ea8c63028d017e008805f16ad01e60018019001201a4065871700f22efa060c2db168a289c5bb8afd16e6103c568405d802232ec00486d70032043433886750cee0ffc4158a2716ee2bf44798dfd0f7a0c8c4f085a110e222e402e40b58006006400480690196009405380b70406075439784e3283e03846d9814080f71b1c166807b0d1205a40da820302423ca40e381b7024a0ac430d872f098a038203dc6c7035e197407f86fb0dee05542bb859d036a080c03b8017025a048415681e305d101a600c8bc7046608b4008879b0ce202d4287807b1976326416d938b00322f1c0088cbb104e31844ea8c63239a0594b06840f00d102d600c80b480f700649c58233045a00641cf867100060b845e38009002247342288dfd074637844ea8c9918c60fd416d8c612c1a21043e48e9100f62954034d19d00d101ee01282e103ba058407391af01c2030403d42338006004400c800905c208c6041822f856a053c6a641898d1e) (ReplayFast.packedGroup 6 0x55a013c0030042085c5778b3d109e2eb45d187031786029422d802716161d441258fc71202329c60e8ccf1b5a2ed43e4827516ce1dfc3f98330804f00bc03f40218012002c001801b08ea2e8c5e18bad0fee2e5c33586b7006a009c1e8814300422de42f1861d072e25844f389850f7e43ac3e081db02e605dc0b686e30c063f3c38e895706de27e473c858c8043000c5cb86b717461c0c01b8b0b0ea201043e4802080833b6c41f403782860084ac38469033206b40ce40278006006c5cb8bc30d6e009c5bc85e30079009e0018b3d1786006c5cb8bad006e2c2c052802715de06fc05481ab0b02115201bc0090016000c59e8ba300362e5c5e186b708ea2eb412f80a5007a116c54a85eb0bd227ec4fc8da5192a1efc83187c101a61294482880d049e3b141c98117032d00d60018e930011006e001801b0056000c01a801b17862cf405280371616000c5d6800f00062e8c3a8845b0e06035c5778fc7120230746d687c920e2213c2ec81871efe05a201bc003001e00d400d884f005e08a40ae86c70cba140406a93c503820582015c02b001d00d6076801b8012006c0cf83028053000c007401b80062e5c5d68ba30e062f0c59e80a500362de4020850f006e2c2c3a8824b006a27ec4fc8c43129632546d687430bca00a43f189788083000c9fb4037806e1852014c00300122e8c3df8028806b0024001800b17461c0c3df836f08b6448c6e288430c26177c49c802913da310c4a58a7b207a33d2014c0030012002c5d19027226d006e00180a5167a2e5c5e18bad00362c2c01380e915dd009e001800900162e8c3a8836f0496116c1d28fc71b5223f46d287e3192a27ec3e087bf20c6448c6ae401b8006003c017802903d5002e0018a4280130a94001c0350006002c013801b001202d43a9809c800700d4001800b008200240bd80b4800700d400490710036002c3a48d230036029c005874900061cc426f84e902fa0394911400380161d24001814f029a0c3a01ac01b001600d4a388eb3004d00d600d800b0e92022c5e98046803700d400d800b015e1d3405a40358016074c3a6821280370c0c02f800b28ee3cdc5e3800303b200d415e82250f3e06dc0da84e7003500d60058749000625dc01a81b500ee06145308e5b07da137423881bb031900d627385d5006a183202fc00b28ee3cdc5e38749000607a410a81eb0432175401ad0b3011d00c6275822b04163eea00cc1b5029a038a005c0090016094c03e800b03fe0024129821300620a7c1dd801900be086a00cc0090016094c03780188063002c00c8003034207341098031043610bc033803526ba0b2a01ac00303420964099809b03c203440f940318016002400c81130885002e00580090742002c00c80030012068475b400b806a002c0189402806b002c018882713aa318c00c8003101648540d0803500c2189c72340618032000c018800b104e2754631880b242a06844ee8c1d088a01844f58119246d0186001800902860684103819914de055403080c701ea04740eb80f702d201dc2a881ae80c30afca42400b801602540188061059a002c21880190012000c08c809b014e3acc0a7872f1f9205f2030c0310016000c00c84310342046404a4043815a08c2005c031104e278443889d518c6010c0318a050d821afc00580750f7601c419a95f7010a336c03080b28017010c018882713aa318c0318a050d7e1b0435b89e110e2006403287bb00160cd4afb8f0f010b55541908f3a8017209c4ea8c63140a1afc36086b7003241ac5a48b4d143e1ef4005825f023101960019241172a03744204063808600c441389d518c6275c4ab8c9512c6006400183d108ea068403180650ce2178c875913900ea1eec75e81b902ee05b431180b50c06485c66d919d08c6024a032c82713aa318c5bb8b73144e3f8c75e8cdb233a118c03286a680c7006400181a1008600c4004811901562a02021c031104e275463180630bde010c0428074811b15542dd8db30cc6152c07b40858bde002498a95ff016901d6004915880c7010c0318b7716e602cc66d40638006018c15d82a3036a4cea021c003015a010a032cafd00122b8441389d517ee277460e8acd195e3a143a2870d10b603ec39d406380060d7c00c8009012e018c0c491650261010e00c800902161852018c0430bde00c4413801900ca025441389d518c601d4313800915d23594575407593aa318c4ee8c1d13ae2d3450f8b4f27fa1c2c6bd85f908c607ea038c009262901962f787f713ae325438b80090006017487583f5029603d41f68627262a1114038809480bb509c04580cf005602141af8c4f0cc615ec0da404380ba00c441389d518c600640048003011a022c0328053079e01d4021809b83de4ab203ac075024206a2046cb7d01665162032c01900120422021c00900850176018805c80b707bc02d81f080bb002400c808b00060f3c12c81e100ba41c43b995a902a207cc0da81fd00ed01766fd81f1150203c402dc16b02424ab2018c8270032000c0d0805b0062189c01a40318062006202dc019104e000c0d08031013600d43178dfb034900d64ee8c1d00122bcc574819115d500c60048003006a18548388031011900d60048dfb02262a02015c05b029e00aa00ec84f00f2050c017806480330064004825300fa006400e803500b9)))) (q (q (ReplayFast.packedGroup 6 0x1408980d9014a2e5c00b8aee803706d41f6815501ea075c03b401585522bfa003c003000a001c00a805d001d0056001800f0012000c5e1800716a62cf422583fb000a2eb40458b0b0cf60294522824b04ca36a2003c003002a000c00780030012002c59e800716f200140458b0b0e2e2f0c5d687f70f060294125845b003a2fb46d489f9074a32544848aef204e40cc68e85670035007600280070f921e5c2ad8555003a1b1c06b811f0d1a048c32e401d8c2a006e0118152800f000c00280ed01b22e5c0038aee802f000c002808b16160e945d6824b08ea2f0c3fb845b1d8a36a44808da50fc61f9465389fb224637ec0438b6711de1d746ef40078006001c00ac19f001d001e0048003000a022c58583a5175a092c23a8bc30fee2cf4052845b1d8a36a447e89011b4a1f8c3f28909194e27ec81991231bf62b0c5b3875d0661001600180090016001c5a98bad17461c0c5e1801715de006c00a8b0b0ea21f048ba83b7000a2de42f186710f7e0074228824b0042149c252877d22ce03f47ac401da14e1f8c4fd89f91886255c0b1873e800b000c5d18bc3000e2d4c5d68015161600740028ac10f923cf4907801e802b000c00d801d002e00140038bad0fee005400781d9003d0056001800904be2bbc1e88b5317461c0c5e18b790bc619c41d08617002a1b0435f802706de1f9412888410e3a27ec4b28da50221009e004800b0ce201a4010c009081e008200ac009001619c42f18d0d13f627e450087c10f7e25944a58c9512ae0054438835100b246a47e788ef1822168430188ad02360524040901a803f48bc0f7860700ee15e46d980448037006c00ec0030012002c00b8aef000e2d4c5d18bc3175a1fdc5cb81d1003e2c2c3e09175076e007433586b70c2e3d2453a85ab104227e44ff840f12ae262c0bf8646803f000c004800b000e2d4c00b8aef172e07445d18bc30fee097c00e866b0d6e0e8430b8a750b5627fc50087c10f7e103c4c588710a4e389c24088eb12a218ac82b401d8006001c5a980df00060014044800e802f000c0058009000a001c5a98bad17462f0c00b86d7003a2c2c3e09175003e2de43df80270bc619c433d861715821f2479e87e3006a53ac01586c10efa149c8d4840f13da111c2d5402b800600240158bc2806b000c086850f006a1b04353895d0c6900d6004802b9a1a380c4fc4027802e006e00d8004803f000c5858b5317462f0c5d680ef01524a8434c814f038e2b045508d4d1e7900760018017000a001c5a98bad17462f0c12f81750036007436086bf0306000c5bc8ba30e062d9c3a7836f0d4e1df4465800b00121f0406991a9081e27b47f68d9706a2062c61a401d8012000c5bc85e304be1c0c68689fb13f21f043df8d971296325400a83512352060c00f8c1116ce1d3c391401b800600aa00bc003000a001c5a98ba3002e00d408180ef015206fc0648581036a1154a6b81c6802f000c002800716a62e8c5e180170036040c01a401b80062c2c5d680890969005e001800716a6032406f4005800600240028b0b000e2d4c00d8aef076e2e8c5e18bad22ea005c36b8b3d08960fec522812b11fa369464a8909124a27ec654846d00da18fc51a401b8006001400b86d7167a001c5d18bc3021a00240018b53175a2c2c8ba844b07f619ec5228ac111fa36943f18909124a3c1c236400580060024003801b07422d4c59e8bad174600145778027002e1b5c5e1844b07f61b1c00e803716ce1d3c1b780390cca105c2d587e3038a2ada01cc00300121b1c5a98b3d00522f0c22583fb175a197409d846d121227e405f40378006176409c87790cca05a420b833b1ad5009e004800b00062de45e18b53167a0fec33890eb082e41544f987e30fca1b0405c80688037000c004800516f2005c36b800716a62cf401483fb175a2e8c3818bc3014a3fb4363801b16ce1d3c1b7801d004e199420b8ca90fc6279c55b8907034611b2013c6c70ac206bc32e8a090aba186c01981070072561c062401d800600245a98b3d07f633e482a89f90cca24241a1401b8bb21de448880510a6e131421e8d390cb10016001800b0012006c0038b53167a00a400b817515de1e0c5e1844b07f62eb45d181ef074200145b3874f06de007436086bf0efa034c33b8021839616aa00ec00300162eb45d1874f17862d4c59e844b0e0633e401e8d5b13f617ac2f48da501310016001800b001202945e18b53167a112c1fd85d90ef201ac163833b102a1f2420b93571b5227e412789091e5a001200dc01702ea1a1c04140178006002c004800716a62cf40148bc308960fec5d68ba3172e040c00b8b0b0f8245d400d8aef20ce4eb40e883b7124616ac64a85751565006e0018b3d0006002458580a9148a19940d9401780062f0c5cb8ba30192000c004800b15de2d4c59e844b014a0e84811902f124a24842ba87c10cfe3694631852724aa1512003c003003600dc0108027003a001c00790710286088c03c884f004647fc2e8803a800f000c0a1809100a6003c09f85d90286213c03c8223030e005c37f80070a12079403b858112e500de0108027003a000c039800e803b000c00e800e804f000c01b8b0b0036009c5bc85e3167a00845d68ba30e062f0c052845b04962564ac288fd072a0e948f48aef01f200fc02b8126806f009c010802f02ba) (q (ReplayFast.packedGroup 5 0xe6c585800d00622de433885e30a1e2f0c3e787bd0f76003c03c963500222bbc02983a5002a27ec4208013088a13a42e9815f202e14ba00ac00500062c2c125839b1b4a310c6d6874509f251a439d4013800a002c3e7919d214e210402a84450efa013c7b485268023050c011820f040607e42a98012801f000c002800900161eec3de824b0f9e2cf40528f531a8e323c4fd89f9080a1c3462189570a4e1d1449a8d6c801b00040018bad06b6001c00280010012000c5e187cf1e32010c00680b703822c2c1258011072a0e940738aef024206f2003c001000a00240018bad17861f3c1ad8475172e001c35b866b107e1ef43dd89fb13f2310c4ab80b716160e6c6e9904b001e043c5bc400f800a002c3e785e31f9e05b40ed83d3154e0f5438691de800f00a40048005000600041ad800716f22e5c2878bad17861f3c3de87bb016e2c2c1cd824b001e2bbc1d2801100f2313c1af808d022a061400d83fd0cc500460018b3d014a5172007c00300020d6c5e18bad021a008c00780790406313c046400f80060024002800b0cf21f3c3da8b3d014a3d4c6a3840502b627ec2998da5113247a405880da800f0004001809706b50016000800317750006001800f0006002c0088001000e005c0028bc3175a022ca138b0b04b6185c33d81e1049600545b3875d003a1e5c3e495871b5221040ca881f06a627ec6218324803b2824a0f90712c6a186c083829d0065005600280170116004400087730bb256a40a881f301d606d403b83cf03f90046001800116a6001c06f40018006003c00b8143000e001400e884f0002561c0ef880908ee1bfa000c84f00f2050c3cb920f02be40742e48491091617442a78000800f000c0078003175a005c002808b161637ec5b3875d003e2d4c0038bc3002209641e781e100b62e5c00a86b71e921f2440f8040803f000c0078003002e00140458b0b039e2bbc6fd8b6700922eb43ae80071786044c5cb86b704960e9400f87c92b0e20fc03d89fb17ba23648c9401f8f2e057c81285c92656069c0164017800600240038005167a005c5bc8671003e2d4c654808b13da2c2c6d28a44803f000c00f800e803b000c00e401f800600140458b0b000e005c5bc8b3d17862eb400f804b16ce015c001824b0a820024427802303ce049c07c810723d21b3447e8337192a54c4258401f8006001400b801d96f22e5c4a987732b5207cc0de8614802f000c59e8bc3003a005c5a98df513f636940018b53000a022c5228b0a803b000c5e18f3d002e2d4c002808b16161f2459e8007003a026c0f781210712070a00ec00900062e5c0e486b7275a2bba00bc003167a) (ReplayFast.packedGroup 3 0x4486c800f0062032c00c8781079e07b468d81fc801f00140008003000e2d4c58583230cf62eb41cd800d1786185c3e7800f1bee26fc7ea4011801a029c10880b70e5e004400480010006002c002800d09da2d9c3dd87bd000e2eb45e186170f9e21044fd89f91886242405d86870c0a052c0e383f5167a0bbc2364011801a02dc1088a80801f13ac115820b0409003600280030099001e000800300123c64000800306b6001c5b3800d0f0207cc02b800f16f218745cb90710046027a007c00301b2026c3c3400d800600bc0798b790c3a2e5c09a8540800f000400180091e32002400280030002001c5d6835b016e))) (q (ReplayFast.packedGroup 2 0x433886250142180a000c001000600240078011001a3c64053872f283e1e5ca7a85af20e20044007941f001a029c0128659000a000c5d68bc30f9e001c33285810352105a008c0110027000c0028bad1616092c003867b07362d4c5e186170f9e4d0c6938840802302dc006400f80060024000800d000e) (q (ReplayFast.packedGroup 1 0x34053872f099a1eec3de87a5175a00445b38755001e2de40038b531786185c3e7884113f627e44b28c43192a255c74291a9094a14cc4a088bb1132) (ReplayFast.packedGroup 0 0x26000c002800b0012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466029 : (runProg 6 (evenMask 217) (s2466029,get4 s2466029 0) p2466029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h44 h54 h58 h59 h61 h64 h107 h122 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466029 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2890,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z811 1),Z3886,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,Z2135⟩,⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,(R Z3968 u115 115),Z989,Z989⟩,(R Z1612 u64 64),Z2346⟩,⟨⟨(R Z496 u43 43),Z3577,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1139 71),Z4040,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1758,(R Z2487 u108 108)⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1327 27),Z4133,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1949 70),(R (R Z2698 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2928 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3914,Z868,Z868⟩,Z1512,(R u44 Z2236 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,Z3984,Z1019,Z1019⟩,Z1630,Z2371⟩,⟨⟨Z554,Z3614,Z554,Z554⟩,⟨Z1178,Z4058,Z1178,Z1178⟩,Z1828,(R u54 Z2560 54)⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1381 27),Z4149,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3932,Z898,Z898⟩,Z1532,Z2285⟩,⟨⟨Z391,Z3481,Z391,Z391⟩,⟨(R Z1053 u69 69),(R Z4004 u115 115),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨Z1210,(R Z4089 u127 127),Z1210,Z1210⟩,Z1866,(R Z2616 u59 59)⟩,⟨⟨Z735,Z3827,Z735,Z735⟩,⟨Z1412,(R Z4165 u124 124),Z1412,Z1412⟩,Z2033,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z952,Z3948,Z952,Z952⟩,(R u27 Z1552 27),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z450,Z3519,Z450,Z450⟩,⟨(R u70 Z1091 70),Z4021,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1724,(R u44 Z2448 44)⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,(R Z4107 u115 115),Z1280,Z1280⟩,(R Z1901 u69 69),Z2659⟩,⟨⟨Z777,Z3864,Z777,Z777⟩,(R Z1453 u61 61),Z2063,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3900,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z3972,Z995,Z995⟩,Z1617,Z2357⟩,⟨⟨(R u107 Z513 107),Z3591,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1148 71),Z4044,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u107 Z1777 107),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3760,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1339 27),(R Z4137 u124 124),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u7 Z1965 7),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3158,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3918,Z876,Z876⟩,Z1517,(R u44 Z2240 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3443,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z3990,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1635,Z2377⟩,⟨⟨Z559,Z3620,Z559,Z559⟩,⟨Z1187,(R Z4062 u127 127),Z1187,Z1187⟩,Z1837,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1385 27),(R Z4153 u115 115),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2000 71),(R u54 Z2757 54)⟩⟩,⟨⟨⟨Z161,Z3304,Z161,Z161⟩,⟨Z905,Z3936,Z905,Z905⟩,Z1537,(R Z2299 u61 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3489,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2410⟩,⟨⟨(R Z601 u5 5),Z3670,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1223 57),Z4094,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),Z2647⟩,⟨⟨Z749,Z3833,Z749,Z749⟩,(R (R Z1423 u91 91) u124 124),Z2039,Z2806⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z964,Z3954,Z964,Z964⟩,Z1563,Z2331⟩,⟨⟨Z457,Z3545,Z457,Z457⟩,⟨(R Z1105 u118 118),(R Z4026 u115 115),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1731,Z2465⟩,⟨⟨(R u6 Z635 6),Z3727,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1291 u58 58),Z4111,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨Z786,Z3874,Z786,Z786⟩,Z1468,(R u57 Z2081 57),Z2830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2906 u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3904,Z847,Z847⟩,Z1499,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3976,Z999,Z999⟩,Z1621,Z2361⟩,⟨⟨(R u44 Z531 44),Z3598,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1801 44),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z679 70),Z3771,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1347 27) u59 59),(R Z4141 u115 115),(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1973 7),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3924,Z884,Z884⟩,Z1522,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u1 Z370 1),Z3467,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1035,Z3994,Z1035,Z1035⟩,Z1639,Z2381⟩,⟨⟨(R Z575 u108 108),Z3635,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1193,Z4081,Z1193,Z1193⟩,Z1848,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3811,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,(R (R Z4157 u115 115) u127 127),Z1389,Z1389⟩,Z2005,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z187,(R (R Z3311 u124 124) u127 127),Z187,Z187⟩,⟨(R u27 Z916 27),Z3940,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1541 27),Z2304⟩,⟨⟨Z431,Z3500,Z431,Z431⟩,⟨(R u6 Z1069 6),Z4012,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,(R u107 Z2419 107)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4098,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1883,Z2651⟩,⟨⟨Z758,Z3841,Z758,Z758⟩,Z1428,Z2045,Z2812⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3339,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3958,Z975,Z975⟩,(R (R Z1585 u91 91) u127 127),Z2335⟩,⟨⟨Z466,Z3563,Z466,Z466⟩,⟨(R u7 Z1118 7),Z4030,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2475⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1295 u58 58),Z4116,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u54 (R u6 Z1921 6) 54),Z2673⟩,⟨⟨Z792,Z3878,Z792,Z792⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2118 44),(R (R Z2854 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2910,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3908,Z858,Z858⟩,Z1508,(R u123 (R u107 Z2216 107) 123)⟩,⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,Z1626,Z2366⟩,⟨⟨Z538,Z3608,Z538,Z538⟩,⟨Z1168,Z4054,Z1168,Z1168⟩,(R u44 Z1807 44),(R u54 Z2542 54)⟩,⟨⟨(R u7 Z691 7),Z3780,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u27 Z1377 27),Z4145,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1978 7),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,(R Z3928 u115 115),Z894,Z894⟩,Z1528,Z2277⟩,⟨⟨(R u1 Z379 1),Z3472,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,(R u1 Z1649 1),Z2386⟩,⟨⟨(R Z579 u108 108),Z3651,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1200,Z4085,Z1200,Z1200⟩,Z1852,Z2607⟩,⟨⟨(R u71 Z727 71),Z3823,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,(R Z4161 u127 127),Z1393,Z1393⟩,Z2019,(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3317,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z3944,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u27 Z1546 27),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z440,Z3510,Z440,Z440⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4016,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1716,(R u44 Z2436 44)⟩,⟨⟨Z619,Z3699,Z619,Z619⟩,⟨Z1269,Z4102,Z1269,Z1269⟩,Z1890,Z2655⟩,⟨⟨Z769,Z3860,Z769,Z769⟩,Z1445,Z2054,Z2817⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3964,Z981,Z981⟩,Z1601,Z2341⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨(R u7 Z1126 7),Z4035,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1746,(R Z2483 u108 108)⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4120 u124 124),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2692⟩,⟨⟨(R u1 Z804 1),Z3882,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1484,Z2126,(R u54 Z2860 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2891,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z814,Z3896,Z814,Z814⟩,Z1490,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3969,Z990,Z990⟩,(R Z1613 u64 64),Z2348⟩,⟨⟨Z501,Z3579,Z501,Z501⟩,⟨(R u71 Z1142 71),Z4041,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1768 u43 43),(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3757,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1333 27),(R Z4134 u115 115),(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R Z1952 u118 118),Z2700⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3915,Z872,Z872⟩,Z1513,(R u44 Z2237 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,Z3987,Z1022,Z1022⟩,Z1631,Z2372⟩,⟨⟨Z555,Z3615,Z555,Z555⟩,⟨Z1181,Z4059,Z1181,Z1181⟩,Z1829,(R Z2565 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1382 27),(R Z4150 u124 124),(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1994 71),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),(R Z3933 u124 124),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1533,Z2289⟩,⟨⟨(R u65 Z396 65),Z3483,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4005,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1661,(R Z2404 u43 43)⟩,⟨⟨Z592,Z3663,Z592,Z592⟩,⟨Z1212,Z4090,Z1212,Z1212⟩,Z1869,(R Z2618 u59 59)⟩,⟨⟨Z739,Z3828,Z739,Z739⟩,⟨Z1413,(R (R Z4166 u124 124) u127 127),Z1413,Z1413⟩,Z2034,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3323,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z953,Z3951,Z953,Z953⟩,(R u27 Z1553 27),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,⟨(R u70 Z1095 70),Z4023,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,(R Z2459 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3708,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1281,Z4108,Z1281,Z1281⟩,(R Z1902 u69 69),Z2660⟩,⟨⟨Z778,Z3866,Z778,Z778⟩,(R Z1454 u61 61),(R u57 Z2070 57),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2902,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3901,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z996,(R Z3973 u124 124),Z996,Z996⟩,Z1618,Z2358⟩,⟨⟨(R Z521 u91 91),Z3593,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1150 71),(R Z4045 u124 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1783 107),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z674 70),Z3762,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4138,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1967 7),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u54 Z3178 54),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3921,Z878,Z878⟩,Z1518,(R u44 Z2241 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3445,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1031,Z3991,Z1031,Z1031⟩,Z1636,Z2378⟩,⟨⟨Z564,Z3623,Z564,Z564⟩,⟨Z1189,Z4077,Z1189,Z1189⟩,Z1841,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z709,Z3806,Z709,Z709⟩,⟨Z1386,(R Z4154 u115 115),Z1386,Z1386⟩,(R u71 Z2002 71),(R u54 Z2758 54)⟩⟩,⟨⟨⟨Z162,Z3305,Z162,Z162⟩,⟨(R u27 Z907 27),(R Z3937 u127 127),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1538,(R Z2300 u61 61)⟩,⟨⟨Z421,Z3491,Z421,Z421⟩,⟨(R u6 Z1063 6),(R Z4009 u124 124),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),Z2412⟩,⟨⟨(R Z602 u5 5),Z3680,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1225 57),Z4095,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2648⟩,⟨⟨Z751,Z3835,Z751,Z751⟩,(R (R Z1424 u91 91) u124 124),Z2040,Z2807⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z966,Z3955,Z966,Z966⟩,(R (R Z1582 u91 91) u127 127),Z2332⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,Z1733,Z2469⟩,⟨⟨(R u6 Z638 6),Z3729,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1292 u58 58),(R Z4112 u127 127),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),Z2664⟩,⟨⟨Z787,Z3875,Z787,Z787⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2083 57),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2907 u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3905,Z849,Z849⟩,Z1500,(R u123 (R u107 Z2213 107) 123)⟩,⟨⟨(R u71 Z310 71),Z3410,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,(R Z3977 u127 127),Z1000,Z1000⟩,Z1622,Z2362⟩,⟨⟨(R u44 Z534 44),Z3599,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,(R u57 Z2506 57)⟩,⟨⟨Z682,Z3775,Z682,Z682⟩,⟨(R (R u27 Z1348 27) u59 59),Z4142,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1974 7),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3925,Z886,Z886⟩,Z1523,(R u44 (R Z2247 u43 43) 44)⟩,⟨⟨(R u1 Z373 1),Z3469,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1037,Z3997,Z1037,Z1037⟩,Z1640,Z2382⟩,⟨⟨(R Z576 u108 108),Z3642,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1194,Z4082,Z1194,Z1194⟩,(R Z1849 u108 108),Z2595⟩,⟨⟨(R u71 Z721 71),Z3816,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4158,Z1390,Z1390⟩,Z2011,(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z188,(R (R Z3312 u124 124) u127 127),Z188,Z188⟩,⟨Z921,Z3941,Z921,Z921⟩,Z1543,Z2306⟩,⟨⟨Z433,Z3501,Z433,Z433⟩,⟨(R u6 Z1071 6),(R Z4013 u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1707,(R u107 Z2421 107)⟩,⟨⟨Z613,Z3691,Z613,Z613⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4099 u124 124),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1884,Z2652⟩,⟨⟨Z760,Z3854,Z760,Z760⟩,Z1431,Z2048,Z2813⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3341,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3961,Z976,Z976⟩,(R (R Z1586 u91 91) u127 127),Z2336⟩,⟨⟨Z468,Z3564,Z468,Z468⟩,⟨(R u7 Z1120 7),(R Z4031 u127 127),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2476⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,(R Z4117 u115 115),Z1309,Z1309⟩,(R u54 (R u6 Z1924 6) 54),Z2685⟩,⟨⟨(R u1 Z795 1),Z3879,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2119 44),(R (R Z2857 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2911 u118 118),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3911,Z860,Z860⟩,Z1509,(R (R u107 (R Z2218 u105 105) 107) u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,Z1627,Z2367⟩,⟨⟨(R u44 Z540 44),Z3610,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1170,Z4055,Z1170,Z1170⟩,(R u44 Z1808 44),(R u54 Z2548 54)⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1378 27),(R Z4146 u127 127),(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z1979,(R (R Z2749 u113 113) u118 118)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3210 u118 118) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3929,Z895,Z895⟩,Z1529,Z2280⟩,⟨⟨(R u1 Z383 1),Z3473,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1045,Z4001,Z1045,Z1045⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z580,Z3652,Z580,Z580⟩,⟨Z1202,Z4086,Z1202,Z1202⟩,Z1860,Z2610⟩,⟨⟨(R u71 Z729 71),Z3824,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,(R Z4162 u124 124),Z1394,Z1394⟩,Z2023,(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z3945,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u27 Z1547 27),(R Z2324 u105 105)⟩,⟨⟨Z442,Z3512,Z442,Z442⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4018,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1720,Z2439⟩,⟨⟨Z622,Z3701,Z622,Z622⟩,⟨Z1274,Z4104,Z1274,Z1274⟩,Z1892,Z2656⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,(R Z1450 u61 61),Z2059,Z2818⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3372,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z986,Z3965,Z986,Z986⟩,(R Z1609 u64 64),Z2342⟩,⟨⟨(R u27 Z477 27),Z3572,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1127 7),Z4036,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1747,(R Z2484 u108 108)⟩,⟨⟨(R u6 Z653 6),Z3750,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4121,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1940 70),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u1 Z806 1),Z3883,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1485,(R u44 Z2128 44),(R u54 Z2863 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2892,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,Z2161⟩,⟨⟨(R u7 Z297 7),Z3380,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3970,Z992,Z992⟩,Z1614,Z2351⟩,⟨⟨(R u107 Z504 107),Z3582,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1144 71),(R Z4042 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z668 70),Z3758,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1334 27),Z4135,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z1958,(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z35,(R u44 Z3072 44),Z35,Z35⟩,⟨Z873,Z3916,Z873,Z873⟩,Z1514,(R u44 Z2238 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3434,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1633,Z2374⟩,⟨⟨Z556,Z3616,Z556,Z556⟩,⟨Z1184,(R Z4060 u124 124),Z1184,Z1184⟩,Z1831,Z2583⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1383 27),Z4151,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1997 71),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,(R Z3934 u124 124),Z902,Z902⟩,Z1534,Z2294⟩,⟨⟨(R u65 Z399 65),Z3486,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1670 65),(R Z2407 u43 43)⟩,⟨⟨Z596,Z3665,Z596,Z596⟩,⟨Z1215,Z4091,Z1215,Z1215⟩,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z745,Z3829,Z745,Z745⟩,⟨Z1415,(R Z4167 u127 127),Z1415,Z1415⟩,Z2035,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z3952,Z955,Z955⟩,Z1558,Z2329⟩,⟨⟨Z453,Z3522,Z453,Z453⟩,⟨(R u70 Z1097 70),Z4024,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2463⟩,⟨⟨(R Z631 u69 69),Z3710,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1283,Z4109,Z1283,Z1283⟩,(R Z1904 u69 69),Z2661⟩,⟨⟨Z781,Z3868,Z781,Z781⟩,Z1457,(R u57 Z2072 57),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2903,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3902,Z845,Z845⟩,Z1496,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z997,(R Z3974 u124 124),Z997,Z997⟩,Z1619,Z2359⟩,⟨⟨Z527,Z3595,Z527,Z527⟩,⟨(R u71 Z1152 71),Z4046,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1795 u115 115),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4139 u127 127),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1968 7),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3922,Z880,Z880⟩,Z1519,(R u44 Z2242 44)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3446,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1032,Z3992,Z1032,Z1032⟩,Z1637,Z2379⟩,⟨⟨Z565,Z3625,Z565,Z565⟩,⟨Z1190,Z4078,Z1190,Z1190⟩,(R Z1846 u108 108),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3809,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,(R (R Z4155 u115 115) u124 124),Z1387,Z1387⟩,(R u71 Z2003 71),(R u54 Z2759 54)⟩⟩,⟨⟨⟨Z163,Z3306,Z163,Z163⟩,⟨Z911,(R Z3938 u127 127),Z911,Z911⟩,(R u27 Z1539 27),(R Z2301 u61 61)⟩,⟨⟨Z424,Z3495,Z424,Z424⟩,⟨(R u6 Z1065 6),(R Z4010 u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,(R u107 Z2413 107)⟩,⟨⟨Z609,Z3686,Z609,Z609⟩,⟨(R u57 Z1226 57),(R Z4096 u115 115),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2649⟩,⟨⟨Z752,Z3837,Z752,Z752⟩,(R (R Z1425 u91 91) u124 124),Z2042,Z2808⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3333,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z972,Z3956,Z972,Z972⟩,(R (R Z1583 u91 91) u127 127),Z2333⟩,⟨⟨Z460,Z3547,Z460,Z460⟩,⟨(R u7 Z1113 7),Z4028,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,Z2470⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1293 u58 58),Z4114,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),Z2665⟩,⟨⟨Z789,Z3876,Z789,Z789⟩,(R (R Z1477 u89 89) u125 125),(R Z2086 u43 43),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2908 u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3906,Z854,Z854⟩,Z1502,(R u107 Z2214 107)⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,(R Z3978 u127 127),Z1001,Z1001⟩,Z1623,Z2363⟩,⟨⟨(R u44 Z536 44),Z3602,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1158,Z4051,Z1158,Z1158⟩,(R u44 Z1804 44),Z2511⟩,⟨⟨Z686,Z3776,Z686,Z686⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u7 Z1976 7),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3207 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3926,Z889,Z889⟩,Z1525,(R u44 (R Z2248 u43 43) 44)⟩,⟨⟨(R u1 Z376 1),Z3470,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1039,Z3998,Z1039,Z1039⟩,(R u1 Z1644 1),Z2384⟩,⟨⟨(R Z577 u108 108),Z3644,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1196,Z4083,Z1196,Z1196⟩,(R Z1850 u108 108),Z2598⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,(R Z4159 u124 124),Z1391,Z1391⟩,Z2016,(R u54 Z2764 54)⟩⟩,⟨⟨⟨Z189,(R (R Z3313 u124 124) u127 127),Z189,Z189⟩,⟨Z925,Z3942,Z925,Z925⟩,Z1544,Z2311⟩,⟨⟨Z434,Z3508,Z434,Z434⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z4014 u127 127),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1710,(R Z2432 u127 127)⟩,⟨⟨Z616,Z3696,Z616,Z616⟩,⟨(R u57 Z1234 57),Z4100,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1886,Z2653⟩,⟨⟨Z761,Z3858,Z761,Z761⟩,Z1434,Z2049,Z2814⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3962,Z977,Z977⟩,Z1587,Z2337⟩,⟨⟨Z469,Z3566,Z469,Z469⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,Z2477⟩,⟨⟨(R u6 Z648 6),Z3742,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u54 (R u6 Z1925 6) 54),Z2686⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,(R u44 Z2121 44),(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2926 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3912,Z863,Z863⟩,Z1510,(R u44 Z2234 44)⟩,⟨⟨Z315,Z3418,Z315,Z315⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,Z1628,Z2368⟩,⟨⟨(R u44 Z543 44),Z3611,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1172,Z4056,Z1172,Z1172⟩,(R u44 Z1810 44),(R u54 Z2553 54)⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1379 27),(R Z4147 u115 115),(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1988 71),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3930,Z896,Z896⟩,Z1530,Z2281⟩,⟨⟨(R u1 Z385 1),Z3477,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z4002,Z1048,Z1048⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨Z583,Z3654,Z583,Z583⟩,⟨Z1204,(R Z4087 u124 124),Z1204,Z1204⟩,Z1863,Z2613⟩,⟨⟨(R u71 Z730 71),Z3825,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4163,Z1395,Z1395⟩,Z2025,(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3319,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z3946,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1549,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,⟨(R u70 Z1086 70),Z4019,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1721,(R u44 Z2440 44)⟩,⟨⟨Z625,Z3703,Z625,Z625⟩,⟨Z1275,Z4105,Z1275,Z1275⟩,Z1895,Z2657⟩,⟨⟨Z772,Z3862,Z772,Z772⟩,(R Z1451 u61 61),Z2060,Z2819⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3373,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z987,Z3966,Z987,Z987⟩,(R Z1610 u64 64),Z2343⟩,⟨⟨(R u27 Z480 27),Z3574,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1129 7),Z4037,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2485⟩,⟨⟨Z656,Z3752,Z656,Z656⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4122 u127 127),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1944 70),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u1 Z808 1),Z3884,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1486,(R u44 Z2130 44),(R u54 Z2871 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2893,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),Z3898,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z3971,Z993,Z993⟩,Z1616,Z2356⟩,⟨⟨(R u107 Z507 107),Z3589,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1146 71),Z4043,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1774 107),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3759,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1336 27),Z4136,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u7 Z1962 7),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3917,Z875,Z875⟩,Z1516,(R u44 Z2239 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3441,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3989,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2376⟩,⟨⟨Z558,Z3619,Z558,Z558⟩,⟨Z1186,Z4061,Z1186,Z1186⟩,Z1835,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3795,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1384 27),(R Z4152 u127 127),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1999 71),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z903 27),Z3935,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1535 27),(R Z2297 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3488,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,(R u65 Z1673 65),(R u107 Z2409 107)⟩,⟨⟨Z599,Z3666,Z599,Z599⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4093,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨Z746,Z3830,Z746,Z746⟩,Z1418,Z2038,(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3953,Z958,Z958⟩,Z1562,Z2330⟩,⟨⟨Z454,Z3524,Z454,Z454⟩,⟨(R u70 Z1100 70),Z4025,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1730,Z2464⟩,⟨⟨Z633,Z3725,Z633,Z633⟩,⟨Z1286,(R Z4110 u124 124),Z1286,Z1286⟩,Z1905,Z2662⟩,⟨⟨Z784,Z3873,Z784,Z784⟩,Z1462,(R u57 Z2074 57),Z2829⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z846,Z3903,Z846,Z846⟩,Z1497,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3975,Z998,Z998⟩,Z1620,Z2360⟩,⟨⟨Z528,Z3596,Z528,Z528⟩,⟨(R u71 Z1153 71),(R Z4047 u127 127),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z677 70),Z3767,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4140,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1971 7),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3200,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3923,Z882,Z882⟩,Z1520,(R u44 Z2243 44)⟩,⟨⟨Z368,Z3458,Z368,Z368⟩,⟨Z1034,Z3993,Z1034,Z1034⟩,Z1638,Z2380⟩,⟨⟨Z574,Z3633,Z574,Z574⟩,⟨Z1191,Z4079,Z1191,Z1191⟩,(R Z1847 u108 108),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3810,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,(R Z4156 u115 115),Z1388,Z1388⟩,(R u71 Z2004 71),(R u54 Z2760 54)⟩⟩,⟨⟨⟨Z164,Z3310,Z164,Z164⟩,⟨(R u27 Z913 27),Z3939,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1540 27),(R Z2302 u61 61)⟩,⟨⟨Z427,Z3498,Z427,Z427⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4011,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1696,(R u107 Z2415 107)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4097,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1881,Z2650⟩,⟨⟨Z755,Z3839,Z755,Z755⟩,(R (R Z1426 u91 91) u124 124),Z2043,Z2811⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3335,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z973,Z3957,Z973,Z973⟩,(R Z1584 u127 127),Z2334⟩,⟨⟨Z463,Z3550,Z463,Z463⟩,⟨(R u7 Z1116 7),(R Z4029 u124 124),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2471⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1294 u58 58),Z4115,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1915 6) 54),Z2667⟩,⟨⟨Z790,Z3877,Z790,Z790⟩,(R Z1478 u125 125),Z2117,(R (R Z2853 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2909 u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3907,Z856,Z856⟩,Z1505,(R u123 (R u107 Z2215 107) 123)⟩,⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3979,Z1002,Z1002⟩,Z1624,Z2365⟩,⟨⟨(R u44 Z537 44),Z3603,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,Z1806,Z2541⟩,⟨⟨(R u7 Z688 7),Z3778,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1376 27),(R Z4144 u124 124),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1977 7),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z88,(R (R Z3208 u118 118) u125 125),Z88,Z88⟩,⟨Z892,(R Z3927 u115 115),Z892,Z892⟩,Z1526,Z2276⟩,⟨⟨(R u1 Z377 1),Z3471,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨(R Z578 u108 108),Z3645,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1198,(R Z4084 u115 115),Z1198,Z1198⟩,(R Z1851 u108 108),Z2601⟩,⟨⟨(R u71 Z726 71),Z3820,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4160,Z1392,Z1392⟩,Z2017,(R u54 Z2765 54)⟩⟩,⟨⟨⟨Z190,(R (R Z3315 u124 124) u127 127),Z190,Z190⟩,⟨(R Z947 u115 115),Z3943,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u27 Z1545 27),Z2317⟩,⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R u6 Z1074 6),Z4015,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1715,Z2435⟩,⟨⟨Z618,Z3697,Z618,Z618⟩,⟨(R u57 Z1235 57),(R Z4101 u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1889,Z2654⟩,⟨⟨Z763,Z3859,Z763,Z763⟩,Z1436,Z2051,Z2815⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3963,Z978,Z978⟩,Z1589,Z2339⟩,⟨⟨Z472,Z3568,Z472,Z472⟩,⟨(R u7 Z1124 7),Z4034,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,(R Z2482 u108 108)⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4119,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2689⟩,⟨⟨(R u1 Z802 1),Z3881,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1482,Z2124,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2927 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3913,Z866,Z866⟩,Z1511,(R u44 Z2235 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3424,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1017,Z3983,Z1017,Z1017⟩,Z1629,Z2369⟩,⟨⟨Z548,Z3613,Z548,Z548⟩,⟨Z1174,(R Z4057 u115 115),Z1174,Z1174⟩,Z1822,(R u54 Z2554 54)⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1380 27),Z4148,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1991 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3931,Z897,Z897⟩,Z1531,Z2283⟩,⟨⟨(R u1 Z386 1),Z3479,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),(R Z4003 u115 115),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1658 1),Z2396⟩,⟨⟨Z584,Z3656,Z584,Z584⟩,⟨Z1207,Z4088,Z1207,Z1207⟩,Z1864,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3826,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1401,(R Z4164 u127 127),Z1401,Z1401⟩,Z2028,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3320,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z951,Z3947,Z951,Z951⟩,Z1550,(R Z2326 u125 125)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,⟨(R u70 Z1089 70),Z4020,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1722,(R u44 Z2442 44)⟩,⟨⟨(R Z627 u69 69),Z3706,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4106,Z1277,Z1277⟩,(R Z1900 u69 69),Z2658⟩,⟨⟨Z775,Z3863,Z775,Z775⟩,(R Z1452 u61 61),Z2061,Z2820⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3375,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z988,(R Z3967 u115 115),Z988,Z988⟩,(R Z1611 u64 64),Z2345⟩,⟨⟨(R u27 Z486 27),Z3575,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1130 7),Z4039,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z661 70),Z3754,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1321 u122 122),Z4132,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1946 70),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u1 Z809 1),Z3885,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1487,(R u44 Z2132 44),(R Z2884 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466029 ok2466029)
