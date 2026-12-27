import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2457713 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9482770506747171569856) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 138555109113976) (lf 101716168319113) (lf 101716168319113)) (lf 14161600707) (lf 15101321375)) (node (node (lf 1677910035) (lf 3244331) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 5436448837) (lf 128108474425541)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 12544200349672429731860) (lf 8389500973)) (node (node (lf 15235063971) (lf 139649252048936) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 121510733373595) (lf 9445854497302006923448))) (node (node (node (lf 1679533) (lf 3514795) (lf 1679533) (lf 1679533)) (lf 102815948431523) (lf 14295867589) (lf 12986944728738600517712)) (node (node (lf 84122774184073) (lf 3506487) (lf 84122774184073) (lf 84122774184073)) (lf 434227) (lf 8707854109071898132676) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 103916399648923) (lf 14967005383) (lf 8523735087)) (node (node (lf 99517145063587) (lf 125356808634426) (lf 99517145063587) (lf 99517145063587)) (lf 96114251527134608856825886) (lf 51133398294557) (lf 1711436585126035516))) (node (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (lf 90673421238059478307651620) (lf 14027382981) (lf 9445746397715736690848)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538661834789) (lf 16040714439) (lf 1908841)) (node (node (lf 1318945) (lf 3506557) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 1777877) (lf 2023635)) (node (node (lf 3154452519) (lf 123159530176596) (lf 3154452519) (lf 3154452519)) (lf 1441187619047702576) (lf 139103053766869) (lf 210015244632158))) (node (node (node (lf 10182981046451145187346) (lf 3277083) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449485359) (lf 1663051) (lf 15504007331)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 14698586323) (lf 7449976907)) (node (node (lf 123708011454617) (lf 126454038577176) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 15101272217) (lf 206716307046488)) (node (node (lf 57727112241189) (lf 1835104) (lf 57727112241189) (lf 57727112241189)) (lf 7121298999747529801888) (lf 9298167940976408625308) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335443) (lf 3162371) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 1613893) (lf 17114587355)) (node (node (lf 10268893331) (lf 3260721) (lf 10268893331) (lf 10268893331)) (lf 35737416605737) (lf 7315497029) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (lf 1116998273120665752) (lf 121510330785989) (lf 139104127590605)) (node (node (lf 15235113123) (lf 119858847760436) (lf 15235113123) (lf 15235113123)) (lf 4362592303) (lf 9224371956933029675210) (lf 16980598971))) (node (node (node (lf 1433759) (lf 3211529) (lf 1433759) (lf 1433759)) (lf 102266125508770) (lf 1026937276964839618) (lf 12986944727638820388896)) (node (node (lf 119307817394327) (lf 3440955) (lf 119307817394327) (lf 119307817394327)) (lf 483379) (lf 7449731147) (lf 13208364209916567142438)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 1108007568621060294) (lf 140203773452495)) (node (node (lf 125906229436579) (lf 138550948364346) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117039) (lf 68725987057749) (lf 139105067049149))) (node (node (node (lf 12013756563) (lf 3227925) (lf 12013756563) (lf 12013756563)) (lf 15906218155) (lf 15638143175) (lf 827491)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (lf 1387141674136125460) (lf 184723389923404) (lf 66527500738601)) (node (node (lf 53328528777241) (lf 3408255) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977645) (lf 16711950553) (lf 2056371)) (node (node (lf 6912598055) (lf 136353669906516) (lf 6912598055) (lf 6912598055)) (lf 106115691421881) (lf 123709890928845) (lf 141304358985951))) (node (node (node (lf 117108525670547) (lf 3391779) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 6107521091) (lf 57731139264549)) (node (node (lf 981886983952621714) (lf 3342685) (lf 981886983952621714) (lf 981886983952621714)) (lf 170428463464470) (lf 1728707) (lf 7449894987)) (node (node (lf 1008911880453079192) (lf 139648178307096) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100906021037) (lf 52233044189211) (lf 206716307046488)) (node (node (lf 10920940892388331929636) (lf 126459138850916) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 9445602264933327044768) (lf 53332690034719) (lf 141304359002361)))) (node (node (node (node (lf 17716936713) (lf 3227907) (lf 17716936713) (lf 17716936713)) (lf 8560118009301034123400) (lf 1459212463857246274) (lf 17114587343)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 14832738507) (lf 1062977070778040516)) (node (node (lf 14832345237) (lf 3178861) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 121510330671253) (lf 130307430383788)) (node (node (lf 55528894275619) (lf 1474612) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956063) (lf 9224362949183415074970) (lf 1144052860663316666))) (node (node (node (lf 1204243) (lf 3244301) (lf 1204243) (lf 1204243)) (lf 4094009387) (lf 1630403) (lf 141302345490649)) (node (node (lf 101715631349909) (lf 3309887) (lf 101715631349909) (lf 101715631349909)) (lf 3959840787) (lf 14027448523) (lf 131407277777063)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 1108007568620961942) (lf 131407076245678)) (node (node (lf 125906229502117) (lf 123158187999296) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299262110) (lf 68725718556749) (lf 139104127525053))) (node (node (node (lf 29138736029715) (lf 3227927) (lf 29138736029715) (lf 29138736029715)) (lf 12684992677) (lf 15637979273) (lf 6913024067)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (lf 101716973740181) (lf 123159329751244) (lf 16712016103)) (node (node (lf 10625756950164884652056) (lf 92369177608216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723839311901) (lf 16711884953) (lf 1126035161941164210)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 141300197744825) (lf 139103322218653) (lf 141304358887647))) (node (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 120410282221763) (lf 59930430971973)) (node (node (lf 4093878299) (lf 3408225) (lf 4093878299) (lf 4093878299)) (lf 106115288703129) (lf 1744981) (lf 1630363545496010794)) (node (node (lf 3422855203) (lf 116559507521576) (lf 3422855203) (lf 3422855203)) (lf 139101174472885) (lf 12765570287955625000986) (lf 141303956185305)) (node (node (lf 97318121824421) (lf 139653278580836) (lf 97318121824421) (lf 97318121824421)) (lf 5570601027) (lf 69825364451359) (lf 141304358969537)))) (node (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (lf 3959775267) (lf 15369543875) (lf 53332690051161)) (node (node (lf 10330573015638421454868) (lf 3359031) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 105564995961004) (lf 15906513101) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 3359091) (lf 2214846487) (lf 2214846487)) (lf 11584834534455803985946) (lf 972894631594852500) (lf 8523735143)) (node (node (lf 55528894341157) (lf 105565599039546) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705583) (lf 68725987057755) (lf 208915598770236))) (node (node (node (lf 5570207763) (lf 3162383) (lf 5570207763) (lf 5570207763)) (lf 7315267629) (lf 1892551) (lf 9445746397716005191888)) (node (node (lf 101715631349897) (lf 3440961) (lf 101715631349897) (lf 101715631349897)) (lf 12550824099) (lf 13893198023) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 3391869) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 53332287332377) (lf 679987)) (node (node (lf 1026919682631073957) (lf 136352327729216) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019321196232862) (lf 123709890977997) (lf 1139548160517701820))) (node (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 1044949476048404616) (lf 15504023779)) (node (node (lf 102815008776339) (lf 3391829) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 5704933395) (lf 136904835899561)) (node (node (lf 123708011454623) (lf 116558433779736) (lf 123708011454623) (lf 123708011454623)) (lf 95509714830349899919622172) (lf 16711885013) (lf 17114783975)) (node (node (lf 126455515512999) (lf 138553095848026) (lf 126455515512999) (lf 126455515512999)) (lf 106115557105825) (lf 8265136760400524181660) (lf 140204310388927))) (node (node (node (lf 954862087250813074) (lf 3408169) (lf 954862087250813074) (lf 954862087250813074)) (lf 16040452267) (lf 1679437) (lf 13134568226422340206628)) (node (node (lf 6241394717) (lf 3375461) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 46734814781461) (lf 8389501029)) (node (node (lf 6644097059) (lf 126455112319016) (lf 6644097059) (lf 6644097059)) (lf 139100905971869) (lf 138003676373211) (lf 1153058410315186392)) (node (node (lf 128104984289447) (lf 139653412798566) (lf 128104984289447) (lf 128104984289447)) (lf 13624713411) (lf 140202833862875) (lf 141304224555201))))) (node (node (node (node (node (lf 548883) (lf 1157564759124213952) (lf 548883) (lf 548883)) (node (lf 128105521160357) (lf 139654620758136) (lf 128105521160357) (lf 128105521160357)) (lf 15235342531) (lf 140202833862863)) (node (node (lf 2080579607) (lf 3522861) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 6241787981) (lf 128108474425509)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 864792845361676440) (lf 12544182333624451366932) (lf 68726792429645)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 4362592315) (lf 122610245066907) (lf 1153058409375531192))) (node (node (node (lf 13691617436) (lf 3547567) (lf 13691617436) (lf 13691617436)) (lf 102816082649251) (lf 15369609413) (lf 12986944728738600517664)) (node (node (lf 101715094462613) (lf 3522871) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 6376005711) (lf 13208364209916567371846)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 103916399583387) (lf 16577716423) (lf 69826438291535)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 68725718605901) (lf 141304224768237))) (node (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (lf 11879686315) (lf 15637995717) (lf 9445746396616225063072)) (node (node (lf 7969822190145161560200) (lf 3293509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834773) (lf 16040845519) (lf 66527500755045)) (node (node (lf 35736342749209) (lf 3539325) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860085) (lf 16711885013) (lf 2023603)) (node (node (lf 56628003282983) (lf 125358553464916) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047702560) (lf 121510733455517) (lf 210015244632126))) (node (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 50033081294923) (lf 1035953273856082082)) (node (node (lf 981871590655615122) (lf 3440987) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 14295916739) (lf 7449976875)) (node (node (lf 864779649745649816) (lf 1245208) (lf 864779649745649816) (lf 864779649745649816)) (lf 103916399665325) (lf 136904298930329) (lf 25233924200)) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933595545776) (lf 1826911) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 46734412128323) (lf 14967070879)) (node (node (lf 10671562903) (lf 3309873) (lf 10671562903) (lf 10671562903)) (lf 1369121227842879528) (lf 7315628109) (lf 130307766132901)) (node (node (lf 12684894365) (lf 3506535) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 121510330785941) (lf 139104127590573)) (node (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592287) (lf 8191345281055680184474) (lf 17114816731))) (node (node (node (lf 1695903) (lf 3227913) (lf 1695903) (lf 1695903)) (lf 1417261) (lf 1630279) (lf 123710025212113)) (node (node (lf 101715094462601) (lf 3178813) (lf 101715094462601) (lf 101715094462601)) (lf 417827) (lf 6375989319) (lf 13208364209366475784230)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029098) (lf 999917878626533526) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 139650460008506) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117023) (lf 53332555767837) (lf 141304224653533))) (node (node (node (lf 14161240211) (lf 3277077) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 15637995657) (lf 6778806339)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (lf 1387137825643986964) (lf 14027448525) (lf 136904835916005)) (node (node (lf 53330676293661) (lf 3441023) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977629) (lf 15101272217) (lf 1859795)) (node (node (lf 10847144907794660253730) (lf 138552693194836) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115691421857) (lf 139103322218709) (lf 141304358953199))) (node (node (node (lf 117110136283283) (lf 3457315) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 12175256455500821782594) (lf 59930162520133)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 170427658059798) (lf 1728659) (lf 7449894955)) (node (node (lf 1335331) (lf 98967321215016) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 51133398278171) (lf 141303956300009)) (node (node (lf 10920940888539839889416) (lf 1867876) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 9445602263833815416992) (lf 69825498701903) (lf 141304359002337)))) (node (node (node (node (lf 17717067785) (lf 3260675) (lf 17717067785) (lf 17717067785)) (lf 8560118009301034107016) (lf 1459221259950268482) (lf 17114587295)) (node (node (lf 18143619768341) (lf 3473717) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 15906480331) (lf 1062977070778040484)) (node (node (lf 14832607389) (lf 3285391) (lf 14832607389) (lf 14832607389)) (lf 94902964506261946789871642) (lf 990910679573217476) (lf 138554371571884)) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (lf 4228341807) (lf 9224371956382669815962) (lf 2072701))) (node (node (node (lf 1543675923) (lf 3260685) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 15503777987) (lf 141302345490641)) (node (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (lf 12550840499) (lf 14027448519) (lf 135805324288167)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 1108007568218308758) (lf 139654017433774)) (node (node (lf 810742502202319010) (lf 125357211287616) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287689390) (lf 68725718556701) (lf 1153060609606910172))) (node (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 15638143185) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995749) (lf 1728595) (lf 136904835915945)) (node (node (lf 10625756967207516225564) (lf 98966247473176) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570810925) (lf 15101272277) (lf 17114800375)) (node (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 139103053717709) (lf 141304358887615))) (node (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 120410416439491) (lf 59930430971941)) (node (node (lf 6241361947) (lf 3440993) (lf 6241361947) (lf 6241361947)) (lf 136902151184565) (lf 48933972369429) (lf 1630362445313294378)) (node (node (lf 6644080675) (lf 119858042454056) (lf 6644080675) (lf 6644080675)) (lf 139101174472877) (lf 12765561280206010400794) (lf 141303956185273)) (node (node (lf 92919941079177) (lf 1884262) (lf 92919941079177) (lf 92919941079177)) (lf 6644342851) (lf 12913153249393756454942) (lf 141304358772929)))) (node (node (node (node (lf 147339658756124) (lf 3416479) (lf 147339658756124) (lf 147339658756124)) (lf 10994520702001000833058) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 10330573015638421454856) (lf 3408183) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105564995961000) (lf 14832738501) (lf 1892455)) (node (node (lf 4228128799) (lf 3391859) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 7449927759)) (node (node (lf 10773132750418941878306) (lf 116560715481146) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216705567) (lf 53332555816989) (lf 208915598639164))) (node (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 7969714099905612644488) (lf 3522881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824083) (lf 14966972619) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 3416479) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 66526426865689) (lf 203416228479026)) (node (node (lf 1368103) (lf 138551351017536) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 139103322218715) (lf 1153060608667254972))) (node (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (lf 3288719403) (lf 1044953874094915720) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3424597) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 6107586627) (lf 15638241449)) (node (node (lf 106113677893785) (lf 119856968712216) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 14564368537) (lf 2089207)) (node (node (lf 126455515504802) (lf 139652607492186) (lf 126455515504802) (lf 126455515504802)) (lf 141300197728433) (lf 9298167940976811344028) (lf 140204310257855))) (node (node (node (lf 954862087519248530) (lf 3457321) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819226791) (lf 5436448843) (lf 13134550210374361710628)) (node (node (lf 4093878293) (lf 3391845) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 51133264076821) (lf 7315693645)) (node (node (lf 87650737709102135901454371) (lf 1376296) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7084401006900703232156) (lf 122610379350171) (lf 1153058410315186360)) (node (node (lf 101716168335497) (lf 2031736) (lf 101716168335497) (lf 101716168335497)) (lf 14161584323) (lf 123710025195679) (lf 141303956119745))))) (node (node (node (node (node (lf 548899) (lf 1157564758855778496) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 139654889193596) (lf 128104447385737) (lf 128104447385737)) (lf 14161633475) (lf 140202833862815)) (node (node (lf 1252017190694215698) (lf 3178801) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 26941189365801) (lf 7315529805) (lf 130307497681061)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 1116998273120764072) (lf 12544200348022960848916) (lf 68726792429613)) (node (node (lf 12013854883) (lf 105565196386356) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 138003676356811) (lf 17114833147))) (node (node (node (lf 647215) (lf 3383707) (lf 647215) (lf 647215)) (lf 95669055742114) (lf 15369674949) (lf 12986944728738600452128)) (node (node (lf 88520954929289) (lf 3359035) (lf 88520954929289) (lf 88520954929289)) (lf 3557187619) (lf 7449747535) (lf 13208364209916567371814)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 105015911276699) (lf 14966907031) (lf 69826438291503)) (node (node (lf 99517413499043) (lf 1523770) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 68725718605853) (lf 141304224768221))) (node (node (node (lf 10403111059) (lf 3178773) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 13356277897) (lf 1859683)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (lf 29140480991253) (lf 8781650092566125297862) (lf 57731273498665)) (node (node (lf 53330676293663) (lf 3359103) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860077) (lf 14564368537) (lf 2056419)) (node (node (lf 6912548903) (lf 126458065109076) (lf 6912548903) (lf 6912548903)) (lf 1441187619047604256) (lf 139103053766861) (lf 210015244501054))) (node (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 6107537483) (lf 1876069)) (node (node (lf 981886983952629915) (lf 3490139) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 14295916691) (lf 7315677259)) (node (node (lf 1008894837821505688) (lf 136349643374616) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399665309) (lf 16711884953) (lf 25233924184)) (node (node (lf 57727649128485) (lf 138553498501216) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595545760) (lf 53332690034767) (lf 9445881518900173848766)))) (node (node (node (node (lf 1597603) (lf 3195139) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 10671546515) (lf 3375413) (lf 10671546515) (lf 10671546515)) (lf 1369129474381430828) (lf 14027432139) (lf 128108474179749)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 121510599237829) (lf 138554371768524)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (lf 8523358271) (lf 9224371956933029675162) (lf 17114816699))) (node (node (node (lf 1695919) (lf 3178765) (lf 1695919) (lf 1695919)) (lf 3288703019) (lf 179225630400578) (lf 141302345490653)) (node (node (lf 119309428007063) (lf 3195197) (lf 119309428007063) (lf 119309428007063)) (lf 417811) (lf 7449731143) (lf 135805726957799)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 9224227824150620029082) (lf 1108007568621060246) (lf 139654017630414)) (node (node (lf 125905692598437) (lf 116561118134336) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 68725987057741) (lf 141304224653501))) (node (node (node (lf 7748434236364146507923) (lf 3162391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685025453) (lf 15638077637) (lf 6778806307)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464594523139899412) (lf 15101206735) (lf 15638257893)) (node (node (lf 53330676293657) (lf 3506559) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311925) (lf 2040025) (lf 1859763)) (node (node (lf 96218610196643) (lf 139652204838996) (lf 96218610196643) (lf 96218610196643)) (lf 141300197744829) (lf 123709890928797) (lf 141304358953183))) (node (node (node (lf 99516339658901) (lf 3522851) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 113813212455107) (lf 59930162520101)) (node (node (lf 2214830107) (lf 3342687) (lf 2214830107) (lf 2214830107)) (lf 170428463366166) (lf 14698569923) (lf 1630363545496207434)) (node (node (lf 2617548835) (lf 102265856147496) (lf 2617548835) (lf 2617548835)) (lf 106115557138605) (lf 52232909905947) (lf 141303956299961)) (node (node (lf 10920940892388331929608) (lf 136354743648356) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 4765294659) (lf 69825498701855) (lf 141304359002305)))) (node (node (node (node (lf 11342651529) (lf 3293443) (lf 11342651529) (lf 11342651529)) (lf 1400875) (lf 13758931139) (lf 9371954918371161129118)) (node (node (lf 48929945346069) (lf 3506485) (lf 48929945346069) (lf 48929945346069)) (lf 106114751766697) (lf 14027432133) (lf 1044961022799544484)) (node (node (lf 8117414157133615939732) (lf 3309935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051498) (lf 8117540287063797563540) (lf 1135037413527748780)) (node (node (lf 55528357437477) (lf 138550545711156) (lf 55528357437477) (lf 55528357437477)) (lf 4228341791) (lf 1810525) (lf 68726792364093))) (node (node (node (lf 1812111379) (lf 3293453) (lf 1812111379) (lf 1812111379)) (lf 3288703013) (lf 1695943) (lf 141302345474265)) (node (node (lf 101715094446217) (lf 3375425) (lf 101715094446217) (lf 101715094446217)) (lf 12148170915) (lf 14966989007) (lf 9076870068535266394310)) (node (node (lf 12819095707) (lf 3219847) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 1777753) (lf 811091)) (node (node (lf 1026915284316102818) (lf 126456722931776) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019871287689374) (lf 105180088500219139439820828) (lf 1153060609606910140))) (node (node (node (lf 46732801122323) (lf 3408153) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 1044953874766020804) (lf 811075)) (node (node (lf 102814874558611) (lf 3244369) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 6107603027) (lf 15638257833)) (node (node (lf 106113677910169) (lf 102264782405656) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 136904298930389) (lf 16712130791)) (node (node (lf 95668787273890) (lf 1785946) (lf 95668787273890) (lf 95668787273890)) (lf 141300197744801) (lf 139103053717661) (lf 141304358756543))) (node (node (node (lf 810733705035423890) (lf 3162407) (lf 810733705035423890) (lf 810733705035423890)) (lf 11745452199) (lf 113263389532354) (lf 57731139018789)) (node (node (lf 2214830101) (lf 3490145) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 51132995625029) (lf 1630363544824922154)) (node (node (lf 2886000675) (lf 123156577386536) (lf 2886000675) (lf 2886000675)) (lf 139101174472861) (lf 12765570287405265141786) (lf 141303956054201)) (node (node (lf 128104447402149) (lf 136354877866086) (lf 128104447402149) (lf 128104447402149)) (lf 6644392003) (lf 15101321435) (lf 141304224751841)))) (node (node (node (node (lf 1417373) (lf 3449251) (lf 1417373) (lf 1417373)) (lf 96218878664867) (lf 125907840311491) (lf 53332690018337)) (node (node (lf 10330573015638421438472) (lf 3424567) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105564995944616) (lf 15906480325) (lf 57731273482279)) (node (node (lf 6375612447) (lf 3424627) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 990910679573102740) (lf 7449927727)) (node (node (lf 10773348923201055662114) (lf 119859250413626) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8523341871) (lf 51133398294605) (lf 1711436585126035516))) (node (node (node (lf 5570224147) (lf 3244303) (lf 5570224147) (lf 5570224147)) (lf 7315234853) (lf 15503777987) (lf 9445746397716005191840)) (node (node (lf 7969822190145161576596) (lf 3547567) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 837768498751226002) (lf 16040714443) (lf 9076870068535266164902)) (node (node (lf 14966841503) (lf 3441021) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 66526963769369) (lf 2056439)) (node (node (lf 2751782947) (lf 139650862661696) (lf 2751782947) (lf 2751782947)) (lf 35738356260913) (lf 123709890977949) (lf 2089087))) (node (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1044953874766020744) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 6107586579) (lf 16712016041)) (node (node (lf 123705863938201) (lf 123155503644696) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 136903762026649) (lf 2023655)) (node (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 141300197728417) (lf 9298167940976811278492) (lf 9445881521099734106334))) (node (node (node (lf 954862087519273109) (lf 3522857) (lf 954862087519273109) (lf 954862087519273109)) (lf 16040452263) (lf 5167996997) (lf 13134568226422339960868)) (node (node (lf 6241361941) (lf 3424613) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 48933972254741) (lf 7315693613)) (node (node (lf 11208532131) (lf 136350717116456) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 121510733439179) (lf 1153058410315055288)) (node (node (lf 97318121808009) (lf 2064508) (lf 97318121808009) (lf 97318121808009)) (lf 15235326147) (lf 15101321423) (lf 1157564759124410592))))) (node (node (node (node (node (lf 141841429446674) (lf 1157563659344150720) (lf 141841429446674) (lf 141841429446674)) (lf 128105521160329) (lf 8338874188302428700867) (lf 14967070927)) (node (node (lf 87421443301523) (lf 3211569) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 6241755205) (lf 125909316706469)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 12544200349672429617172) (lf 13429788191944442740780)) (node (node (lf 15235080355) (lf 116560312827956) (lf 15235080355) (lf 15235080355)) (lf 69823350956091) (lf 122610245001371) (lf 16980599003))) (node (node (node (lf 148439304618014) (lf 3178761) (lf 148439304618014) (lf 148439304618014)) (lf 102266259734699) (lf 125908377247941) (lf 12986944728738332016672)) (node (node (lf 101715631349911) (lf 3391803) (lf 101715631349911) (lf 101715631349911)) (lf 3557187603) (lf 6375989323) (lf 13208337187768711561254)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 105015911211163) (lf 16577716375) (lf 13503584176538181550126)) (node (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 53332555767885) (lf 139105067180253))) (node (node (node (lf 12013723795) (lf 3195157) (lf 12013723795) (lf 12013723795)) (lf 12684992683) (lf 15638077639) (lf 6913040483)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (lf 1387141674136125476) (lf 1712209) (lf 66527500754985)) (node (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860061) (lf 1843417) (lf 2056403)) (node (node (lf 6912532515) (lf 1736788) (lf 6912532515) (lf 6912532515)) (lf 1441187618913386528) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 6107553867) (lf 59930430972003)) (node (node (lf 981886983818403986) (lf 3277149) (lf 981886983818403986) (lf 981886983818403986)) (lf 170428463464486) (lf 1794259) (lf 7315677227)) (node (node (lf 1008911880453079196) (lf 138548666662936) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100906021045) (lf 1794139) (lf 206716307046488)) (node (node (lf 10920688686960707141640) (lf 139653010145376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 69825498701915) (lf 9408965512754617893054)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 8560118005452542083208) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 86871620378770) (lf 3391797) (lf 86871620378770) (lf 86871620378770)) (lf 97318524526761) (lf 13758980293) (lf 130307497435301)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 121510599237781) (lf 138554371768492)) (node (node (lf 29139809902627) (lf 126455917625396) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956079) (lf 9224371956933029609626) (lf 16846119099))) (node (node (node (lf 13825851550) (lf 3195149) (lf 13825851550) (lf 13825851550)) (lf 3020251173) (lf 13893165251) (lf 123710025179345)) (node (node (lf 88520954912905) (lf 3277117) (lf 88520954912905) (lf 88520954912905)) (lf 3959840803) (lf 7449862223) (lf 131407277777095)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 1108004269683425430) (lf 139654017630382)) (node (node (lf 125906229469349) (lf 119859653066816) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 68725987057693) (lf 141304224522429))) (node (node (node (lf 1220629) (lf 3211543) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 15638143173) (lf 843875)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136010772) (lf 15101206733) (lf 128108608659625)) (node (node (lf 10625612834976808796184) (lf 3539327) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723839311917) (lf 1777817) (lf 1728691)) (node (node (lf 127004935774371) (lf 123159932829786) (lf 127004935774371) (lf 127004935774371)) (lf 106115691389089) (lf 139103322218701) (lf 141304358953151))) (node (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 1946378261) (lf 3375457) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 14698569875) (lf 1630363545496207402)) (node (node (lf 2885984291) (lf 105564391079976) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 12765570287955625001034) (lf 136905775456441)) (node (node (lf 10920940892388331913224) (lf 138553766936676) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5033730115) (lf 69825364451407) (lf 141304358969569)))) (node (node (node (node (lf 11275534473) (lf 3326211) (lf 11275534473) (lf 11275534473)) (lf 3959791659) (lf 14295802051) (lf 1843297)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (lf 97318457409704) (lf 14832771277) (lf 1062975421309026468)) (node (node (lf 2214846491) (lf 3482023) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051482) (lf 990910679573217428) (lf 1957999)) (node (node (lf 55528894308389) (lf 139650057355316) (lf 55528894308389) (lf 55528894308389)) (lf 8523341883) (lf 53332555817045) (lf 208915598770268))) (node (node (node (lf 3422724115) (lf 3326221) (lf 3422724115) (lf 3422724115)) (lf 4094042157) (lf 15503843527) (lf 141302345474257)) (node (node (lf 119309428007061) (lf 3408193) (lf 119309428007061) (lf 119309428007061)) (lf 12148170899) (lf 16040730831) (lf 9076870068535266394278)) (node (node (lf 14966579355) (lf 3375485) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 66526963769429) (lf 811059)) (node (node (lf 1026919682362613922) (lf 1572928) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1144019871287591070) (lf 123709890978005) (lf 1153060609606779068))) (node (node (node (lf 29139004497941) (lf 3424537) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488486564) (lf 972891882010476680) (lf 811043)) (node (node (lf 120409073885339) (lf 3375445) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 5704933443) (lf 16712016101)) (node (node (lf 123705863954585) (lf 105563317338136) (lf 123705863954585) (lf 123705863954585)) (lf 95507501207548606221221916) (lf 123709622493337) (lf 2040055)) (node (node (lf 126455112851618) (lf 136354072559706) (lf 126455112851618) (lf 126455112851618)) (lf 141300197728441) (lf 9298167940976811344076) (lf 140204578824415))) (node (node (node (lf 954848893111279762) (lf 3227943) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819226795) (lf 119860593524939) (lf 13134568226422340206660)) (node (node (lf 4093911069) (lf 3514795) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 51132995624981) (lf 1941613)) (node (node (lf 3422871587) (lf 125355600674856) (lf 3422871587) (lf 3422871587)) (lf 139100905971885) (lf 122610379350227) (lf 136904835801273)) (node (node (lf 101716705222823) (lf 138553901154406) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 123710025195727) (lf 141304224751809)))) (node (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 102816082665643) (lf 125908377182403) (lf 53332555800609)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 15906611405) (lf 61029942616103)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 14967054535) (lf 8523735119)) (node (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (lf 8523341855) (lf 68725718605909) (lf 1711436585126035516))) (node (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 15503843527) (lf 9445746397716005126304)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 14966972615) (lf 9076870067985174806694)) (node (node (lf 8191210140627843104918) (lf 3473789) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 15101272277) (lf 2023651)) (node (node (lf 56627600613411) (lf 119860995244116) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 121510733455565) (lf 69826438225983))) (node (node (node (lf 10182836931263069331474) (lf 3244315) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4228259887) (lf 1044953874766004360) (lf 15504007363)) (node (node (lf 120409073868947) (lf 3359067) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 1745107) (lf 1117020816129425576)) (node (node (lf 123708011454621) (lf 125354526933016) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 16711950553) (lf 2039929)) (node (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 141300197630113) (lf 9298154428528259072156) (lf 9445881521099734106302))) (node (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 7315497035) (lf 130307766132963)) (node (node (lf 6241624093) (lf 3457381) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 12544200349672429731908) (lf 8389501005)) (node (node (lf 11476967587) (lf 138549740404776) (lf 11476967587) (lf 11476967587)) (lf 9298023808193998979228) (lf 121510733439131) (lf 1121531562716496056)) (node (node (lf 128104984289445) (lf 2080894) (lf 128104984289445) (lf 128104984289445)) (lf 13624729795) (lf 17114603743) (lf 1157564759124410560))))))
set_option maxRecDepth 524288 in
private def p2457713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x304619a879a981f05343114c0d89de0382605ca530cf130263ad8750980f1b0c509c73b14261d9a602c7870b761eda601c4750b2530061c38ada95371d6c54d4bff8f0a1eca5feca9d0cf12fee33187509177253c1e18823904622ea5fcc7190d452fde3c687de97eb28545ee4bf385520ba250aca1511f92fc6361876097df1c643524bed8d921d825f5c2e703be0f025f4c38305d12f9e2d4879697cb07143534be394520ba25f0c7110f712f7e32486fb081e19da5eec6f90f312f6e1738a39965e2272406c9351019203e407840d147128ce519802697b308ec11a83c697af0a841744bd5866e0f0a5e9c1bb0d492f460e286a4979f0a8c19b82c6979b1c645c1482d905a006a5e5cb010ec92f2650b8928945f016c280480b901628ba5e3c939178b1be43cb4bc38ec2016c49788210a012f061a6879a977f016c1644217842e08642b8856f018e032c23484651459232e49988ca977b0fe42478428977713842c64945904a25145114bb9808e023a560c37515812ede0e986ba976b139c26f85de975f2ebc5d9c5cf0e121eca5d7cb0d175d2ec60af85d10c792ebe3d987b50ba22b025d6c7dd0fc20eac5334715893e008c2e887149757126c2144ba786e61c243858ba69753196434a4ba7946e008c5d2c3750f6d0dce3d987b506e628da5d1c5e713ad28de2e38a3697430bec0b080c0973f0dc416f4b9d886e1ad25cdc74b0a312bc62a28af096df24b43b14897912e2dbc3b14b9988321a525cbc38d155d206e40d88f10c452e5649387609727249c3b14b91839a083a5c7c17d05b92e3637b8690971700540604b8983761afa5c3c5cb084a14725c2cab9124d2e0e1c687c297030be43be4b7f8f2e2df6551893696f71b5c3bf4b79928e23e25bbc38d0f892dd62b2878296e715943be48ad926a22b25b8c4d30a652cf62518b3c96df208c4984b6d887214ca421c2b306b60b7240cc0271032210a5b5c343062d2cde2738b3696d3037c1994b6786e21eda43ec82310f92d963618aaf955e1d8a5b1c7230f812d8655188f896bf1b743bf4b5d859e2d6e5ab879a96b310943484b57942a22425aaca1511b52d4e32386a296a3191c3534b4f8c9e1a925a6c83b0e42009a5a5c61116931ca43ee4b4788721ad2477caa311dd21564478854968b179c3114b4384f600ba40ec81d11e52d0644788b6967f17ac3138b3d894a1f0259dc8ab06b12ce6179877c911f24ec4474b378bea14b247dc93b11f5216647b8858966b1d5c599c54315c12cc63ab8a68965f2a1c3e14b2d8e321aaa595c4210a252ca644c894711692c9e40e892890b724cc42d4b25925224ac45c4b23827a0eda590c4390a5d2c7e38f87c2963b009c067883b10bb24d442e4b1b8e321f0258cc36706592c5e16d8696962b109c011487b867a1e6a40fc81f10f52c4e39d888d128e2462588c6d70ef12c3e20d8512961b1c2c0114ad78eb62b5a585c4310a5d2c263ab86d3160f0bf43bd4b0590ba24d44274b03897211d23b4c7690f362c064938aff927624e257ec599103624e43cd4afb8eae152457cc7fb0ef12bde2a1877e95eb150c3be4af385e61dea578c4df0a5d2bbe2a6877895db289c4464aeb85fa2ba636e8ab695cf1e341d38a2495cb1e1c2c64ae390362412570c6dd15652b7e2a487570fde2b7636e877895b7179c3e24ad98bc614b256bc4df0a7e2b562ff852c95a7182c2994acf89c22b3a568cac7058d2b3e2db858c959b0b2c565c823112d2b2630487e0958b2b1446c4ac7911e2b1640d8ac3924e1d92560c37300452376493893b111e0b2a410c82111b92afe3fb877c957b0b2c44ac8dd11ee225255dc2fd156d2ae649d88d8956f1d5c55ac54d0efd2ace17b877e956323fc4494aaf924a2ab6412894515052aae3a287b495531e143da4aa785de06bc1054aa5924a2a8e4a38944954329c44924a9f8cf62a765298766953718242994a998b321e6a54bc945104a2a56492876490ef248c43b4a93862a229641288a495231fb43d94a8f88722a02546c42b15012a2e3658778951315643bc4a879256252a542c4390d75231e49188c695071c643e14a8189be15042974a7f8fe6151c2ff864094a329444474a7d8f0a1fb453dc3710f6929e63ae84390da2153435d874b0a5d29de1518343058d29d615081c505961a9c539c88d14e3251c4814a6f8936008a536c6470cf129ae3a987ef0ac61df252dc49114b529a626f85430a59299e2608a5e94cb073c36986ba94c71d543a84a618c921be4376490d928e243252fc27f005d297624982490045296e24987b294b31d3c190858c94af087c1974a55875e0eb40174a5391f6294649d8926949f0b9c3528a4d913e242648b89089497071c0e48a1b9436001a524c18d0d2d291e3ad83af0c261f9a522c1130659290e06f858c94830e9419648ff903e23fa51fc1c505cd28f629a85289477206c44782c8947320340034a378b8a008a51ac54f0a5d28ce41d8a318036203c4174a2f9012001a516c00700362024499882c94570b9c514c925144f251c44c4a2585660d6c1964a23872e1f0a510c34d0f31287e21c8528885f10bc50ec473080d286e013880d126a20ea50cc83b004d285e3cb8a15903a24f2509c919128e2492508c4e909d6003a507c1cf0d7528360388518941710942894a0993f6281e4f586c313e5) (ReplayFast.packedGroup 6 0x5fc48d4933832e29da495c06b12470b8416f8251036924862ac8c82923f0a8c0cb82c6923b15645bd491b848a06ca48bc2a9070607141738b290781244e0ca8a6c91ef1b1455848eb8ff22eba472c4e9192523863c78c5891bf1e2458c48b38eaa299214cc26d0531006e459801a800f22cc003402791d6009a40ac8eb102920ce4898832902f244c40b48139226204a444c91311112046491881090e3248c438485192462142424c923109120ae491882a919b24d4466487f926a21fa423c935108d21d64998874909b24cc42648419256210245ec93b123520fe49d883e914f24ec47048839276229a436c94711bd090645e8240906f22f441b486b91ee23920bdc91702f51cee490873a90d3247c39d4841923a1cea120c883048105ee435817a907f21a40bd483790da05ea013c841004d20ce41f8026803720dc00d48319062006a40bc8330035001e40b8006902b205400348139026001a408c811000d34fe36086c712f606bc21286950e96196c32e800f00d6146c3a682e302261a6412a849f004530f60248c3c991b13bc6464c5989de3162660c64719812cb63278b2c9a7b1e243db4b078db22c1a58cc2b316312de63628b78976f19845db4bb18ff22ec2532c66114c929663a48a589a771b5c55b43b58eae0ed2697c7f71a5d337e1778cde951f1d745474a478f1a291a658c48f196134e636c877e9a6f191c32886531013001c0ce8809126621ba14cc243053134d60a683c29a67044c2f08d3180420dfa697c78919f934b635d81bb17b534ae1c08c769a5304b42994929925614d44944d278a8e14a2692c39d0f85348e00a80c29a4319645a3c75d168d224649588909a3f1d743a84d11835a1a4a487c93b121d20ee3a98bf6905f345438f8027107624d44178d110e021bfc00d4d1d8eca24e649c89269a3704dc19648399072009a68cc2490449345e3ad85ff0fc134562d78d1386aa1e6a688c7990f2e0d541a985ad003509ae135826905cd343e1cf8d0d8bda1f12685c05706aa0b22684c0fd059120d600d88eb1069341e088863a9a0b1d3c1964d038b3226fa406c80d000d230e47588c29a031c644e648c19246230267fc029044922fe49a88be99fb0d843da4cfb8082040c03d4cf9848a089267bc18503060caa67ac5990f2d33ce0e884bd0e6524e649d89390f3133c6122832a99df04c40b24a0f8eba1d2c5078a1099db06ec1754ceb8e8e14a2674c1c70ca61a92673c7470e7a14b2645c5e3191533963a0852a8f031d5c3c04ce38eae1dfa670c4190d21337e0d7884299bb0cd41f14c8f8576323a66dc5e30a513366218852899af18243f34cd589ce1d42669c12b020205923c0c6dd0f011c3e21186908e1b1c34010870e987b012c61e4cd1999a1ee2667c2a9072e0c5a666c01f003a1c42665c4e10b821edc5dd8b2f8b120954534c10514b6008a479c4370d750ed609c813d14d10ece1da8029076503de49e88f30b5e1e6c07b8622920f2cbc4834cc994a20b1a663c5d50ba6008a662c5cf0ba2008a101c2030402117a661c01f00420dea660c6c30ec62a843534cbf85c20b740878076997b1e2c3c789aa99770aa41c182e69237246c39d4a4f8c9e293a65cc1a30d2532de0e28ca70d4532d626f8cb38a86145a558c19715622de2202c58d0b1e101423a4839926620e2558cab1058d32c61fc8474995f1f9c3ee83a7100d32b65e58796995724ac494c9290ec932a615182c6994f29341734a178fd21d4c63948fd942e23f2652c2d90d29236e49588da9947285433c4ca1925623f242bc92b10ad327e3f8877c99330a8464c8bc0993b200c3be4c3b8c8e1b1461d4c818a82320264dc64f0e322f4264cc93d113a0ba264bc06b05bd228e45e88a2992b01240704c938eba002c21e808f0a6532461c087c2991f01141964c8d801601146014c8b8ec22a943e04c8998ea1f1215ec2bd0ea1321e3b189291256252c58d4a878e761f04543891c990b30943e04c838da21dfa5e3c763124e24ec5e34c8189be1d7450f4c7f871a2f5a63ec87b18f724f463cc92b12521d8a63bc7c318eb2a943b14c738f0a1f72638c761170a13fa637c6cd0d2131b63ad852898d7137c2944c698cb206bc367869498cf0e1c3e14c658eb61f725e4c6490cf120f641e80268fcb2f243b047e38fc61cf43f247778eee0fa2631c8ef0c45318661382e891eb23dc47a4c5f882e146262ec225065d316e219840698b3002c06f8c0298af1d6c2964c5586861e6a629c6c10ec52bd63ab8af497cb191c5f24c5194e224da627c79b032e250c56582c6989b0acc1964c4b85720892624cb7d0f35311e3cb8c4596fa1f02621c2a1058d30fe0278c3e98830e0438b87de920701ac1714825924a20944818bd0903b14f440e4305860a01c41844c3f8812146261ec8d90ea12de60cb8a6c91332de444c4c3b832e19ea61cc551170130de29b8760986b1d5c5774c338a6e1d92618c6f70ced30be21c86d10a9a1172616c539181d30ae02d82ca95c7071439d86a515c6246a614c38d16ee0b9c613c94b113b24ac44e4c259296308e495890698431d5c3688778983f0b2c27e867a983b14ec02d8c1b958a14025e1c53b1785306629d8764982f0cdc18b4c158542246641289190e752366004800b0cc5206e40d88d8903b05343b28623103a24a2609c3810f89)) (q (ReplayFast.packedGroup 6 0xa8c6de4d6d938e14dc3b28927124a2a8c6b689d49bcf0b2c27cc73509f219ea6b6c7c1114e0a8c26a8d6c9bc305f40ea4217842e30fe55e8d4295db0e6439087c2957b179c4ea46e595da247a142c05b157a28ba120c54d0ef9085e4a488a712960a8c61f89c913ae13542cb85e7108215c42b780c7019603241fa8949114e253c10b865708ca119c372880d101620b450c833f03260a141204c3f987e179c6f04c3f987e37864df8de113a237963ab854d1621378e26b84d9101537861518649032e1d5c4a58949117a15344488ca10ef21b046eec67b09f20b2a61fcc3f1bb9377e3bc877d1bbe0bfc4af86cb1b4a25826efcda51bc137763ab894b11b637742a682a30ef21df46ef84d50b2e2a1c5178de105fe257c36589609bc326cc36589b49bbf270c3658da5138937764a7882312962fae44e889105462faa6edc4d50b2e085a61fc9490546192445e84d5138d06f64b985e712e2165c26a81bc945f14e451741bd8546350c4a589491082220c4538c530cae085c2b8856f018e032c064846508ce2044418883d067e0e6418a417b89be05ec0de897513ba262c0cb82a31bb6278c3648763124e192461f4ddb87e21b042a182a312ea065c4f384df0c922aac44d89491a860e5c1748dd98bc601fc59841bd837a26426ebcc53117a375626e88109ba70e1c644483f83be35aa0dec9ff02f606f44bb8973107e1b041f8897d0d8625e42a08dd4907f179c41f897d0a86374c61089789ba71d5c2a186490546137c38c87c11296227461186a3085614bc03f8d9e907f179c6cc8762837b27fc0bd82a309be374c0de85e30bce27444eb8649032e150c3ab83f10a521b042158aab120a2fe464089d2837b374c0de86c113f60fc62a182198eae1de20decdd3037a25243e087190a8227ec61089f2837b374c6eb81970c920a8c47d888f117a19ec1f882cb0072065c32488fb0cf21bf437d888f054632a41a08831102208640de883e9baf27b42a187570ef21b446d289e89ba715046e986c10d921b1c4f48dd599022a3c6e2813b0cbe198430a800f1ac6022400b4dd38a820a8c26f8763124e27ac3248dc9832e2aaa61fc541155723ec447867b187e0b2a0bdcdbb1556178c6e489e712ea273c4f1898b0bde17c4640817b13bd372655585e31b7637242f3897313ae32044e98dd18d8e1c643b18dcd928a24926e4caab0bc636ec501898113b6265c2f285e9190227e40bdc6c70ec6249c0bd892c98a719540dfc4db117905ee48482a30c9e22f426e84db037e1a9438e883d102208640c7817a837f070c0df8a1a955736ec26f8c53140626045028997054637244fc86c70ec6249c4478dcd084a15045558519137a013c6e7c33705913736501898113f21b1c3b18927111e0a8c26f84250a8214646db804f198e0b24165870b066a06343da87450d2d372632c86cd1b89321e2a2851298a727846dd89fd18a625ac4c98dc9131e1b1c6434dcb98ea1f026e4c4df0d9a350c4a58b270eca14d429e89531a43109454784390a32028422d4c539a42314c58d894b129e22446118b271046372c4be8aab13720e1c19b8dbf1b912aae26f84250a82144c2e98cc715821c2c55586909b97137c3b28535084a144c663870b0d221a643a282510f69372619b838712fa0f0465481df17dd314e6908b1b12962c9c6298da512f9370e654818d0d2536fe5e781e5078134866df84df1a42371c29a82a31b66252c44884250a261464663804f0e160b2c0c686989a4336fc690894b164e370c6e3c6591b8b32045478b47098604ec30a4dc38eca27d2690cdbf0f821c5c6908db29b831a543488253036536fe3608dbf12962c9c366876313e936fe3668db29b6f36dc28b4dbd867e064c1634dbb8a8636e63ab8b109b6f144c0278689059236d619a87ba9b671f046d8c71913e536be10b83149b5b0e5c6b54dab9026214a6d4c823129d36966a18397038a36926d3c89d1ad536966138d6a9b470b2418b8d35078603b401a81171b43033c030884910bd367e1cb82e8950f193c38c8a869b3b196436587550d69366e3b28d99924a365e5518d4297d70e1c19b8beb1951365633c8a190df628c26c9c39b073228ca6c8c0611026212a6c7c0cb1459360e2ae8d829b1b21244184d8b854222f26c4c64f13d1001e20980071189361e15488bc9b0b0a8c45e4d8385fe1df26c0c94b0c9221026bfcd6f019935f6428883c9af7053c40b88669af30a8c55c888f117a0b2c654864b0c9a017402a833f101620b42d38d77881e13fa6bac64f117935ce32388bc9ae3218c0a74d6f90ba28626b6c597117a1ba42b74b3f8c462cfc2d38a32923f0cdc48f4d6b85520b9a6b4c9e30b32275a6b3c6111acb184c0174d63896a12fc22e4d61801e100c2974d5f87060cf41e04d5d80e60dbc16f4d5b884e1a5a6acc27904fa062a6abc1d30d7d355625f84bb080d354e0a6862497df193c5f74d499a8635226a6cd4d1aa31be44f84d4f826e03826a6cd4713e1352e32486f90ced35265bb89989a8f192433b4d458df227aa6a1c3970f8935064f8898117ca27e2649c2b50ea1316620b8456975f197c35a4b19856a1d440c082dc95630b7c17282b5036929b628c8517093617740868451018529964ee853d12bd251e28c81110a2524ee15b84e50ea124ae00482b7125524d65ab87989237) (q (ReplayFast.packedGroup 6 0x249c492892f111e243c55188f51b3236f465482cb00aa016c0f3839b07320c3443285eb0f7e20e410b882c90cb14dc432814f167d079e15185370eca249c44782cb00b601546de8d99124a2a8c496881f11061f0c3e285ed0bd638545a688391432209c442885d019e0c740ba8011051a079a70ac26104ca09a40f3831d019e217c41580109c1703142c64ded84c209a40f44de784ca28ca5b9c567032e063c0c98ded0a6e1d94493888f1b322e941f9839b07321c7c5a6c5370eca249c55c8b7287e714dc3b2892515461f142f585ed0f86249c4478d9911062ae40c782a307e6064c6f48b4c87e7384c6f384d709fe0fcc45e4de790262044430883d019e379a6f6c787174e27b26f3c265063935e641c8a19105a37a42078506974b14dc3b28927111e36644928aa315721f043e185ed0bd60e645b9c839107a28644168de90816384c408402589fa1e1c2b38025174a37b42f185ed0bd6382c4dc85370eca249c51187bf1af22dcc70a4d79911e23ec29b82a3032e1b246f38d789c2b1d94493888f1b32220c15187b50f660cd42ca8317062a3684709c4d900aa306a205c4d7081613fa707cb271151382e2b384fd1bda17b42f58387174a1f0c151833716820a8c705888d144e22941748d7d00760c5a705c2a31b320b2402a8d7d1c16226a6bec2e904d635f40424e0b91060c5c6d083149c07153c2964ded8ace2e94708486590c6219441c8de917d72cf43104ba592962c9c5d28c3313712e964a588911b320a8c4a788231292220c1c383371bf60c5c18a8ca9059205bc02a80cf16eb383442f40258546159c4be896f0a6e0e1c19b80250eca1f0c3e289270bda17ac44788831b320b2418b831500aa368227ec97b09fa2fac7058b750bc61efc1b9878705460c2c5d287b7066a32a444688a51c292e966f686f7174a380c02d82cb112623fc5bc8dfd13e5380e2e28e0296eb37b44bd8e0f1a861bdc151894b194222445ba4e0f8f0e1ed419a8ca91b2f365c4464e0b92f613f45f587870546384c2f187bf1c1622a445c8e0f0f6e0cd470ac317018a139c2c64e0f861617142e389b7066e383a709c97b17d6382c4a58e119ada1f12705c89119520cdc4db4beb832e37b45f581971a86178c7058b7393d61c2c51b8b729c171e1c18587b5198626dc3c387b50f66171c19a87bf0bc60c2c705888f116e383e69a8e029c171e1c3da87b30b8e0cd4151830b0592016c701ce0312c52fae0cb8ded129e208c4a58beb136d13f64bd84fd1446252c4488ca9066e26dc6f687871296224465483350f6a1bdc65082a316eb0b2c02d8e0f179113f6511897b032e13f42f585ed1bda2dd25d2c7870b8e2e926b6c387136d2dd64a588911b32159c6b689b696e7139c59744fd92f61e1c15187c1129625244a78ca11122208c6de8b75073637ec7058ca905960cd402d87b50dee26dc27e8ba712be19f617f875716e513f602d8e0f0cf219f439a84fd1af1382e1cd87c11c16253c4118dfb136d377e08f82e896eb0e5c5ba43738f0e0dca5bac56712f61f044a589491106253c4118beb112236641518b75066a32a41648317032e015402d80cf10c2216c431814f1bbd383670388109bbf253447a88170b4e188c29a87571bbd2dd64bd87c11296253c4118beb1122366415187870f6e1ed42ca89b71c160b2c02d8e0d1c1e1b043c38ba712be0bfc5ba4e0f8d8a258c4f985651841383602d86f7129a23d44a58ca11bda19f427e840f1af6188a705c1971bd938262a6845e9bdb1e1c6f6483f878220fc6544e0789ae381632a88409683016c69a8b410591380e3ab84e70f0e154429685290116022407085931c0312e46fcc3ff08e900964a788231292220c4a58891066e0e1c2b38ca91bf637e40124dff870e00943e24dfd8a9a30826fdc337028a0f0a6fcc33f0f0e0a8c0cc822f12ee0c545d3838712dd37d603f81bb14f100964a588911b32253c411894911060a8c1c383371ada0f0418b82c9004a222601a80cf10c222241454d9985460d046b7c05d059135b64a788231292220c4a5889105460e1c19b8317062a0b241e08035019e096c6b74ccb82f635b46658a051b3237c62f18df11be937de16480ef062d37c64e587191be137d64bf8a01139613846e68d20842f37d432a82169beb1bbc23f86f49b33272c4bf8a0109c236646904df3884a146a690c7630eca1b0436486c70a6a14f44f789f71a42259a6f8cc8113ed332e66589c69b2b19243908d949bdf32c428d4ccb92f61e1c2e087b7066a0c2c66589fb112e37b65d389ea912f065c36488971951332e3c385c10f6e1ecc12a84e106f6332c5974deb832e19f2188c3751582296c24e85910622146a6b6c17b1ada27f26d1c94f10462524441894b11220a8c1c383371b4535b66b689c69b43099458e4b2f8f0e1edc3d98b2f0b19360601a8da09adb0c2c3744ccb820a043c2c8851b15db12ec65846e98f0e17043db87b304aa138466581bd021e008c52d8591062301046a741bd89c21704659417b82f606f44cb898713162bb44c985370eca261c4c589890b2e13542f38927124a229c55185710ade1f143e083110dd222f2576c987131626245768de513192bb615485e71a8613546c04a1b8ca2194c50d42178cae20345768a18837b27844ff817b037a085c55e8d6c9bd316ac2d38a309b7b) (ReplayFast.packedGroup 6 0x396632a88bc9caf031c2b8417b82f6350a588c6591621395638c89f69ca7392c2c84e51826e16420a7c14f1c9f20cc433462799621642241c6270906188a725c103008201d26f8c5451c9505ee0bd8e4f0bce27642788df09c9f179c0bd89d50bc60c2c726c5411c9528a636381c50ec628a46b54e4b89c21e1c2e085130a2e2eec2c48da182060104070831d87f2123c6d0403d807a00ec45e86eb063939261fc848f00de01940708da1805611d2432c2a310c930fe0e289f282f705ec4f04b118d9a2d1a0f3c2a305920c5c18a8055024636820bdcc3f03ce05ec6a14865868234220bdc5950546178c0bd897f12fa25c43c384e70b1a031430c85eb0bda0e5c3e18865195622a2432c31d062e08c41328de914310fce2458a30842f1d7410b41e79a860a8c2f685eb02f625f44b885370eca0e5c5118e13124e249455c888f144e35f46b5826b00b628bc50c82cb02da2cfa0bdc17b138e159c4fd85eb0bda079c1cc83f282f7271c2b389fb072e14dc3b28927111e21940bd440b85462c421f9c05b0a720a8c3b28927111e0fcc16541e780b614e41518765158e249c55c888f0596063c205417b82f6079a012c025132108ce1a2879904660c52723c39b07322862489c7051225367e1548d9e9c8b0e1c71c4e438f8a0e641cd879b0f2e18845f58345090a28ca18cc31506320ac40674e418ab6282a515c6c7038a28ac3b14e3f8bce350a71cc33d1a69009601289fe9a0716a46814025804a27826e3c5951969224e2128ba8804b224c01283971be627526b8c343112e1d8c4e886c10d8e371c4e9447b97d6188c41c80f51ae10146685805108f614d4718c4251c53137c28c447b8bce2fac3108a191462203423d84db0add387e08680c29be716642f38c5516fa1f125d1c5a918aa24f449b8b27154630cc5d187c4963b047c01d80ce9127387c58e89cd09c226041518025068637cc5018893127a2244164893313e2013c4e685591c55224e4e6898109c237cc501834318aa38a444988ff139a15642ca85130812282c61089f1187627e2714c59505460b240278cb29be727341518343112e27c471c8343112e27c44e68c550b2a38a41a189cd112e27c41518df2963b387c2b380251c6225d41cb82a306862a4c49e89371122229455182c9062e1f0c3e28b1f01de00d4390812316392a4e151834318aa1e642458a931c7603cc07e83171c7b0b2444888a89c7716d440b88e69c7324f44488b2705921d9402785351c5538a656589311c521d9271ac48b0b6a23a4380801a9c63387c2b38025072e38c44b884e105460d0c6fb8e350f8a252c4a4889115fe220c6548c55062a08bc0b785ad1c6f20c44388bdd033938d66fb82a3068617b42f58e35127a24dc44888a515460b2418b83150f8600d46d04e358bd617b42f18df7068631543cc85950b5a18646f3876512fa1d5c2a183f10a26110c6354de78546249c492888f11062a8c65483150f8608f46f34e319bee377a51dcc550b2a0a8c1a187570a8632d456c804f147537de15183431bed377e2b382a30686377c49e89371122229455182c9062e1f1401a85ed019e217c4248e3300c1389629e87649bbf159c151834318aa16b471887c512962524448889d11060c5c6ef8e2496430a8c1a18b211bef345449e8937112222946fb4b218ace0a8c1a18b210f8a252c4a48891113a2bfc44182e918aa0c5c08f85ad1c492c862b382a31c6238cc57f8b2112b1342e68a8b571a1538ce2f585ed05460d0c718893d126e22444528aa305920c5c18a87c300a23682718c5eb0bda0a8c1a18c550f3216b45498a3114321c843e1894b129222444418e25062d2a4e1518a929b1b36340304e2f85460d0c493892515fe223c4418aa318aa345418b87c50b5a17b47124b3d94622cf450c4d7b8e3e20e259ec5eb17d62cf42d68d7b0c4d38b621286989c57109428c4df38592013c6f94e298a6a282a713cca91b7a063c5164e25854636f41648817006a21840674ac7958e36f270fc9ff004a0e5c70f89e09c470a8c49e893710822294375831490b70a8c1a18e23163e252c4a4889115fe220c6cc8dbd18aa0c5c2d88e1b10b620b2711c2a3068620cc41c88611c4631543cc85b10b6620b4549cdbd04662a4c4464e23854624f449b8891114a386c18b4e21862a1b8c3e14e1f85460d0c70ec5a918aa24dc4528aa3062e0c543e187c504ca3872166c05d059938762f585ed0b52315449e88910ace0d0c50c885d1c370a8c6cc82c900aa033a70cc4d900aa140270bc2a30686249c4928aff111e31543cc8dbd19523664164848b031e015427b88311022195448c4beb8bd62faa012c02513210c463c385c10f661edc2708311165d38563aa86be999701fc6304ba58f0e1edc3da870b146d2dce0e2898e91db00cc174440b8a6e20e450c8de908162cfc60d440b80b2014c416840b1019203e47689190cf60abc40748ed8c9a192c4064025804a27822f9c81911da17ca5a6cd7d024e0ba2012c02513f92d066f48a2f167f135c26c880c9643139c3ab855115b3226c4a482e90f8a01fc56c486587e62f3a0bdc5370eca249c4478dbd1b3224bc47a89251546063c1f98ba507360e643df8864804b332c0bd802513fd2c4619b8b4089fb159458842178a9e2c82012c4fd0546159c01283bb12f62dcc4fd85370eca)))) (q (q (ReplayFast.packedGroup 6 0x249c3b186c70d9227cc4f584390eba33ac47541ef87760a8c47d888f1b7a30ec4e38e4913d6065c36482cb0ec6016c27c8055125a2494407881f1052221c00881ef03d609741464e498a8e2ec447587470e7a1e1c29489d5087213546ba89f29877172c6658da3190227ac2048c3b13e5391e2dd85f50c7938f63db87470a2d38ce4fd83970f8a252c44e8b270ec61b0436386c913e627ac32c84390eba1aec0dd8d6a8b3b167427f4ccb8a8e172c26f8a0a970f178c151861713f626dc1c38337170e258c6658763124e2494498888f11062a8c41182c9062e0c5458f87c3078603d409182651641332e2b089fb136e0cdc44b89eb070e178c15186c10d8e27cc32c875d168e10e438b853119961f0a5c3c9fb136e0cdc44b89eb054638cc3b18927111e0b245df804f138e154c5c34e3393f61b1c4f98e33183232044e34e33924e24c44478dbf904636fa711c5530b6e13845054a1f8a8e287a6dfcdbf136d38762d783470f35386e5528c32868b0d143cc4097812e07b26ffc14d0789371e6e389909bef0e1c69a4df3946205141438a189737156436b842517361a526edc14d00c1195632a88109b8f00944ff4daf884a368e26f85410a25360601980849a17151428b4ba389c2170428b4b5789c217045054b219c9e0542012c02513c129b615185950ad232d418b804f1c79228e44882c8859b15945bd4025804a25ea028caff11350096012805111460e5c6f9834314da17b42f58b210b52315449b8aa30f860a8c49b88a5062a099418b893d112220cc50c88611c46136459f80cf031e0b32590cdf3164226fa536c7c512922bfc5364b1d8dae1a4a582cb5718a92c0e5ab82c894db315451dc5a9138d228e012834300a20a8c27888a314da179c2f6839709be2c0c6fb8a3b127a24dc44888a50592360418b4b038546342c2f38e3294db13c41cb8df30f8a25246d18aff135e138451d48a380a200941a187930546228c2f38b0509be1d5c2a18ba31606256c3bf8a6d009e0e5c164888f15b12c162f685e706860a8c2708ba3072e28ec6fb893d126e224444e88a505920ba418b8035010a2c1458e4d6995fe2b6223dcb31196a00fc23d4ba38546342c2f383971c652c0e17f83971be6256a451c051004a0d0c1518d43129625244488aff05923154117c04f1b8d009602882a3004a2e8c4bf87f712de0e1c19b8b0312e208bc2f185e70bd625cc3ab84e7081625442a8852d00fe2b64174888f1106228c6cc81e7129e1f0a117c7f712de0cdc1c382a30f8a252444188a7062a08bc6ed8972845f25bc2b382a3066e0e1c3e2894911060c544a78823129622446548dfb045e37fa581c051174625fc1858d690bc6179c4b984e10f0e17045814d6989e22e8c012805112fe1fdc4b783870f8a252c4a4894f1122208c7308d6912e60a8c19b838711060c5c06580c7062a30a416481751c3935a64a788231cc225442ae82a3066e0e1c4a48883062e031427087870b8216442c68aed0a252e8e0288025174635a44fe483f870e0cdc3e2894b129e224444e8823107d320e3aa8c829b4f1b445a34d698fee35a415189c713aa26dc6d385e709aa165c1c383371292220c4538dae9ad3159c6b48e47129625244a788831046386a641c5651905386e44882a3138e26dc1c383371bf60b246548317006a063c5ba8e1a9c8f159c15189c7136e258c1c383370f8a1f0c58f875709ce154456c888f110636640f34d6d8a9a287a6b4c9c7136e0e1c2054ba3974627f42788051004a1fdc6b68d69129625244a788911046220c15189d5136e0e1c19b83c3059232a418b814b006a063c70ec0611bcf21146efcc53101535a60128d6900a1369e4ea8c01136d35c61c387c49adb009402887f71ad2253c4118e61136d35a66b48abd0f8935a63fb8d6c97472e8c4fe49218eaa24825d1c3971745348657685909747009402887f70ace13c41858ba31b4626da5d1c4e10b821e1c3e285e31607150c2c48bbb0a2e144c7248e4a9003353c2c844a98ab2282a23dc54309c232d42898e4b00ea0fdc2c5801f160505ee728858880a300940bd8793100235c44f18343054601441cb89c91c3a2e8a028c9e312fa0eec1a182a31a42275c6b485e71be631541cd8399127a24dc4a0889110da2a8c47a8a77059236f449987c1031e013c4f6805108f614d471584d3123215bc2b883f50952032c4068e4680a3013c0284d7193c205ec1a18e2f1b4e252c4a48891164e2bfc53b87630f32063433986c10dee35c44b88e2d12ed35c60bd8e2f138e05ec6d3894915fe31542cc894b164e34846b84da782f6377c7178971072e1f0c3e28b1f0bc617b46f387650ec618646408c5512f224f434f8da69bcf37dc1a1892715fe31543cc85ad1bcd377e0bd8e2f1bbe271a717c5a918662c0462a4ddf82f6350c2f38d21072e38bc6b84d21872e37dc27883971bbd05ee4f0817b1a4227ec4a58b271c9b1d946f8c537138d34861858e570bc6179c6908a011c9a275a690ce570bce05ec4a58b271be225fc4ec84e11a4137c60bd894b164e389472b85e70bc60c2c72d89511be225ca72bc17b1cbe39722cdc59b1cad39861c383371a69397e4bd8e5b82f6252c59387630d8e27cc44e82a3072e396c1744dbf866e36fa72ec97d1296227415183971b4a0ba44fa8e5b80fe2a3a0bdc17b13c1) (ReplayFast.packedGroup 6 0x1edc782c74905bd3c0e08483e69e0304340b24eff820e038a664c2a119921d8a77ec2df05c60bdc0da4efb8eba1afa5ffc7eb17fd37b60e18ded0d493be60c882a505953bde2af8c20970b2e142814ef58bfe3202582cb0514ed3bce3828ef1869e1e62777c7f51cf10d261a48199059d3bb62f887c49dd71ff41f24099829a0262774c3911465047608d811d0f893b9e25e84749dcb2bfc45b4ee382b218ea12ec26704b905de0bb816d058d097612e83c09dc30ab426c88bc894718a425184c89dbf00cc5164edd86ce0b8a76dc59f0f353b663c287509daf13542cf85009dab0eb4195423586920b1c11a83c09da716a462a4e298a8a38a2768c4ab0d453b3e13f83b69d9b0d341c682a11296253c448889d10460b1c17381df1d970d341e04d6f869635ba592c765164a0f0a764c7890f712f561c18bd49d8f1b4c3bf4ec5881a2042761c07f15ad3afe1a6805b0b523afa760c38d15b13afe1648891127a2f0275ec1d50d7d3aee1cf82e9024e1f126f5c7031bd62f1e24387968f2b1e545e34eb9806a03323cac19705421b243b18927111e0b1c3ca8eb78c92302a75ac39f01060ba233ac8690e7622f44108acb124e140c16586750ecd3ace2e08eb189c2146a757c5e70f8a15c41c080c506593ab62a085189d57004c04e48af86b2205c4574ea985c20f241714ea787de11aa752cb0118653a8e3a987de912b135444a4ea18e821d1c3ee4e9f902e22bc1ab4e9d8ab602ea44ac05b112939ce0148e729d370dc41714e9986b60caa6fdc273052d0e161c28dfa9d2f0e6c6864e9589aa1402749c7ed17593a4617d8cee9d1f17e43f04e8d8ff21eda745c05505913a260cc8349058d3a1e1ce826b0f853a161c682e68cd72bfc3cb8ab9117a19ac27f4e838a96030a605c6c9032e302c3b14e81827a04dc1974e7f8ff62ce273ec64b0c9a202a73dc3010ef924d649a82c89cf3157c3bc4e778ff6157c59c4e75818602fc09681669ce700ac3984e71874e1fc43f04e6f881e10345164e6d923224da735c4bb0b2139a629f8886979306645e44e6780e20b7a732c37706f2008a537c7b50f660ddc1bc8a6e9cbf0da41b58e5e9cc70e0c72882e89cbf331c011849d0f65397637485c10f6e1ecc1b4836b1cb712740114e5789aa165c5174e51917a226a727c249066139264de8383135538f619682470665098e1318175043538d6626833104ee3462719c1af0d2529b6322874b14da19da718c2e91b2e0e2c41c4e278e6e0b1a208c47d082133f63a48cfc9c430d4c38287989c2f193415288bc9b6f28c46db4e0f944e246417482e70ca202040418a4a912b0d0c2cf82c9112a1402706c2f11085381e3ad86110e521f9a702c7f31a2d3776099808e9b6f12ac0948a189b2f0ba413382ea962b145c28c811316292d3600a845a8d171a2c34684a0958f1b243b14a938842368a545c5ef16c529b6204851294a317bc3e0491f89aa15c2454c03f00e9229638b88978d82372a42dc1e112f5209e29d805b0ad31d9427dca51059107be0b9819c83c307bc6e381e109f60e5c2b48555104e271a2b4c569104f0d0c1518827127a24dc44888a5154629dc1648315062e1f0c58f818f00aa048c1328e0d1079209e1a18c550f3216c42d982a3104e224470382c900aa389a413c8a9129638822b4c9c706860a8c30b8569127a24dc44888a5154629dc1648315062e1f0c58f818f009e00d40918265107a204465b89d50ada38122b4c9c7068631545368a9289f70d0c1518617072e1f144a5894915fe220c62a879904660c5418b80f3091620c44488343054629dc164818f006a1b9c4088dd71c0e38ea0f3c24d052d07860f78dc7104e0d0c151861713f6078429a8765158e249c4928aff11062a8c3cc8e21124e2bfc62a83430f32122c44788651b2617bc70b8e3483c30d0c1518617072e07844468acb114a2a8c4a18315062e1f0c62a8265024615a442d8a9283c327ec1cb8343112e27ac15182c9009e38c44e3834305460b1c0f0834305460b2402a8bbf0f862c7c0f38c55127a22745a641e79b320a8c1a182c909f6167c3b28e0f03cd209e41381ee922f24dc436856e907f032c0638060904f27ec6cb8a77072e350c0f0c94b113a2c9c6b581e10ec507be0f7897a8dd7208443441ef83de371c41f882713fa15244db8337070e1fd42f182a3061637744ea85ef0be2245c44688a515460c5418b87c30ada1bac48c49178fea1d5c3bc83370546247c65482c913d6063c5458db713e6271c26a8055122e07141438d6b1432226c4068651117937762dd87870c7a1ecc3db810b19d709541bd4827904e27f265bc4e10b6e145a545c7551515209e2af82a3072e32dc4f581970c921d5c3fd839705461df417f8963104e2234447891909a62b62413c2a3059632a4027805b066a209c4e34cb78ff6178c5d888eb0e8e1cf43bc86c10d9614a44f9842b0c9e1c6465b483f99d620fa6e9c5d10f6d36de2e584df1b6d20fe41f89b69b7f2fbc4f94ceb83de33ac6e34da59bba22f2675c7fb0abe30846d289f283df07bc4bd4c3b8c0217f401741eb832e07aa586c70916192e1e2e5888789be145a0f7cdc703de27f45c389fb136e0e1c6e987c51296253c4488dbe83df371c0f78e32904f172c71e480f9072209c00844f98f0e2e9a0f7c5e313f627f42a38bb103de)) (q (ReplayFast.packedGroup 6 0x884195506d8e961cfc50f506b80ca342a834d06912ee1b1c4f450698d861b244bc506793de1b244bf506593c6165c4eb4eff847e3a7a67ec331065604d477f43bd8f121fb41d387df19fa0cac3f0827909860ef40175063886e1ae2830c6470d8619da82fc62d0bad41762e185bf0045416e3a784e309ca416617081a1001d3d6e3248f5aa0af196c32e800ea0ab39943da905384a60b8a828ccc70e25413e0d78e330d2a127479b504d93fe0e344db504b871a0ba2824c73f0e8240c2801c5ff1a2e319413f83b1200604bc29884470c81411e2ff878d1a2e31941d78a6718da14c4822c4eb011d410e128811306f9410612a825305c92ac603682f1156140fe2d48bc4a07b1b4422c84550aca005a81dc5290a66153c0475039897a37b627385931536162468dc1071ff92cee538852d09be13ac03b4a71807e023a43ec78d075a0cac13c87e6877b04f468d4237838a1b1432381970cf623e44808a71144e21f45658f8b0d4e0b9c1758ded03d20b1c16584ad024a08dc1de80fb10722cea81bc7430e9a1aec5d7903584fa075256ac54915a917262e485cd004540ce3e38c251f15211e423884ea063109450586910d2a251c817c49f205b094c0114ec78eaa3b1a64fc753193d40ae348869908be197400a81b2a053003411250278eaa1b4c35b4a858daa2a12812c2bb20470ae400750218e561f9a7fec1331ff9407e0848162a03b035c198501b886a14a243ac015041121be43a886e9d73058432041238ae615bc0918eb8a03319245095017875640561d4802ea0270aa45095011811a003a807c1cf041d40362a48528a01731145e250098e323e02803c2a9130540167368796a00704e41d850018b26162408380e09fff00742f04ffd808a03827f0c7e11fc21f727fdc98512a6260c7fcc3831c713fde39887e69a07191c35186c512f5273e68189c10b3e273a7fac08900f6030a7f9c49108e93fc6111832a9fdf3fb42c98589020e125c2f04fed896212342684feb977a164c2c48107093617827f4c08b0a59206e29c814d103628ba04cc05b01313f9e087837e9fcb09fc3984fe388b6117424a84289fc304e45334f69802a084a6b0c27d005d2e261548b8883c307740f0485b8f7a216a012c2bf00492f2626f8f688e5f1bf45e4472d8e7e358235ec10300451ae635e86b88bb71cb4016872e8baf175c00f85da83c31ef40f0485b857e216a012c7bd00492256151889497f3193c5fc4d618e963582489c6c512252d2e3ad8b4a9aaf19846ab4f458f123d125c3c53f170d10461f784109bbb01146ee4fdf897e1b4435a4b9d973a00ba7eec1b30d2d34f61b08d3c9953223c6544fdb8d8e326a7ecc4d5055235d27ebc78719a932fe00481a9197d3f5615c87509fa71d6c26f87509fa305f435d4fcf801201d2548c78515213f361798d3a995b14dc2d48cac9f970d0c49a4fc985f23f1e2a88ce29f8b17ac5b14fc380e20bd41704fc186861e627dfc1af05de0b727deccb5007e2cc27ddc7590f1a1d427dcc38d1e2d3ede0c281d49b071d4c3f88d829f6b0c045af4fb391fe24fc5e24fb182fe06d27d7c3670f713eb603882e29537139c54d493992721d8a7d5c33519913ea6004807a9f4f0e0c5f94fa585ea156c0388d22878f14f45f8425f87860f1c12f828a9f470e9c3ef4fa18f0a1fb45b34f9f801a10a27cec2a105d53e6e3f683b082db19340b686789f331c943e182671f153e5e2a08ba29f2b360c59c80749f27002c03a4f918cfa023a7c7c48b090a18a27c6c23705153e2e32386a49f1306e40c54f878df219245ee8679066a063416e4f858b322f127c1c17d03693e061c686470d8a071448386a49e871e3c7a14f7f8bce2dda5e9cbd30315292637b8a489efb03e41e14f7b85420b227bcc3511eef16cc3cd4f758186030401f807a9ee7158431d466b8cd6104a7b8c4ef01be1e3c2c64f6f83520b8a7b6c4090d212e364a5894911b62bfc27f879708122e327b5c33d0f313da63a784eb1ecf01dc1714f65869e0f027b1c3fb0ea13d863f587b69ebf24245b74f5d81be0cc27adc6f90cf13d662cf87969eaf3b941e14f558c2a14b2631c14d18c53d4e1fe84289ea3037c2c84f4f876e0caa7a6ccf703a93d2e0278c1a8d7b1cfc35e4f4980e2145a7a3c38d0f8d3d161b38f4385660caa7a0cc9b13553cfe00580769e6f0b8416e810f1e6d3cf615982dd1e770d8c1b280229e730ad432e82e105ba1a4c34a810f093a3cde12a80229e6b1b4c55942478e7a1d0c19683330226091c0114f3385ee0be400b4f3181ae0452797c27f077200ac3994f2b89be3caa796c65d0d2d3cae2a185129e53127c08980229bab136c6ea4f278566399a6bfc5890b161e3c095810101c115d61b487b481e715d42b7812101e635fa792c7b70f761d1c3a48f238a361a3c1714f2187561f8273bc7ed0f0a1cac1d487de964b1d5c73b461d99022a3c09d808e8c3718743cd86198c361864592461d927a250c59388230eca18741e14f1f856a0adc0074f1d8f862c7c08e826114313c6e219800e97130e5c51182e70e2e2e2278cc06b00e6038a735c4e11cd62eea78bc2a105cd3c5608780749683016c0a68ef9069202745a0882900253c4e0898107065d3c4624984749e1f156c03a4f0d995622e2785c10501c13c2632788409e0f0dc41e7810d0212) (q (ReplayFast.packedGroup 6 0x44666e389a4a22f069401151078206038223dc47b21292ab65568dc7134d2ab63b091071b8e249455689a2a1cf439c27081df005600243c58e6b222b03840819113889e145a888c2a316d506163ac86bf030a1d42873c1df005a00ac87384b90976113c88783b8970b2e143b0440b934a26dc4c889e10816258a887c4e718d9439e0ef802b005a439c1dc510d8f0e2b043dc510b889e110c29451079b8e32f2873d10b0d1a19740ef802d005600243c5860d220e1624070874f003a1b3436d822721cd442e0ef802d005600340048429177a007c07091070771442633b879714db29b44e151078f1618342c7510593da352c500510385e2399a880c02d00560eda87fc9ed13ea28045418b611a9543f65298d4ca1f743e43e150f79b1243dc87c8a9f13f543e638c89e8a1ef1f0c4a58ca1164e19ec3b089eca1eb280c54f89f0a1e71b6487341df8c0e077a642c1c5190943c617b908a99ab0bdc16e41df8f1e33540ef84e10b1212e484a50ef93de27dc4bf8995046f0a8411b503393fe27cc4bd89eb0e32071481950ed8cc2298a0efccd50dae077a875c9ff190a27ca0efccd503be00342148bbd092a110c368860721d136263248d88a1cf07640c54cd58c0e439c66a50e98bb61312873c68d0cba0ae43c7802d09ce1d442c6875d064e407e0c586db03b133560ef901f0f1e39ac193831f19aa161c23780d721ce008a359c6b30ea13ade4bd89eb13f63adc4c850e7805a00ac64086df076e067c14a825699ab1e3c80f84e119a9407e5de84e7203d43963dc87b306c2201280fc78f19ab181c2c44a6d8b522772424c2dd05c60bd403b41df8c1a29b40ef86d70c1a29b40ef8753074e0ae43c78cd51cd61384193831f01ae16243a8846f03021b744244cd58c1a2dbe3c78bbd1693139c2c44a6d8f1e1f3c237907a8f9f1e3c2c7831f0f71077e0ef868d0cba183415c878f005a1f3c3e986db03b2062c193858f0b1a12f475047cf8cba0ae43c787cf19a907e61508a2a83bf18343c781df063e163c7358bbc83bf18343c781df0fa61b7c22681f9089e18e453641f98c1a0ae43c78e6b09c2108419380d70b12008c25e819f0fba095c39f81f9031529b63c784e71fd51f4e3ac8b4883bf18343c7800d0d821f4c0ef858909c210a424a84430989077e3e783a7100e183415c878f00560e0423784b1177a39ac2708553196e0c9c3a8863b203e1af403881810282095c14189fb132227f46a2864516de23fc53689b303be0f12871c75d0a5d383e80f863a9437383c48c839d1435407679d901ca1c309ec1db50df8d863d7c7c550dd8a6e17d44f34a4389de290a6e9c1af05de0b92475c7f91ba623aa76ec2b31db9189e2708e6b0c4d15a628d8513009e14d42b44def8b8213845d287b3161a04140878e6b1bde164286dc41508b2123420350d980461cec437500f8342403a86bc49b0e753a0e00a8e8285630ac448c50d58e9a0b82856c659039e42b2869c6590d6a1afc36781d4a1a3137c867c5451e9143362a290c900e2145c24d8cc71cca432e0d582e4a19301c471450c78cb21b3c35b4d8f818e363a84cc4392131431613d81d4a187359c64050c18112013285fc6590d9a40c285eca910f6e0dd458650bb8dc215ba85cc4170a25406e2a0901aa16f14644a38074a16b18c43168512a1670a4c10450638e52418a858c34d078542be0a689e6a15b1b3c35d4a5f898604f452f50aba13e1afa854d03f13cd21c64388830a14f10fc0174cd78f16335a852c87b062e382e2ca8e0aa05f04448174afd867a38e457e88b6a147044403b50a18046109c289509f8cc2427632f800ea137092c14b50998daa1ae279bc5570b92145a76fc1a905c13b2e580887a9cb71ca4395802e8d170b8416f89230d161cea6bdc1b11e6e1a5a672c4350a6132ce13782969897127c3d387f718960f9c1f1810d05fe008c124832f0656334c09582bb0b76038a625c49f0f4e093c01181071e260cb41368c4a91d31c846bd486f80da0b7a298cce50a612126016802305361c3412b473b86de0db401146a1996a3cac0878e5a84bb14d430b8a6509be144c28b842100de008a0efc2a1069a22e444882c9009e0b1c45b8aff164e22744118a21178208f42ca848b01fa20c400d884911d21cec26984f7007201840ef89ed0eca389404a85b505d605dc6ea41df9966270a0cec34d04ba0f04163823503be072c437819c87e70e3435086511dbd08e61a688b9127a252c76583c314422f0411c8f1d01f20fca84bc4ed09de003a84ac7570a8631aa7b0c5cb0f0a3d82849c7850fd6345a848c7b50f66174c7324edf869a0a843e1894b1292253c448889d15fe208c17382e91782288411a82c902ee03f42458edea11f1e243a8508d86e21d0c39e82dd0f6a2d9c129849f0e21068e0d18694990b1c646428beea117068416e508983521a5a843c7470e823a843ef9015827a180c80a50858e9e06941bb82e2a1071d1c3a0907f8e561f7a6add07f06ee0de46ad507f8e9e1d1c171907f0a162c343dc5081866204d4071507f8e9e01cc171507d86560cc41d780e286bf0d7c1ae80228a131d1c3a58697084e142483dc7b920f30dac1b48022a0ef1edc3d9836b161941d62328a329ab71d2c0118b0d1ab541ce16e830505c53e964c789c512f23e944b0507181c6008c09a836920df) (ReplayFast.packedGroup 6 0x113c2218419001e14bc15b803f1d512ab652f83b9005a32c484b868d0d020e04890858b0e92441c75486cd0db61b042218aac9e83268c7a0896c955b14cc2948ddd0a6a152c556512d934e280c896897c83c326a4502897f03c226528acc7cf01a61a04273875b22b1456e39d82e2a2b31e2c3049120a2a7454c1d9515784ae008a8a9c60922a5305e1518c16a2ab2a0c4da515381a61e2c84b858d0b1204d46589139805a0ec2890c7510b1a1624024911296df181c01747cf8f9e2dbc3c780d30c4e037c890511387f2003a5b7c7cf14be2dbc3c38627220e113c5d14b6f8f9e297c0698b6f0772444c8a78cb50eae44e28a8c4e10b16441c28b514f8bc60e04204913b8d82441289cc443082e2a04893c03f001d448620b800e94bf00ac52f51138f9e138401680291962162c87bd1072225322617a82de96df1f3c3c58627026a441c27091128f9f2ef48908c89224e2dbc3e790f70faa44e43fb83b6a27332245de8b6f0f1e44e41b087b8a2731f3c87b87d5227543de3c787b296df449c64480d3070244e45b790f7229d3af636987551d7943de2f184090d8243da8a7c78f177a290c2c4914d89da003a5b7d139070210243608b6f0bc6441289cc78f177a44848a6512799121e3c5de80d3070209fc13d83ad212e16442c4831f0f72449a894c89d17ad449e22184090d82113c12e86d122514416893837d0f8a252c593876322091dae3b587509913034c6449139177a44841dc8bbd229b00bc8a4c60d212e162289ccc8922721e2c09a83b8a2731e2c6448bbd0b1604f41dc4c89991244e48a48373079a1ee28a4cc89177a034c84b8589227245241d9514b820a3ff28a4c7d50f6544e65de8c8901a6425c2c885890bc60e0420486c10c1244e487bc6d121ed44e6227909704f609fc221838108121b0412ec25d138d441e0209106a2671d8c4f6425d8bc627f46a285f52156362487f89ff0f8a252c6508b270cee0972855d0e30eba01148554c8984f609fc22183810e8a1d1c39e878b0f0e1afc64484090d82442c894c5e321ef1b748a04cdb9a8a1e62644c7870e8a110c13d827f0e7a1afc3c5874704e211341c084090d821b7c2278451226643fc87b818d04120bbc1e883cf0ec6190c4928c891546336c3e250f79b120e0487f8529226a44a44e390f70bea14dc4ee51338f160eca65ec9cb186e2792644c7870f1632f44e68a05132e38bc4f3437d9a9a281212ecc3713b9077e00f802106f9034e0ef8a5f005e0974069865d0d1a44ca069c25d03be034c52f802f075a1e3c313831f0f72138465885890bc6035c15c83a304e209dc1c08409191243b489c8d890d8227f46a289ff0f8a252c4a48ca115fe19dc3cc914793660d344c6514593e2265c4c089f9137a3544150834d11ed44e62108023226f069412b512f8ee61dac58c4c8984ba1e3c0698627063e1ee427081df196216242f18a5f005e0eb41c084090d82322412e81df01a6297c01783ad0f1e189c18f87b909c232c42c485e307021b043309133031a27fc4fe87c518ea27b450187c516c23d6a12ec1df01a6297c017842504b9445689187c5154a44ba52fc13d026a44da12eca5f04ee09ec01480d303be002420486c1196245142279147223e063412e86dd13fe178c6c483810f8a252c650867b22610976069802904f609dc227911f0012077c6589147228a297c270840904ba44e287acca10cf5097636084e10a2e0e043c390ff031a178c6c485f521ea1f144a58ca10cf6277487b825d033e44c287ac9e721ea14f44b480712229447e270800922721d1488f514789c2162c8838516a28b09fc01480d309c2002422784431aae1cf489cc517220e189a88ac787197a280c50289970686332287ac9f10c9243d252fc78b0052034c2708009222a189a069c1df01a6297c32e868d226600bc06e813d226f32c42c55133857209ec87ec22303153e261d7802e94bf034c15c878f03be00341c084090d8210a45de8021088644cc09e8a5f005e2d0c11183ad226e43f436e91431f5e44e47c451438bc645066c489ff22621f144a58ca10cee44fe6a289fca1fb04f401783ad074644ec87e513d9b12249c49288fb154619ec87c87c6a2771e3c27385f50b22201418f87baa2731e3c3a587b9063e164287ec5e307021b04644d0ff191227fa400ca0513e243f440051378eba355a89ac9f11406192489451338f1e2d22898c97713d22a0c819cc2519352006563898081a7003400480d30e8a1d2c3408429177a007c400858881a7077c36090330d1a1b3436d86d71962034a897cdc70ec6269a873ca2b12a1034e1c090e701a6178c09e802f168609dc0c5829f056a182489187c512962c9c3b1897d134e44b60f08992a24726044fc8a2b1405034e2c580d3005e2d0c13b818b0e9e1d242c4503383be110c006840908522ef4890801f21ce0024070858b224640cc895c4e70b2140ce2f1802f04fe0e04360873d0f0e355c89586dd206542a685489cca25700bc6ab8d89031a1b0487f89eb2253178c33d8a9f11f22a8c3e290dda1ba273287fd0ff1405449e47c88ff154624b43e291258ec6280a891c00901c218242c550e7a1ce448609e81350b17162c3a3858ea1cf00bc5a190e704ee447e3a4818aa1cf00240178b4301c209dc2c8874f0315077e0ef90e7223b00ac88dc02d0771))))) (q (q (q (ReplayFast.packedGroup 6 0x467e1c68998a33b0f9c1f182f11e0144de039806b0e76008c89b800ea3370d0c18d5199a24e14ba8cbcdc7134e372c4d551958b12463c2c85193a20e0b8a803c2a1200d46463c386271746463e09b9106a3071e1c8c1518da20a269c4f68a010df2350c5b08d46a20b44143b19185124e23ec7d94bf597ea352a8c5c9e312ca14e44e45189924e249447d8aa313fa3ecc3e25185872e26a27d9c39723090df64f88a051f660df28c3c44f089a18e28c2cd4b13412a765018a9d06f9460e2c490fb177935fe2148bbd0042162c6bf84c50256002401781d704520a028a8c58b0c7604ac8a851819a9643e451150ff934e0e5c87f517d8e7a442a8bbc197132945862e08baaa29f334c1f3513d8b6e2eaa899c9a913760e0c8a750fb8b120c7452f476f870626ca1dccbc5226502ee3b784190175034e17982de81770ee43c7876f09da443c1fe83f90176034c24d84090dba1b4436084ed227a45843c78595070245dc4ff913f21f6457c4829152a2ef34bc1b483b70f6a2c743ec876aa2c31e3c1c08a370046035c8a18592a27b13b43c7913d0ea6164c19287508edf02ec36b80d3093602ec1dc878f0616165420486c10852138428885c120ba1b74368913f0ede43bc89dc79721cf36248b0476f85663cec1e782df034a1dbc5fd47d98566439a05dc0bb08321f6258ec27704e2095a3ecc0d3089e113405d83fd07ee0fe427683b90f1e443c3ec8b1d08a2176c89d83a3005e181c262513b946e0da42dd878f100a1ed258ec4ed163a458a3ecc3b90f1e02ec276910f01a6113c22683fd07ee0fe42ca838108121b0489f913b0fb245dc8bcc4ed22c71d7429447d989da1e3c2c98325075a00bc26287d90ea144ee89d913d875a183401740bb8176109406980bb0fb644f420486c10daa17042ca9162a2ef43ec4fe516996de320289ec0bb084a034c05d87db0b2a170420486c10dbe0e0464085e322d1448e4cb82a1224544861db910f827a44f2873c2b9036d3dd6304845114ce3192556c44308a3182488743cf85662ab205dc0d3089e0ee424d84090d822eac34684510886113436686db0fb602ec2dd85bd0b2a0e0489089fb13fa1d8c8be8927124a2ae457f8aa313221e6c8bb89ff0f8a178c1e790e702c23dd2873d1790a0e141429d873921cd45e6161805b21cf439c4b051218b760acc79d8f3d22f60b8c1e787ff22420c2205dcbab0f1e126c2049179017545fe09c802e817716541c080bb146e0da45d2880507460e948bf807f16de14c28bfd17f13f502ee1c089fb0b2a17843fe89fd003a0444086811322fa45fc1d1807f052e02ec18383eaa2ff1d8c4928aa3144e27848bb853718e21ce4174517d93f61d8c493892515fe2a8c4c88bc122aa27fa8bcc49b056645d479e85e114de0f444025121816219023edc6090fb53d4e16e82e5056e01da3edc44f1ea50ee63ed841907712e9e3fb8ba6a23716f40114b1d827a1d743038b43005e09fc35f43b98fb610941dc43d3a2f226921dcd11b027a034c2bc87db0d1a1a0424d8b1d0db618248908a3707660ee45d38ac107a609dc12b51218bc60e04360917b224244b28bdc5f50bc23c7c8ba5177a2ee27328bccc55132145de54189c4a2eb044408982e2a2371f6c21280d3089e110c88791750b8e446a1e7c3cf07a219028bad1750b7a446e273911aa2eb126c2f0810709ce14a4298873d0272164c1dc802d196145ce4cd89cd10b6261a8b8c78b0fda2e9a75cc7f31d7145be88985929d530adc754516b86860cf44c2514f935227dc5008a2912fd44ce4d0887b13651f6e8a780d322661f6c2e085110b6e126c2ca838108121b041d984170dba1b448b58f1f05e645b639d82dea2d344fc4fe8797127a24dc6508aa30f8a0df28a7d16901a61f6c2e09133229d45ae6e389a113521be487d516981a61f6c22184e10b861434899911ba2ce14c465881392235459e29485310e7a3ff42c951338c1244ca8b2d13f0f2e458649e8ca10cee27aa8afd13f22bd44f601581351962164a899c0d30fb614347a9c443221d1f6e069849b08122ef42218bab1ea6002c276844f21ee45843c38593027a1f6c89987570a5e1d445dc83b3226b1fdc33e51338fb604f41dc8a370d82178c13f827b1df63624138827707020ecc5608257031a44d489e87c51296328433d91328fb71e1c276800d00161f543ed87b5057b399415e516181a62eac5de840922c245942ca86c122761b448b1d16313f944ee2f18381227545960698bbd08862eac227800b21ee13b42c9873d0a51458e89f838121f736243cb893d126e3284551837d0cee43ea8b0c00b21ee13b43c586090b25457e57f91578f2e27f287bc107026a0382556cf3b05c5297e27090f70b191f3e211802281a7034c3e7868d155a455c52f84e716de45763c78a43222616228abc78f005a09dc138909719623d442c8800f063e035c20e91569ea31e3c2778f50a2b31cec481c2b712051b8e3718314955b1f3c36b8aaca2a727dc64d897e947728ec3cd51158a6614a42a88ddc955b456452f83b9005a32c4069909722a61f3c34683810d822ab43a1873d0b1216442f191071d52448489686cf222944b63b1912ca243249455187c513fd2ab68ac91530f9e034c1c08aad0bc6448436691158bea1b0436d91151b8e0a844c1512181a61f3c8a990970d1a) (ReplayFast.packedGroup 6 0x40244d648019002280a2c5c0dd0bf6162a7b3d0fd005d353e159835b1c1a3d9a3e6c1e1017616147a8868d05661e3c2118f3b079e0cac62686bd0ee30884007458585661e3c2478bbd1e761a341958c4d079e037c35e8221222507860f091ad0b0a1e1c8b087b30f721dc43fb87cd1986475c21447cd8b0a1e1c8d6916103c21ee41bc8e65091e1f343d987730dba139c3b5919523a643524a2c2a91e8116160f086d10b091a2e3a487cc8b0b16143ed81e10dba44644a2868b0842078436e91ad05e61cec4958d4f0a2241741729105834a003a6a7c9450d16108439d81e105e6113c270851700e63684011874905ba09141259136928b46b420486c1128a16544fe8d8922c925163ed81e10dba113c4ff868b09c246b420486c10a2e368439e89451a92178c885494593fa252c6508c231e82352c6bf458583c21b440f087db0dba4774345842103c2155465b80bb00e6008c2c282f30e761fec73f83e30e86092c16e458583c21a2c2aa8cb709c246b489e8f490dba11343ed84090d8227fc89f8d891b4236c42c291510bc61f044a58ca118463d0433b8d7e8d171a2c0f086dd0fb64772345c1e1235a1b4436e87db0d821a2c20489ff227e36244fe8db11a9e1e5c8df8a6d0cee251447c4d7f872e44c26a7c93d126e308c8e8468b83c246b436886dd089e10a400f8443177a11345d587db01761b046bf86dd089e0bcc3fd8e7f230e1d043a1873d232a164434580091a9d35fe2048bab177a10a44ff8021003e077c14e91050e8e176c4fe8d7f0bc6450c5b091a49aff2eac6bf863aa20b47640da817f02fa00248d791050bb617dc8efc281005d47768e389fe9b4313848ca8da10c4d383e01591068b0b32c42c2802b0962383a8ecc7cd14de0b8c2779194960b26440cb8b04a3af138487d4051a3aa014443d51d38302248a8d6c6d703c145ee74789c4a1bb27f42d489e09d1f46b44fb4a6f85c60b7417c80768f9b1d3c2c8817b1929186e3a9878b0fde3a3a0f0c6c10f9a1a3430d844f03c2110c36686db0fb627ec2dd91190b76171c51b85c10f0e126c2ca840914de0ddc4028f1f22f60b7402782f100ee00fc29891d70bc6473c86e46af8eb211443578cd6a2f73c7c8ad41e193f61f6c30d87cd089e126c2ca868d0d82110c21286db09ce474c0f0917b0e764764885853102221d0c01f82dd014601da0f0c1e10ec6476e4938aff07a54766273849b22f6456c3a1910aa3a71134221844f0936165436087ff23a645ec8ec8531022200fc2f08077013e19028e9c763124e2bfc8e981e0a3b3139c2268443089e126c8bd910b0a621d0c8ba82e10bc20c240538640a3af1d844938ab90a0e271a8eac1c51975474e3cd916b13062f044cc51bba2d646dc4c151a1934a21ec4db512d98f61e6a30dc7db0f9a186c3c387b3225a1ee28a5c4e70bea1622896c787089e110c2118ac12376201230dd1a10fb61f3436086cd0db627fc6d889fb0c36474c8ea914b225a371c55051d58bc6372a8e9c4e7089a110c22785f5221618ec298873d02be3ff42c6461b8d821b6c4fd89fd0ffe474c8ea912d154a186a8eac6cd0d8247348a5c4e70886113c346910b0e861cf42c6914b2325474e2fa9186a3a32a8c5118f40a39f36c46e551cd8bc6472e4ff91c99b62372c4fd51c7934a471642d8990a38701140074aa195423d02569c4e715a547063a0873d02f546fe4d4899f0b52266a8dcc9a3070e26d28d0c02b1962139c0bd873d2341186e6e3899f130626ac4cc91b9069a0e3430d51bd8522095a8ddc5f5229546e66a489fea297139c2c6914b0a61048609080cea36f0d344cc4f03821e3c0a8dac871033546ce1c189b68f9b139c3e651b19b12361a54ec02f1aae003a3e6ca9d22c21e1c3e6802b196205ea27dc4fb0ec5460e1c189ac8f9b2a748b091830bea1f3288fc30912451f3654e916123061e1c05d86c1223e113c8c88429177a007c010859101c2002411487cd0bb603146c485e30f0e181c01787b30f72201419a83db050227fc0dd8db10f82252c4a48c2311061a9466789a28f9b03843c387b30f9a30f288fca9d22c21e1c88f8a9d22c21e1c2148bbd0886007c22785911ffa438a8d7c5fb220946b62d489dea3570bbc17051a9944626828d2cd431349465e6a189a2a3130b244c8513b833e062a54ec4e7153944162c7863b025603827d9c7e7234e162254ed13f08121b048828a9d0b2a1b5489d89fc953b2a747d9911f889e43ea87fc1ab05b93ece39e8a9d089e110c210851718d62a043058607233200bc0e68a7100de008c0cf821d223d2d865b08fb2953b1f6c36a844f0852007c2218bbd08122a742fa844f08862ef48b34a9d8d82459c2f189c7153a462487f918d986e2782882c409089e110c3ed918d232e43ec2ca86c113f60df436f91630bc6441287dd0fb0c4e463c28b5197a31a1134221844f0dbe102436087450e7a46948cb913d196e46a435f91a7234645428d4c4090d82468c226844f22a2461c31d8cb10ffe057c016816100ea00240ea5197a34a1cf48c68443089e1b7c360910b0c16181c2f18579005e145c8cc8d570e2e465a8d3c4bd196146968c6844f0dbe45f42bc85171e9201ac30e518d88121b045d58bbd234a16242f1918d1539469639e84090d82442c8d1c5e3231a27fa54eca0321ba2a728d0c60b2215)) (q (ReplayFast.packedGroup 6 0x7843c785db1d22037c2c080dd0a52003c262873f0e8600bc11081cd22753a462c9841b1c7a0aec88945778aee178c36086090dba1b446a7c97b13e60714875480186be0cba2bcc7f706e515de30480bb04ba15e42bd8577146e2fd452b85bb10021b044fd85e3138e46344928aa319bb46944ff4c4584f209d477d4b6195820f9c74883e294af0da452b4577900215dc12e85950d8217d420c89c7227e27ec4fe8797127a2c9c8c64801882e15de12e80bb03c2126c2bd82470af215dc4008429204a44c2400c57b0af2417420d8e3d0ed70aec007441b85720884199425d84ba002c27683f907fa2004190841b18890c863c387b90f6616440bd876b06423c2a20dc6090836178c12e880108121b0420c86dd0da227fc8a089fd16c236ca5fac6070c1600ba3ecc4c30e65106e304841a8bef0acc3a8441b8836097440084190dba102436086d117e9106e12e83f909da1e3c2c880d702f6200405d841b0c1a1fc401785f70dba41fc00681b721e5106e20d825d07f213b43c7859101ae05ec4008cdd1a9e1b743ab907f07fa1d443ec90f3882a41ba6a7c5e3005e130c36e83fd07ee003475e89ff08121b046d9894b129232846118aff22a6106489f8d892211337620b825c8bef0acc1ad82f31f29106e12e84ed07f21e3c0bd85f7005e02ec400861b0b22035c20d861b08121b0420c85e319ba43744ff4cdda27e252c6508d4713d52fd682691428837178c20486c10ff641fc20d86d305fa0a4c66e8bf48837106c6a74f95865609b41f14d4fa0fe00340058f9505660d6c6a7832b048a06d27cad07f0bc600340db86d120fe10243608bf5082a0cd47ca507f8d1a1074837c35f1f2b41bc011441b8ff6002c2aa841b0a2e3e5410f80229f2b0d7c7ca87430655200612e83f909da2004622d17d0b1129667859192900309741fc84ed0016200452c87870b2205ec78587b894b3182452c4b6f8eb241fa3b7c76f1341296612e88010832102436091a29003097420a825d0f1e0fe4276859101ae311440047cd8ec624945518dcb0f9a1f12400c60904ba0fe43c784ed0b22035c0bd8a59082a1b0420484190c0e00bc3c780bb0046087c36a880116de0acc877cf3b0655439e20a802296df00340db89fb0bc61d8c4928aa321ba2dbc1ae906ea1bb41343e2506f843e46f252cc5e30d82472a49ccc79129636cc4ff483b871a26e20fac21f03ea095a3e6c7190d5d1ace3a987e084bb1acc27381e10f1e0c2c12e84090d8241bc19a87cd0b1216348ae915114b232c419186d106d20944016883b227e1b7487390ee90771a0487947cda0de1acc27381e10f1e02ec5768f510b2205ec19083230f9a34bc1b487b30fd21dac00786d1030e176c303802f05021b7414e47cd83c241bc3c784e715da1644191832101ae05ec359825d0176437436890fd0ea6183401791310f9a061c6c4913f066a0c2c20486c122ca10a401086dd06fe1fc449c883aa2cb362489f833508121b0436e8421004609341408939a1de1c5c66d893d1942308c33b893917a225da3e6c78f0ea644c4368876b0f9a094436e81b8a2631a043a850fd8d6641bc19a86d10bc6102436086d717eb2fd46d887c112922bfc66d89fca0df139c0f0878f017643f48ae9151057241ba87ec78f15da05ec86e82b922c92b3648082a1159930260e6828097eb27c45fa8a04927327dc6a589e88d6707843c784e701761acc60490fd0fb624e457686c102f644c42fa90e4a263178c15c878f081227f48988cdb066a4596195822316dd44c649e893719422a8c6d98d4c92730ae43c786c122a20884195833506d227ec89f893913f9439e8738cda9813078427390fd0d66302436d9130a2a31e3c2c4858d091e035c01151318d021a343608423239a1e3c15c85890b1a32c406b802d004607640c54c0983c21e3c273868121fa0ae460450fd83c2139c8ae90dd95da3d440074c45988a008a7b3c0dd066531161b487b88d67139c0f0878f0176311431380df0d66003a678c4bf09861afa359c66105721e3c31380d70842008c110832b04a21acc0c54c458d9a139c0f0878f04ba10a45de80210daa3d440bd85890372003c303893f857219847b381d3005d062e110818a91ff36c462247cd8f1e1f8441d860d1ab21cc20fac1f505011dc68bb897e8d5f0e344da4583a1ba271a12ec1e10f1e02ec159825d0b06126c288905d1e7633c41e746ad93660e348984583889e160a2c2c427079d160e05d81e104ba138428b806b00e60acc3c784211e76008c3b8832a84bb0784159878f0176097424d844f17563cec3468443189a0b8c16e917501be15ec03b80a30a61097622781e1017616147a8878f1f5e102436087cd0852007c12e86d1001e160c19a8d89227e27ac33b88ff127e2f744fe458385660cac0bf8a6e84bb1f342148021003e110c0f080bb0b0a3d443c78faf0566097436a90fd0d5a1ff400786af0b060d6c1958223052e0f8c1f382f102c9160e14e84e722c6181c2c146af8cc21e3c015802901ba4704399833303061afa356c25d01761aba2c1c2b30f1e198401781d304460a0419986ad0b061d4212ec7cd03c21e3c7d78443017616147a884090d821b7c00784510bb6139c2c4859102f6181c0178223039a0a04149904d04b944de2c18332a1fb07843c780bb0b0a452a804c9c512e2) (q (ReplayFast.packedGroup 6 0x3ba2608c78f182146f6215807f0a6146b621686a69f0f103c38186769b6f252c5938ac6894f129c7534bef97de1d3c3a491789a97249c496892511f62bfc4848aa31eb6352c5e28bdd17f23e64541823b090e03fc6db4bef91f62bfc7c3426797f212ac5f78763124e249447d888f15461cbc5ef8a830252099c6db8a1900ba3be459f8d8aa2f3243c57f8bc5235a29821ecc9ff07b227ea8b7c431001d35ee0108d7a87b30f64360878f1b990f661ec89fea29301ac7584d2b836228dc3dc4d059a56249a1ecc9fb07b24522229ca2313490f6622983d9161a0dac2e380d70d8227ec3b18925154636c46e5867f0bc60e046828ae488a7114c4ff452b89ce17d42a3852a88a727ec22991498d8237364d28dcd0ec528362708a0c9b9b36c46e644498a6611242964a49911e2bfc7e08a4914ed450e270807323a544c61a182a30629448e0a38a3299231a2405d445388a60f6436089fb22461c4c249849f13fe36c4648512385660d8c124832b07023b364ff89f58ec62a9433fcdb10f85114e1ec86890cfe1b044fa86db08a528ee1ae82490655114e2ed89ff08a63b343898493093e139c51d85889d9b00841ae824f0492225c19588010e9e0ae406e91bc9a57243c37649f587b21a2433f86db0d8227fc6d889f50e26124c24f89fb1923372c2f18b4893eb093c12482550bb627fc4fa84531b6220ec197832b01ba0ae48e0483b9076280a521d05d177527d6891913122863b324bec0d706fd246e8bc91488f9b227478b4527864a11cc2c944a186d228da1ecc9ff13f612841ec86c10a4e439451b83691b6234ac3a6916f20ad149e2dd87b30ff2149c2f187cc8a4f290c82b44a18db612844fa83d903c21a5c2c385db0d82246c4be90e5146e09440d38ba5112e149a4bec97d0b0e264c2dd87b30ff232f44dc44a18db60f640f086970b0e36c42ed86c11236472c0d3817d146e1ecc87287b90ff20dac14e80230ec6133c49284a1154611bc6488c10a3971a5c2c3891b0bb606cc12887b9174a225c2dd8527900a003c48d81b304a2225c276842f0a4e3d761d283a3005d32f60e28c9b054229347424c1185720ccc14080dd005d225e15d8f5c8b0f3ebc0d88a368a4f06cc125891b0afa03748e543d993fe0f64293858713f6178c6d888968b0f161c4fd4b7f96fe1f0a2c3c2b31b621b043a58763124a2a8c3e1838121d2415a293c3d9239a178c6d9894b12922c9c57f89fb09ce078434b81a903620acc3a886c11822161c06f915305b6149c02645878566161c8a9859123a23cea2c3c1e101ae161c01184a1088e101c0074c11856616542bd905d2236454c6088cbca39b0f640f08697035206c427391652399474e82e851aa2cb0acc06f9165148547368e982b32399474e2c6858901ae008c8e8c471001d47368b28581001e10c420343d98db60f628e4c4ed0b1a162406b8471004546b62ca84610b110f66360845307b21d2c3a6905721d2178c8e450e981be290c71e832d0b26417488d8113092217821ecc6c107b228ee2f18d4e87b31b0422981e107b2037434b891b0afa0ae419944539b6234ac4fd43d9a35a1b040f091cd03660ae4004891b06560ccc0829109004628ec4fd8335036605f448d85db21d200bc14083db07b2114a51dc4e120ba146c787851288a727f43608763124e2bfc3cd8a3b0b2a114c4f051cd923636c42ed824b04a2069c8e089faa397075c8ef51c19a560cac3a782bb237b075c140802f085f10bc00751ad83c21a5a1eec63907ba18ea874c4cb08de10d487444538c7e114c31e457d923615f40d950d985e2436288dc5b92235468e2db8512a3271c9441c51878566138400480df148601ac8b285bf22fb06c41e7428d90722214146517988e6003a8bbc473005d45be06f832c9fff00847ff51438ec624945938aa3228545962c984911e76454e626833104ee08928a1d15513222a0c11c89f6a283415c3a8513193ee25fc50081f913293b364fa897d1372264c7668a82a21309441bf457d84a20cba2bbc4ed04bb00bc06e859283eb31ec3cb41e183c2138405d857704ba110c286916283c3078412e849b088602ec2bb8429089e45e20f0c6cd017702ec2bb81e104ba126c2be842909da449205dc44f088611440f0857d177a097424d842909da15dc88485c7089e110c8b381e10afa2ef412e849b085213b42bb91090f0e164c51b844d088602ec1b480dd0dbe176c262802f051e07d2884c57703c2097424d857d085213b488491258eae442a884c25d0afa165436090fd93f643ae8af8b928afb15f420c91aca0df0e5c72447db8f1e1d3c2bf8e3c8afb1f6c36b857c9e9b3cec1598a6e8d031d5c806457d8f1e1a342bb825d093602ec8758a370b8e16ec1b48ba5100a41bc221844d0bb615f447086db08321e3c346868109ce442c00787431e9a062a875c78f0aee097424d80bb21d6008c06b8113065a1d3c15c82bb22dd43ae3c7857704ba02ec221844d0bb643ac2bec4c50afa160474850eb817609742bb849b0b2a238420c878f0d82139c885800f0e8627f44ff82211b620cac19a835f21d61e6a879c79b21df26441a689b6a1d724f449b8b2715461d8c892883b0f8541fe0e2897083c307842bb844321292ab61e782b3048a43ba0f0c25d0a1a2ab412e905d0a1a13842bb80bb084a110c36f844d082e) (ReplayFast.packedGroup 6 0x349a0efc1df08e929265b581ff1a0a324400986c1134a2fcc3b1916d124e1d2c5244bf38fe62fca8b6c78b0ec6249c57f888307a616542c680c522d6401c8d9831696d7139c009875b002607fc6828b6b1a4f1e2c2a38d2708923364705d21322812dae64886c1134a2dac3a58763124e2926524899096d71b043c589a50eb6335c3b18381124e26441518aff11060f4c7058b6aa2af152c0474f218fe63c82682d20d1a0a45b4398802903fe3244009878b0d82139c3ad84492426415c3b1892713fa2bfc2c184e722ae485e0079215886240ea909c045191a164c907c4910b194836682916d0e6200a40ff8c9100261e2c90285158eb614528b6cd05002640e63c584c12071455e3cb86f70d2e06a41e951439ffe1632682c9fd1a0a1b0463d801322ae450a341c74d0d060b728abc02b0f16139c3ad8c6519ae112421a83cd07a240ec0238045007e163416f859507a5450e016802b100e450a682c0130f16139c63288070eb6483c66b4c5198a23e2a0ffc1ff002622ec5f9c78b0eb61f8413f878b09ce3d4c5339039005d07fe36087631a0a27dc4f78647002607fc4d48925144e24b448489f70f161b04273875b0a8e1144296842b00fe1a8c38b87e707022fca682c1ff227e1b0400987f30ec6483449341ff93fa07fc360913f0ec6249c57f85830f2d300e177916c8f970eac01741ff8e1a07848d181ff13f914562df85c309c2150452f41ff8e1a078489f8d8909c2455c009878b0d8207fc38b87310f9600a46018bbb0b12441c23085150a6a34143b04c03a27e138436085950b8616fc3cb893d164e1d8429a8a5f8f161124601845083ff201c38681e1227e138436f80130f161b0452f83ab0fce1d0c3b1892715fe336c3cb83350b2a2eec75885130256156c72582ef07c207fc16e4a5fa27e004c3c586c114be16540fa5211852a0f8252fca5f2409483e1d48f53005d483657f89a51ed626da693c4e70eb610d46935157a27e004c3c586c109ce1d6c22484350a5214d42a78761124e377457f858d0b2a455a905c75b2035163e00f849f0b1d48263c583af001e43a627790e8a40f12442c94b73933641fc6b5496b96e625aa902cbbb220e3ac2901c2a9068623da900c75b19ad47fe1508568a3f710d48e7d1e12075450e1d887e2a0d745dc23a4f538c1204e47a9503f877246fc53686f91ed626b481f89b09ea71d6c2244d4b803a450a5e1c74305bd22ee3c5860918c90f66044800e8027004c4ff43119a7a0c42133c5c109c21e1c3db87b306ce399424e8493232a3ac2009c3d9002627aa102cbcd1365004e00989fa817722ec541401393e61b041ec86df1a96081405d801304cd113e28b882923bd099e36089910c8e1e1c1338bc309c2189c2278e4b0a2d20a67258626802707742e08d891052263c4b089c51832249c4978ab9111e21640094bc39b46099e6d88266905336c44c88267938e258c60c892d1b962424133409d8a7a14ec4e0401392c216542e08a370b76271411589df239e016c5e18ef90a0e2cfc6f1840f105220b400981490139391e273858d089201147854e0d931614f44a940bb817627ea618c2750306076a05dc9f30a9e352c1028e0d1322191c72387870d823d4c4e384e10b8241ac28b851300de108420b8da11862003c47c82b915462a0c05d8023070228ea7a9c9e10c8e30dc496892512122a8c1338b1a9c8f1fe40b085611c8d38368fd89fa840b27ec6a5878707b21b7c8fd83711c1a3d4c3dc8ccd05de081442182dd05ca0adc34582b500ee444c6d142058dee3624360818d040a480c29a8bfc9c1b0dc48ff8787002a48043dc8ccd002a0bbc2a790d12406383416e868b1e3e3fb45de83ff08ad480e27381ab0342008c24c849d0926115c2c885890862148c61e800ea4030bbc1b88a3703560a548f182dd056a076c13d827507c61eac12b4f5385de0dc42e08a370b8e06ac7a951ff8ff230128fec4d108ad47ee3608b96a3f306ac0114b9793e62e5c4db4d4b9a9627fa860c4e101be0aec86051f7a08241728e7c9df0a7a258286bd0c921ae105c78f50d7a192433c86b91029a970f644f58d4b13e542ce0e690b29a9727f44fd86c1239e27ec36087630d82352a8fac38d047143ce57f90f313f9300e7fe8431180547ce084810b05bd33663a18cd91e3d47c64aa895710f6259a8f7c5c11b4547b601c80608563378c158880a83170ae40c551eb8542191c0cb8c9b1b4a241213bc2770659303615189188b1f1624606858ea3d3087c19551e791360b9a6d2c8fb111e36928f2c00900ed478e17781ab0411478646c82bb0ea1477e2708512a3b3267c151898a81f303e412f51d7930635c44c24d93868a364a860c0652181474e2d687030f2d464e2f585ed1c3a364c41691930f8547461b181ab05660b721a2c7050689473617d816107d540764d1887b1369234e159901d0045132646984c8a1d30aec87451cb927a08e4774c38f1dd1285648987051429132650c84c9028a1892779c7031f0e285650a8be691a3244c50a8ef2890b188c310811d10722344264840f090a19da8e0ce650f71364e70e8d928387070c3928f8a9efb122c33b4f659262208c4938aff06a23df43cd4bc795fe23ec3818bc720c10a261448f649eef0d547bb51a389c2154c8d14c318d82102461880ba9f6309147d84ee99ef2)))) (q (q (ReplayFast.packedGroup 6 0x1d6c8234ab1803a2ac28aac6c31f3138d61598e34917722ec28a442fa12e10ba0e1c6c5038515de3c78576955b00845564da18a22368288ac75722293dd63c58f74a19b137c86640998a72026281bc00d206d37b63048dec877b0d841de50f185422fa272ec7871cb933663a78cd8a1af137c86b4f218c0a3c82843c29523c5234e3c788d292371e2c48d4a578f12295a837c2a32335414615a90f0a0431fcc84346a184aa1a8250fc75d143d406e26f901a9f5f127c8284f7d8eb2408256ac75715a92a163ae8a849e0f0f547834e938f0a3a4a72fc7891cbd3da6185906e9c8717d47214df98cba37e2794c5c123bd129e3c38f7c88fb11f425348978f1e225a5d3c787174d37be3c38dee9dbf0ad476f4ea78f123eba73bc47d1d4d39163ac8e76969f09547944a1585f63da20a2c1450c450f2638e81c9169d01461e4805103be488c3fa8a151f8e0c0417c9118942b391402884e715ca139c3ab8a14a1ef124c388503386023f1a772c3031a75391602885c50f0e1d5c273854d0a5a486c29444f993fe40cc4f943c980a2077c3a987e90ef61e1c3598a1723263f9473984f90af20bf417f8bad079212dc25e858f002e1edc22c912521ee4584276859280a31d5c27380510a92390c296807f13fe36c44d28e4514452c1680389ff134a36c47728a23244e252a028d22900a20bcc17e8b0523b929365268c9a9dcb0e5c8aa8e45984e367a43dc87b1dca3912911c75703be2bba05dc14d01750146273875700a2077c2a687790a5a14a421a843110061e2c68d9213196211d482b9222a45334ec02851d5a3aa25d2911c4930d213ce60d48f38a3731d4c3f8877aa27b252c1548f08a01b0be41664ef3991a1f9a728c65b0d21014602889fc97cb1d4c3f78e7880a301440ef8afb134a2f944f54e4389ce1d5c2a4852d201a1e2c3f78fe097cb2f944f942198a9208625f2c4e700a21d5c80685490a5a01fc21581df1ca21fbc4e389ff136e46cc5f289631c86264417c877e9c870aa49144be59c8626446cf8ae1113e25ec48486c517c939463ab80510a92077c3bc4ab58c6e2ad422f4e43867a0a8c9124b738ea61fbc3bc4ab588ba0fdc89e405180a22ad4582c7f11ea529ce4f9899112f6191c49986c514e62f4255ac9fd160a2ad479980510f16077c2738feb0a9a390a582cb05138e2dcc4f04b05956a0c045824b739322401c2d48ef313323afc4aa4ab580a2077c3a98ab496530aa472891d480a3488c8bd8b7313fa45ec4f089a500a24774180844880a30bdc17c8051165145ee17982fd22313f2e1518fca9de7401c4c8896307a60d0c02d8b029c873fbc22f4b7389ce1d5c4fb89f922f646e480e8b7315fe154417c900715b128562a68ddd0a5901462d48a15137a01444c04a158b52285443d893d128622744118e4523aa254250ac3970b5226cc4ab896f0c8e14e450a86c5038a3bcc6b5889b1142227457f88f512963874721522b908208e2914c239244f22745f4522580b6228e4518238a447077c55b4e398082040c03b4b73934627dc4fc89df136a46e44b0901d1dca38e2594c9cb139a460c4ac89ad16e62ca47225221855239b290ec6c523d51b964bd89a513e627ac4c889b70dca349a892cc3d1cc1102e20589c69cc3002c2778ee70b2536a63c385c5146e399412987b48a2b1e1c5d28f7d1cc911264e3904d081507fe6d48e6083bf07fc0ef87870eae139c224854d1a3614a41ff84b908ea007c2e28ffd15c9077e4f981ff0dae07fc90e84e10eae150c0ef91252036145428941df83fe48740ef86dd2232468c90fc70d03c148760ef81ff243a1d4c3c584e70dba11242a68c6d1fc21fbc4fe8b0593d626944bd8583160948760ff86dd03be477290dc435086211d468d4a7580b629d20efc1ff0dae077a90cc65d1925077e0ff86dd03bd464e3a9921883bf077c8c952198d661f746468fe4a41b0bcc64f51938d82464a8d4d1a913e1464e4ff90339b6240ca897c4e10b6e1554289503392f640cc2294cbf856a32fa0efc1ff0dba1e2c27381ff0eae15342248c6d19b2346c21a84311fc21fc43b9919303be44ba8c9d127124545b6125824d05c544e60be800e9c87464c7214b2f89c217045974f538f161d6c6328f530fc13df638485c50f653d4e81c8fe49a37162468d859283ff07fc4fd4cd78eb6323466b4df98e16069c34b41ff89ce07fa45dca370f560dce0d8869683ff0dcc0098df903fe1e2c2c484bd15ca39cc45d4df9802607fc1b985c50b8e39cc6fc4a5f935a2614615895686e707fc52f8372962f3ac46a58b0d162e1ee2723c9f31a4f26dc8ea897a94bf004c8b8878b0eb6335c6938a5f15ca162464688ba94bf004c693875b19ae45c42e285c7191a297a1b9c4e706e639cc0ff80130f16391c5728589097a22ee3ad88ba9c8f0dcc73981ff002617142e38df9a072297a682c9e1138e26dc4c8809912c522ee2248ffd008a007c6fc903a86e707fc009837315ca1e2c3ad84491a4e3ff47238cd086e707fc00983730f5622ea646c02b22710dce0ff8013191a1fb41b94c8d83fe171c2e280131a0a00b40148a5f8f161d6c2248a5f0a9e32340474d05802634140178d278eb63d4c66b4d05802600ac1d8920097e700ac005847301c2164a5b5c4871ef929264db8337132107fe4fe80131a0a07fc52484e70eb6) (q (ReplayFast.packedGroup 6 0x1d5c03c86090f160144738854d08a214b4215843508623f843f48fef1f7200bc1d69201219a1c5c13c800f05723c441998feb01ae059c047807d1fe21b042258773018633ec4f589f31a0624145f789fc9fe31dfc055845e9fab0e9c3f04fb99ce6291a1ebc02b205101e61eb80510bc601e43ab854d22f62ba43bf86c11a9d35fe0cb8da487b735fc4d043d787b6182c30385e30a9a3ee43c780790eae139c7ea91e1005e0e8c6a786c10ef21dfc1eb82ff1c120ae47f848ff91fe1e5a7eac54d0f1e1d5c2738d3b1e22490436b8e090ef20aec06f802f1f8f0f5c13b43db8a9a1e3c03c875709ce2dec294852d05fe022c21a8431242600bc2ed800f0746088c3c782b906561d5c273877d0ea20f6c0c38c108e27127c3894fb995d601e27a3c1db042115de3c7802b005203740078577044a124440047b18fee1ec2798c99f23aa26c2788c65d1fa909de13b83309c8f14b429480890862415c7ea800e9c13003c0478b0a9b731e6c3cc86f914d9340627391150b252dee27385290a5a491c21a8b7a990b0a84838485588ba116c24a84d080f327fc42a807900a2178c8d28c61929622745f3ce471349215603c87570a9a2b8403e844886430ba46cf919e81332f5c4c340798a9a01e4401878f064244fc4f089c710aa27f404c85e317ce27fa04cc75709ce14a42968435086202645bdcddd10af164c7f9858c81331d5c61c80992289215603c88030eae2b72190c079100636e203cc78f0eae139c03c91e10a9a01e43c7875709ce0c8442a85e30c16023c297842b10ae27ac5a0c9ff14bf36c43d6894b1473308c68189f290af27fc0ee87ad1296236c42b88910dba2acc4e389eb136e27844c8896b92c614e45a0485589ce14b49238ddd011e164c572802b1fe5161e22d83fd1fc50c8603c807d13fe26dc4f58db113e60af67c0897a817726d44c291eb12dd02664db838d0a5a01fc04c8bd712d60bb204ccdb1147101f618086dd1f8d01e63c787570b0e01e432d865d0a9a003c05d807d01be27144e089ad130e273468082bd0bc61f044a5894f113a208c7dc87570f1e037c15e86070c1600bc4ac86d90ef202641c68f511a6a11d419a87090f710b360d6869880fb01e42c3875700fa0b3405dc7570f1e196c273865d001e037c15e86070c1600bc3a68089009a34ec36b84fd016a02647a88cb11fda382203ec7570f1e01e432d84e70cba003c06f82bd0c0e182c01785e30e9a161c36c8d390ef20c0404c8f511e2201f204cca370f5e087c44b407d81be1e3c7a887b919620cd41b5869900fa0634026807f0176265c4de89e712d2310c42a809881771eb44a583210542263c4c5898512a60e3405d47ada4762c6c3574321912222748258a5e857b139c294852d242612e42c940798a9a01e43ab8587057a0b361818b7a857b01e43c7858709ce1d5c84782b905760af42f18607059a171c58685c509a2003c36b841920550b362738757211e0aec15c800f053e161c3c782cd161a035c2c88cb107fe370429786c100fe27fc6d88321136a32144b743219e8e0e3463042cd8f1e1eb419087b908e241e215ec75709ce003c294924707ee0ffc6e085890b8a0af45d28773059901e62c3854d00f11eb634887b9083a41e20b4c5c7146e2c3468840798db2139c3ab908f05760ae43c78d390ef2003c1808079248e182c0b4808f0a5e0fdc3488b0d0f5a1eac798524789ce14a429683ff1bba164a0dcc2510371491612a837e97cf2f9c49b8aa321b92c0e581879a8dd71bac51752439f620caa3d8c7b11a79490617f82cca47f06bc66a4ec589fe0ab41558ec4a46f1e3c91b523d855a204291dcdb10f8d48263079208a46b007c91a4f4d8d261a5424e8f4d246b007438951219e761e3c01180d722a5234e1598f3b1e7a0b7c0d8806d0045161e159878f0a2a0d9c91a88d30f5617142e38a370b0e29bc79e84ef01be225c3b988df043e448434c48d386ce1e3c7538b0d0e121c2c06b88d311be38d411183b7027a00ac20252398d2e0784349522b9c7a0892815d02b0d221a6412882451bf2196c44b800e87e70a841f9922aa46f183c1d787e0a0ff0a845df4fb9a0fe3ee291ac7e9094f2e942539078a4670c045bd41498b56052431144a18f1e1ecc25087b4a46315947da522f88561152915c2a1071a48aa5becb7d17b948b61509004a45345e44a450298f1e00a406e858d0b2612446998fff066240a423a522787d609c41f252258abe2dea911c1af1e72083e109820f04de076a90dc14d0296017a8f1c85b0f030bf43c04e858dce44c21f9c3f31d09477e4a582a1108147263f484fc9b23310c16481911b2146be24c84d0a3371e1c4755161852a06b450a41578ac2055c31e4e8b905a3a2c40550fb80ba1402838c34d244920be390882e8f53138487d42bd8f520af2801c75b20052c5e0049070917722ec58b4ab18b8245823d8c7b11a5d0dbe1b78ab0a3271e3c8e450cd8f1e43a26f6c2f521992ece3c58dec8d432d3c35048eb8ff223ac5d98ac09b2b1c7c6ca50fba1f6144a15ed0790579400e2a39002a3231ef486e51678b1646ba748c78f1d2141c683880e6a1cb1e248724caf8f1a32ba55ac63515692c5e3c38b169f2b0e8c7ca51538566454a8b0d1911e5141f62739166830b19840c24c4b8f1a41f23d8c7b1189541560109054a08f) (ReplayFast.packedGroup 6 0x285c2f0457f875a3df221dc0510876198405c8755005e1ca45ce443b81721e3c0288755213a003c21d8e0b1efa00ba21dc72908761ad2085ce4301731e3c02880b90216197c330857f01ba04f41eb493f8cb21d2c3aa84390a9a161c297877f0156005a2bfc0510da224fc028810b0cc2197c3a680b90f1e1d54303857f001e147c85380df0ef23f1c3bf493f80a21b4449f4b69946e34ca52dca5b1ea124fe028843900a2042c330865f0e9a02e43c7857f005a003c06f87cd876e12822bfc57f1686385435c457f8afe00bc35c800f04ea2da22bfc7d904f22da400743d7805215fa0e9cc490f81042e05c83d7027a0144085802900561ccc3aa82b903a50f5e02886d101721e3c028875505aa00bc705818707ae1d3c89b43d780a21e3c8a080510eaa02e416a83d68c5f0e344dd42d5897e130c35a41d38da2074a085c0510da2042c02887551fe618bc01481871c160b52317c0510f1e042c05c802f01ba04f4219857fa04a1286915833287af382c651802f030e0b565b48f1a837318bc3198778830f09d413c86b6821701443aa80b909863f7a05cc3d700a202e432c86610cbe1d2c08587fb1612061c028800f1ee22eac3e6410b80a202e4330865f0e96042c0c3c8e1001d042e1eb84a100a202e4330865f0f1e00ac016800f076e43a205cc05107ae02e436887fb0372014205cc0510da224fc16a82b9001a002402883d7021600b401584a10f1e1d5447981cf02fa060c1db833319ee15fc05c81871fe21a4a05cc7550abe10dc266877f1fc618ec05c8016927f01443c7914105a91f36266903c85ab0b541b2c6d100a10b561eb80510f1e042c84b802d0eaa23cc03c859301be003c21d86b5096e07543aa855f08ba07ec3bf410b87ae014408582018ff63bda0dcc7551cf1042e02886d11a020ae43c780510eaa042c0dc893f00520374399833103061ada0dcc2b902fa05fc35b8e150655042e028875507ae34047f9855f0efe0024250878f021606e479d836505aa3ccc2dc84cf127e459c658845e837344fc19a8755057208040dc893f00521ccc0e986b7070206ec4fe879913221f3449e42018572073c813873304e6356470a82011a05042e1eb855f001a00242508051030e3fc43498691034e4424220911b021618ea680c0510da201443aa90971fe63c6c470c78f01be23847b844059a6610143edc01f1a61149e78b898a87af1e3c02883d7005a149c3a5865f0cc2003c06f8f710b2612443ed85e19ffe17841128113112d1f6e1eb878f0a4e1d2c02886610cbe003c06f85931ee21244016802b0fb641e444b8d191a5e0eda293c4e70a4e0ae43c790ed00a133ce11083308a4f0f5c01680510eaa149c25e807909723af2293c7db07ae425c02887550a4e1e3c2c485931ffe035c06f8023001e445420e843b080d149e84b878f22ee423c293800e87af1e3c1eb874b20e233cc06f88e1a40e23821ebc0510da21f6c1eb82b91a0201443aa8e0b074a139c3c780511e2640a21ebc7db1eba01443688d010fb601443aa8e0b1fe6425c06e878f00a23c4c1eb859307fe4092705cca31686299c35b4d0180a2382c330865f19e617146804e1584fe1cca705c0510eaa1f6c70582b91fad382e3aa9177229a1d548bb91450f1e423c1928593001e0ffc705827f04f638528bbc4ef0576423a8a2c78f0eaa003c276908f064a164c1ff8ff2a2830ae4876503d886e40f288ad07100a2425c0078feb143b10ec50e5071a13e0142789c2b314c53a463fb8b0898231fdc69e47db80a2139c3ed90cd213e30443c78feb222a3a4415c8a629d233ffc0078f1b080e12442f08f13188a08923edc051222a139c3ed843f0a9a458a3edc5c50fb6238484f47db946e1714273878f0eaa3f5c47082b9204a41c478d8e910fb63fca88ac78f09ce3dc42c6909f20e143be330800ea0e31d543a882b91e364452825c02d005613b48bb8588a06f0a844c64ff38d761ad413e87329ecf1d5436981d10d7533ce02886610cbe33ca7a6c433206d1f6e51b87db080e160452b8e0b8e663af20e9c78f0d6e074c0c18f67005d3406470800e99e73dc40074ca38d76358435a4c118f1e01443aa86590d96139c78887510576003c78d86bb0d6a34046799036830f1b2c32c8f4d0352003a03cc4bd09721ad2028c18700f217e4028861b075e1e2c3a987ef0fba299c73884a10abe1de43be86d714aa133431c86410e1a16f40f081630172115a535d13f1b121e8465189ea92fb0be4535424d8b26037c1929140830f01e43ab85f50a9201443c781870ff619f45bd418780f217d4028878f0eae139c2a4852d0d0212840c382b3086a09344fe89ff13d636c4914858a849b1e3c705418780f217d402884a10f1e1d5c2738681209610d421885db23c2003c15c87510312061c12683811fe627fa126c2b90f1e30441958333049a25f2825c78f09ce17d42a487571c8e2dea5b4c78f16d1162e2c589b6a057193c3774ff3a27e36c44fe87c312922bfc87787989fe348d49224b6985762da2123c7410f1e091c2c64d03805200b43c782791ac20ccc195820d01ae442267dcf710446087c602d193001d2fbe31f86910926008a5c1c11d078518fe34a82530d21162e6d88b828ac70a8458144a18f1e1fd42dd8c05094234f41b590790932296c31f86390b16158c0b1407989ce))) (q (ReplayFast.packedGroup 6 0x163475880dd085e00841b188dd034e41aa217c6bd0926301414dc1a91e5907de3c5825d0c1233ec20b84211cf61c340fb905d0a22186c1e780df220907de2108f3b082e0acc0db84e10f1616248ae9151085e11d425e8221034a32bc19582571e7a1cfc1d381f7053539ee67d8421082e1824270878b0b821624905847499f71e2c12e82b31b4641741b188dd17021824270920b005d23761d691e883ef07dc89d442f8f1633ec76a425d836e27ec304825d0ed61e2c2128e7b20ba13842a08519085e069c06f80650b263fb425c845508ae1b6c00b442f84ba109427085410a32013c304878b1cf64174470842f0dee264415090570c7e1e8634b86c1031a23743b1442f8c12150412e878b084a39ec787905d0b2a10bc3a1904917021b043b18a55124e2bfc3d083350656087c017442f89c21824470825d0f16109473d8f0f20ba1654788800f0cb618fc36081f4834f00b42129057085e18fc0d382210572407a787c5c113f91dae212878b0eb21b343b5425d836e09744fd4e7b89c216347b880d71e1d31e6814858897031e2c1d780dd1c7909760db8609207a17045c0825d1412105c89f859509c227f4853878b005a00a463c88e1127a003c73d87a084bb06dc270878b0eb215fc65791a70e5209725c0c1b720e22834504903d0b8244fc2ca860909c227f486090b7219a0e9c3b1892715fe2e02860c5350fc941c6270855b20e21462853d20b036e40f42e086090e621d6c65750718c1240f4838903d0b2a17040db909d941243aa838c55b0b8216fc82e81b709c21e2c3ac8caf0e52134483883af01ba48dc2c98857100e0ffc62c880106be055405a824307c141c62bf802ea07b13843c586090b1a035c2c48f711e1e40a69058cb0a04f27f44c88343134935ae3ac86cd1ad53fc68e08ccd0e2232542434fdf921e40aa7e3c44504193d7e7af86a2890f470473290528903121c24086209f6b19244f74f498eb23b62789ccc30f713c3e27085131e1e3ac2781c78b240231941d588069e0313842c68e4b1d610486090831a9d7b1ce418b4e7b866a397a73cc8071ea539ae481800e9cc32f144f44b8197021e6a52ecb0d00461ee4128869286470c8c52e87b89cbf0ae4017822314aa0caa72ec2f5209d33ae3d987b704ce33346754e439cbe1eda605c9ef132a302c4bf4d6d81b6215a6b5c65900f232c4348923517dd1a2634481e09a6713842c4802d005232c49024d318eb21cac7be8d1b8fba0ea44034c918fd62cba5c0cbc5228d287632f8a1d005d246e3ac891a8ed7138432c8f110d2218fc3a88faf23261daa48dc0790cc2246a581d179124d2b261a684fa9473074486341b7836e28363048c8091b3346c23a8857003e3ff23d4c1d10d711ba60a583c28c370acc1e78363048a0cc2306c3ff175d0c7e3948ef28577197c3a841b7836e1fa44fe831f036e1fa415d875309c21e2c3048543212a3ee42158b7b2416391c21882d91f6a4304017913f001e27ac1d68223057248041958717066a1f6c23a85890b2a1e8451c893c864f2644192c34d0ac5059e2ae92328213059c084810d0a2d0c7e3a984e10f1618240ef831f0aba1dfc59890950146346c1ff920b1c52123c23a431f8c121d4c3c5854316f50b662ae84e11e9201c417c91f70aba0be450681e10efd0b462688454836f0aec3a984e10f160b44015802d0c1a1acc3ee8a67096e12f42c4859320ba0b641268325063e0c9c3a881b70c1e186c2ae8e7a8c37392c698460f85ee47420dbcb2f0e1a0a6c12b8181036e198c61c80170ab2316216cc2d10c1a1d4c30d42d18ea61e2c16887310fba183c01742d185761d4c270878b15921f7c1d686e905a215745c08c91200e26440278da113fa144c2ca8b0322d646da168c2bb0ea613843c582d90ea215643bc877d19221b74168830285b30eb446c86e905761d4c3c590570e1a15643bc877d19221b743d4830305ae0b6458e905c91b31d4c270878b11b21d440218d318ab23242564c7530f1609fc5644d039cba3ca2648c77909c22e8c28c8c91243d33de27085c104ce1edc72e8f150a352b762ac8adc992313843bc8c910a310aee3f882bb19ee34063c5860d0fa533de3c587f105762a2467b802e95130ea45b7461b83be2a2215dc61b05761fc43a988d991b21dde36b8a888c3733dc3f8875309c21e2c30d860d1ce21dda30dccf70fe21d4c3c5802f07522b2215dccf70fe21d4c270878b0ea20aec00482b90c3600bc30687778fba12f4800461b8ea61fc467b82bb0f1613843a882b90dd20ad40048d830752186c3ef82730eee3c0c03a42bb8f161d4c27087510fe2340402482bb0c1a39ac3ee85bf1cc10aee27087530fe233dc680878b0ea2012415d86e90086002c6c1802f10ae0ea42fc87df04e61dde54484e10eee324490f47778a36146478087769a0313840078d83082e156490690b699ef1fc43c5860f07561aca531c2b714c531763aa8d6c98931fd43bc4b9d80f20ffc65145e18dee1a4489f44059ad62692085c0510eaa1e3c05c810b0c1e0ebc91b8e710c361fa420282b909ce43b2202c0dd075e183c014802b0f1e482425084ed056616342028fff18b9042e05c8609021511be17c8c82887710cc5d7410b821602e43c780510afe11bc368843a88df01443c780b90afe002427780df1ee200bc2c9872908de) (q (ReplayFast.packedGroup 6 0x404304878b20723194398871309ce1d6c2948535153601fc90083cd07a20e04015854f14e22ee416f85810ec9040618f81f300561d6c27386090f161c4c0c286090eb6040418f81f30f160c4c3ad84e70c121e2c1268f1108e6225a0c2c3a721d240ea080c60909ce1d6c389810103e600ac3c591ce82031e2c06d84e7063e18247f581f300560404703843f0e5228741d38185112f040430480db0f16003c7b88fff044a45945b488968e2710d40f9431f863e45c40f986090e261cc681c8cd68e270c7c0f9875b0c1200ac27381010f163c443898a9b0a5201fc29a828b0a9e40ec8938ddd17723dc42508a370b8a0e0430d8765124a289c39847138eb6139c3c584c109720934900431f863e07cc304802b02021c4c81c8f531f364802389c31f03e600ac3ad84e70c121e2c8fd431f8c12139c3ad81f3087e14a429a8a9b00fe34043f6878b1c0e0e04015831f0e26023c6ee8a710eca3dc44928a370b8a289c30d873197ae2642389c4e70eb610fc2a78528813b02744ac853712b911460458e02880b3cc44ef41f38c1204040178aa924021cc4273860901b61e2c080875b005e2aa44708fef24021014228865908722ecc56991a7026623642c6800d0d9a3ffc38986bb08b207cc34c4451880a1824228810109ce1d6c0178aa911c21e2c21c8ad3026616342ca8ac29553139c3c58139026a0c7454d48e18202480430487310f16101427388e116992a9e15a8fd691c3040490086090eb61cc43c587e10fda1014228802f087a197c569807f0eca24947eb8a27053e26948d982e88aef2e04174440582023e2490084050e62182408084e711c23e2406d878b154e00bc06e88570b1a00347ff8576880b1824080875b005e03743c584e70b2632bc294853515a6022c03f80db11be10143b2892f10b234120eac18303a928366c489a3244228323f2d13f14121f92553c7590625248e330892294af021417648258352425a202c7ed0f160e9c1b087e115521d0c51d8a371a790ffe06b8b0c8437086c37941a793f6069c4f541018202182427380db18ba0142189c8070fc10a2e0059214820304044fd427385520cf4852410181b62b3c145878b0c1234c44d2875b020209cc01680291ac21c5c73c81df08a2139c4e389e113fa27cc581864f1c5e2644553897b0d8e20943b0428b8c1200b4567845114ae3d4c3f6875b09ce096401480db0f16271c4f089f3134a26dc8d9864f05521d945158927124a24c444188bd144e208c20282e9038e01fc6f18a9b0a5a22141ff8857018a153c1898963051637fa1ffc00b07fd2e064cf8383136111463ad84e70f1614d4228852d0862236252bc75b09ce2b3c014802d0c121e2c7be872b04f6295c5a6c8d908722a6a581c78b141227ac5818760959f2e0456786090f1600a401689e10a6e1d94496890909ce1d6c4708b4d075a480438b802d0c12139c470875b0f1615fc0148d8914121a8c215903a970318243c5857f13e52d367889216959f036c4e34a0d941a27da189c339078208b41894a578016197c35f83ff89da0ffc8004a0d9d1e398249dc9270c92361a48dc9a50c9230323d4c6d50f5115ee51b857b14ad16068038be28a1b41a43b1441b802a3a7218eccaf0b2507de2ad8b4c836f0eb420d41a78d9225ea0d1cb4f20a5040668d87e681c31b6c0d140db89c21e2c06d85b70bf2154c5678e231922162438680e11962078401584cd097218e431d845d0fe604040b180af196d03868d180db83ee069c30480e10eb6036c3c5842508420c7427081b70b862fcc8d38e73224a40020dbc42509c21e2c2c4858d1a663ecc8d3842f187a0ec43ee91131e160f4458c40db8f1606dc2128421063a34c43ac870d03c2368420b84e11236170c28680db1fda16048d38cb1170232bc3f3831f20c6444c22e8ea903e707cc0ea40db8eb213843c585931276036c84f8c93001d24ee3c584e10b261d64800802f192a002418f90631806075248dc7590f1616247d991a71962443c1d887dd12361cec1e882b705bd0c766d084e10b822b942c4831d1fe103860fb81a70c1247bc0708d4b09c21e2c49d81df141a1cfc5f7863f20ba1622506c1df09c21e2c90c8a0d20ba06c431f86990cb62d3c7354a0d89c21e2c2c6842f240924ee3ac8d6b0cb2486462d893b001d03863ad8a0d1b4616fc8f781a703ee352c30484e10f162fcc739912520020384657903a97e706dc270878b0fba1f9c40383d1079a0ea41d58b19005e2fcc007866312752b0e8af8ac283ef06dc0fb89fa8ed7320450441f783ee10940db876b180a1654506909c980b07dc30484e10f1631e23b5c1f7034e1e2c6d08f9683ef18243c5876b03ee41740d38b8b03be18fc32e84e10cb6003c602920b10ad30160208eac97171b3432c863e8ed706dc4fd81b70ed617042ca81a70c1213843c58a0d1412077c6028fed0b0232bc5c58454995f12e41ff8856980b28343b585c10b2a069c30481b709c21e2c2c98c05008228245c58518980b1e2c27081a70c1206dc506876b0b8240047398f02971714d43b091db13f92e0600684751dce12e40c2476b8c121e2c0fb442f9ce604d43f3425d85f62e2a0fbc4e1190e3c020d3c6090f1609740fb91870ed610bc159878b20ba0d8c5c088dd034e00ba217c60903ee0974212876b0f16461c15984e10b12) (ReplayFast.packedGroup 6 0x153c17d88571a46056c344485785f601b404f8856912f3c7c00781a1216600bc21a845709961cec16e47138116022404382fb002a1c4c04f815b112e00bc3448415001e06848594897805a225c006841503b6421c01148979e3e4162389d0d704221b6c22184090dba021c045876b0d82153c17d80151a46013c0368857082a449c0d090b3005e271c4fd871310ff278429b8b8509aa2752389c5fd0e251dae06d80128e27133c22b8bab0c7512560d082b506e22122108c08b0a9e08443898495086a00ba24ac54f0e260a4c50a81a1011245ba108c0870a9e0bec00a807100da027c24a9127042210c422d4495801a068479c8b91005e10d47f14211a24e105439d8023052a1daa043c54f05f6005436a900f0422021c01784370e26117422d8071224e12dc20c8587168d021e36a82fb002a403c2a78087027205540078d23086601b422e845b092a215e39d9211004508460e8829304211e2e4e7879a8ed73d1c398c02d00520a4c1088b4307c11c4e17d80151a46117422d815b092a1a2639d90cb004518d62a78d22858323ec7ad81910e5e2bfc3248bc517ba2dac1608355117a20c46ea8e3a8c6319646374609896e130c32045f98dae1564824458189aa276a2bfc7f50f6a1ecc2bdc5cf1cc914562738051091f17d450f448585660b7c79e807320590ffe44e823886471e1c6d043118b82172c4ce85e7133d091e32c8d1e830f061c4fe421b871a31da0c3c4e10202036c3c38b2f0b822eec2c48187048e3fb44f0821b0a6a14f47948ba312c632c464084b90621086e4f580db13fe2cbc3c385c1177613842c481870ed619243c384e10b8216243b0892711f6243c10d8409091e351c37b910c84371e1c27085c10b1211845dd8f291d6615140208f011bba0dc43dc86f70dda36c43ae909f04350c4629880130142117210dcaa71e3614ca0c3c0db100a17043c380db0aa6468c5d18cb1091e105c6d08103008200ac016907920460c8c7a7410193f6086c08089fd233627840c389c70a6e2a548cd80db13fe178c55191a51b661f141b083810cb21e1c06d860b0c0e1d740178fd70af64094872843d188a0ffc19741878202086c4fe919b13c2036c4ff83bb0bc6170418889910a2a1b04242919b0f0e036c8d28db30f8a0d84872865907022c3406b832f065a1d0c15c81871a31145615085c109c21e1c06d8dcb0ec6249c492888f154646946a18d0f21ca23a458688ab01d6035c3138eb30ad2013c1ac823b0595129e6f889e08237036c2c041198236046417443118b821e1c270837106221ee439f865b0d0a4864735448596ae24a44a543118b821e1c270837111761ee4213841f15da189c3478b0d22b2003c0bd80d7056a296210dc9fb13fa17d410d857e848f1fe42dd83108437178c06d821b13fe27ac4f089c70a6e091c364897b0c16181c21c802f0f521c5c54b87c0848f271c29b80db13fe178c61b8927124a24bc55188f5234a1f141c0875d090a091c4c844858f821c7c6878721143223ec324872f1bd21212123c2b311be091c7eb426783762a1210dc10109c217044f584a70bc6182c303875d005e1d8c12c864901b627fc4f085c10ace249c49288fb121e2a8c8d28d430f82343c87283a30e3e1bdc1338a190cf2351c4c8887f119a1cbc0c88e770435129e360860b0eba10e42a091691b462edc5d184172331099e27087870566237c3a8824781be427a080c5e301b6099c0808247140628043d6894b1292253c44188230bea224406d8a03137220ec2b3880513c637bc2538ba50a2a27244d38335200e264c66783151b320b241638385006a033c0b78b74848f040413385e301b627fc4fe87ad12962c9c3b2853516ae091c4e3457f9412178c06d893884cf178c06d81010cb227fc4fd89fd136e15fc5bb8267138d1606303875d08723fca2bfc78701b613846f785c1100a18c485a8ab1084e189c34480d714b904062f180db020227fc4fd89c7136e2ddc133c94b164e091e61985f513c1040608089fd01b62ac412386311009091e2e0878719d504062fa878f09c2036c40289fb13fa17041338e430f6e264419a91fe81b7036c0808be5048d036e12380db06c911ce127825507cd0f360d88692863f1b3c71942739aea479a076c11701da2c82123c9fb020217e43c58273048e0c7c81c8c64863f09cc18f81010bf21e2c68b8aa9005d091e139831f020217e43c5824709ce345c2bf8c6486271bfc380883084e711cc18981010fe609ca189c3cd063e037c06e802f086a0c4a239c31f020217e43c5847309ce345c6328aa90aff00bc53384bd1eea2a6c2c9854b1bb9091e08085f90f160ebc06e9237048e1d042dc858c88e704043f589fc863f1e2c08085f9063e10fe68b827f18c90c7e18f89fa879b1d6c27381010bf21e2c2c6831d0c6a14a218fc1010fd61fcc18f89fd04e71d6c2738101134a26dc15482731136249c5f4876500fe14d459b4273934a46cc57f8883020217e43c589a504e626da18fc1010fe61fac2fc878b0afe00a41d690e9062610ac4fe92010e2e1d6c27389f30c9e3d7c50490570bee26dc06d89c70eb6139c08085f90f1626441a682a1104e258c2a58e4686271d6c27381010bf22a6c8ab8528849b19244d9410181b60404028860909ce31720f9d17514dd040608089fa830b037442b410183e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bf261cc2b306ce1e2417c8f2705ba0b7c085806d00c62fec122802318721ed424f87b698730acc1b382f905be018c16e8f27021601b45fd817f048a1e243fb87e919fe30de15980e304ee0edc6264bfb85660d9c3c48bfa981b0cc4602c277180705fc67c492b85660d9c3c482dd05be24ac7d8807317f742047a24bf385660d9c3c482f720a243fc16f806b00e638d40718029026a08947a24be98a8610e43688c8117c7358c42a4bd3954621b47574bb385660d9c3c487b50f6e2c34385810722ea06a48a9443f8bfe10fa5d7c3770f692e9638083530f312e862d88b918dfe1e5a5bac2cb058e03ec11f88ae96d307146d64b5796c61c8c25586a88f7f1ce439a86c717a21efc5154b4d8cc63b622bdc7eb17fe15ec3da4b45905e1f0c3e0839d0bd620e25a1c59709aa0a1212ec54f04b92cde0d791aa965f0a846154b21a44a1b5c5908778897f0e3415084be923b17e448e4b218ee618cc22e4b058b96145a581c5530b96282a56ec6d1156d161e28c849b19690cbe2a384390a610ca6197874906510fee3ae84391fc6161c1fd8baf0d76287c13e8c3a959f200c6fe4ac3939a16a45024ab18eba149409d8ca295530b54651813b21c5206e26a85970bce206a553c75718712a6e84d83e0952b10e46178da7096e3fca52cd0350d7528763a1874100e63c8a0b1c49b05c645d428885d8821b18e4320810d02c51bb6233871b0dd928563fd855f0f0119ae271841f0a362d3c34b44cb85de4742161caff1572135476d879709fe08fc07d8489105a205c00d884b118a19ac02f82c31cb2132a335c003006e19aa265cab91c32132c4054a0d8f1a3f52501c555196d273e00e85dc91df23bc5bb49bb91de3dfa4d3caa31efd2576198832b026a3b3a4acce491ed2467a49ccd51140924a61c689ae91c326ec2cf89ac919b1f0c4a5894d11b623d428389ad137e25640a68b44917717fc31c48a39f9646dc49a47a59c7a3f9c196472d899a18e2190c7970f3611fc0788efe811b2ddc1c69129129501d63c78bba807f150c3ab808d0fd21fd436e877f206600fc03a42cd916a2a8c45c889d1a923764190407580ea1094166431184ee1f32166c6dd011a3cac66387ab059901d62a187570dba2acc819808d09be01d47958519216e1e94004800b00862fea03ac6dd20661d5c2a18ab3011a1fa43fa87f709be105c210807515022cc421a85e30e5a18541da8137112e2c144ff8d4912c60c444a6804f0126025447a85170b2a188c4f048978f1241e4812832c8e5b150c26f8aed0e590c464d28991234a252c44890071b9e26da03ac5430eae1b74559903300ea2e8c2e0847b027629c203ac07f0dba40cc3ab8543156602343fb87e9112e01d42ea8cb51f7a3c54188878916091eb6511919f0f850c462ea8cd080eb108444b8417004622ec6ee807f0fd21fdc2a184df001e01d428b87af0f4a21244ff8db1114622744a583110f5922ee3ab84df00123ef402387a517f50c4651183109147401c190489780fe1fa43fa87f70a86137c2f1813b14e2023c30a8517005a1ebc3d283b7191e401c4ff91a512962274190487f931631fc4d848578b2a3caa424c2b919e51e2e87f80228e5b2e8c2e087871ca502363ab8adc807f18745478c81007e02345d186151ac6130c0fd90988e2741944e4470f8bfa33921b4c7890f6a1ecc1b48cc489970a94262c657117912fe1a688a2892b01e423a428787820f0c1439122844f45843e742118866106422c420f80462c3438740bf8e9a1d3c20340878a9e004e04382fb002a02fc12e806302aa004c107821122de14c2107c013010e3392009c087002a0bec05f8071009e2e840098d63097e12d436086d50dba1dac22b840913f621fc4e34013810e09740aa801505f602fc031821122de005417d808704ba05541088ba1017e018c42b8013041d08460d090b3005d083e00a82fb010e02fc0edc063001d004e00684e90e5a438c297875b0eae1854009820f21b647e2043c2fb002a153c04382110dba1dac86b80890116215c1138371092a003c21884e903b6336481d82dd0e7e06ac01184150f16115a0edc54f010e084436e876b21ae215c1138089092a003c21884e9098a0dc4045801503b600bc30a82930ff247320edc02d096a076c22b908721cd13161b887ed1f421e1463687b50bfe0f2e24f85d8844f132c2a7885704221b7404386db21ae022c044876b0d820afc17d8015012207746c4870d0e263c7c0078897034211342218bbd085242cc010802f11c20e9c30888cd044e3ae4262884909a61c5c19a83cb11762414494874b17a524a65068fa491c3271c4fd85db098a17f44f08c37124e457c46cc9cf13f923363088c6c8e27153c42b808704221b743b58015001a10c427487130f16115c20a873b004606ac8438b1d03b5215e17d806d02b6348a3c5c44d080e123425884768e2713a4218808b010e084436e876b0a9e005439f874d07fa0a2c22b84b5005e2d0c1d490870c2a133c86c44cb84221b7404386db21ae022c044876b0d82153c17d80150e26225c21884e908ae131c42b84cf09961234017840705261cfc145913f0bc623341f0833513fa1e2c49e8b27138e46344fd48cd8e9a19143608141013e435416f818d066a233447d8aff0cf21e2c4f748cd91e2160c31289e091772bfc3c589fc90af) (ReplayFast.packedGroup 6 0x18140174d618d0e146a358c00d001244e4358869286930d241658ef9059e0a9c1a58e6e9aa328441234917922e1e5a44cc2a116f2226451f4d4b85660cc26a3d1df16ed0b5e3a58f3b05ae145c24d85189a670bfc55f42198fea086255ec7e91a01262617b8ae891df042c2ca85d701aa2bac68087e90eae2af44c3898b131226144cb85e711de48c46168952957b27844e3810b0bae34043f48aeb0b2a01f44ff8abd1a6626bc4ad8539029a23bc3114d33821616542eb8aeb1a02271c03e87e913fe2af426a8d2d145e255c698c4d5145e2ddc150808d129625246148841114e05e42b7857107ea047c01d8dab010934b646b8aa323210ede198832b026a0eda68dcccd0f6934165a58a5516961acc5b78d649a031d5c36e8aee988f179c6234a3b865a28ec083802280d301a40074b559eb22d5476b4cffa3e605921ccc72507321f0a67ecd43133d06fe32881be99f71394271800f0e9633e621280e099e7105c22a4ceb8c023b8a672c65f087a335e8b185fd1563438c558916291271b344494cd18b924282449ccbf0a6a224c85f45cd80e6173428b489389ca138c00781a9112532fe4fd8cbf12c5333e09c87e69983331431c87b309321c4204ec09d231532fe29d89c696db196436689c893af094c0da49c985aa328a4b2c45313fd23ce3cb8a04919b27c44ee85e713a1082e3a182dc83e30e941954077810e01da03cc74d0cbe19840ed8b9e80ef0dc4177820b00ee0adc5cf82dd00ce094c0d78023211a127c7d08b671a7a1d1436a8079119a0f8c14981f10d6e23cc39948cd825e4474705407987d60f940f88f2f0d6d01de105837105de01dc6e98f0516ce127c666868880ef082c03c8077214623343678ccc919b0dc41778b670e8a1d24782904f11991c4e3ae8b6c84171b543ae87a30fda0dc403c82ef197e2c64105874d056e3c7c78d8ff300560b54472420b86e20bbc3d18b190f561fe43f6820b00f22e7c16e8751048e013c71c82530cbe38d487b9127232a2db42f18cdd1296236c5938cc113c6259438989d7139214e474a4cc192c638944f04cbf85de1d2c3a784eb209e23345cf420b8eaa1b4c579407985de01e43c5849d0926127c660820b06e232fc16e4af38fee2bca105c0790f1612741054cc180d6139428d4cbf8342003c32f84e318b51e2e1778d5d0e761e2a105cc690e1901e636a8743056e0ad43a6800f0e9e0bbc20b8c6904161c44129807884171d3c3a6849318b501e63888295041607442198c5b0d6a01e439980db08ed32de3a1874f0e9a036c3f684771aaa31ca657c35f074a0f9a652c9cd0b3e276a64ac1c519812a263f98a889927184430984390f5200ba648c243052d323e39e87471fd131fe3a385130a2e1084039802298f3154c5054c6f8e2e34b2622c9b50d8e25ba079c2ab055a204423480f2987b13548024c37a0ba433a5f9c1130bb929be2ff8a1e925706440008ef9058e03ec6c6490385ea005436d81af1cba3ce49118ba9056e106400747778b961eda1b5c78906d22c342e8836b0f6d18de36b891d084a17e43bb8f3308be18dc254851d0e9632923b9cc8d0fbe130c3f0450b998e142c842448585e62afa10accc700461ee40f9c49d0a25035610a840103e6002461e87f5090a240c2008485187a1fd461c8367056648fc00b81f301aa010458682df1d4e1dcc3ba85d9092e126c22f490385660d9c3c4833122a600744954215856607cc2008009187a1fd461c83670f1208544818e3900ce0cc48a9892b804209242ec8ea6920710040f98009187a1fd415983670f123bf4010801d0bb2121a10ac21503e613ac3ab8401187a1fa43fb87f505660d9c3c489030a8600fc1da8fb1076e0cc401680451ea912160f98c3d05660d9c272806b12060b7c0d88775198e145a200c1f3187a1fa405c8c771ee23d445769148842b07cc00482b306ce1e2446f8041155a3bf20f9cc3905660d9c0f98ea7090a085420082df119b333403b4401842a121408581f31d4e0acc1b382f70802333453744019f6233345fd4215987a0acc1b3821505be1dd4200421583e63a9c38583670566121408586f7187a1fa43fb87f518721e240278e39066209dc6269153042a0e0432e8cbf0352060c3b98695076e102409c8a790c1e27fc6d887c31fbe2522307c96113f2274c4e289df1b6214e42cb88cc880330e41b382b3247e005c0f98ea7187a1e2416f8edd0ee61db40d4868f0d0a003c3a8840108b512160f98ea7187a0d9c3078b0d0e1201cc2428edd0eea1a3c28e460f8c1e07cc75385590e2230f461c849d09323ca45f9801712561dcc22f4b418ab23ca2307c1f31d4e30f43f487f70fea30e415983670f12008400e82490e16183c2428f4506622fec00b87730eea1db406e8ddd09c20edc847802d213e21544f58b310856178c5a041f3987a1fa43fb87f518720acc1b387890f5631dc67e81f3198e175430785d3048a088400b82dd05c6058c00787750eda142c61b908f0056100c8fe41f383e605fc122800f18de044462282df0cb61dcc3b68f630d2131be007807700460b7c77e849b0ee6394261ec3670f121edc6378c3d01b631de2e080b898df0d9c3c487b50f6e127c5d982b3001231140118e3500824152622c01d02223bf261ec3670f121ed43db849f17660acc67e8249198e008c0f9811102fe)) (q (ReplayFast.packedGroup 6 0x2a9c7e48c390fd21fd44d289ff13c20aa424785e30bce077c4ea4237854227f411b87f513c21fa44ff8365008a27542f3807d12f6123e4ff89f3209a43746138a3e846f27f403e897b057e1d5c2b2836513e61df43bc84fd0d8227ac37282a1038a191c0cb830b0f1208dc52d840913aa1a9426984d5138e2aac714890501462d442158af088f70bfc2b286d10f05113e1a682a1189d0d961b284378da2085c0de80898112427a200cb5b058d0d962a88d6b19060be417f874b06ca0dee3688dfd168e2dcc3f48e3286cb2644150874b13fe41343aa86d1087231bc5a342db8dba2ba44ff8617057e0c0417e8963136e07ec4e384490216206c4ea41fb807e07ea16ac4e120ba144c28b862708421af2168c0711ce90aee4ef871913cd0ade58d81d117f1078602280b9056e1c3489781e10b6e15543ab85f520662acc23d42b781b6011405c86dd03f7150c3ab83f10efe0bf440141d18bc610ac84a40498172156402441698e9a325c84f40498172073c3698755008a036c0248ec70ef20bf40b487451006280c89785b71051041627081050b26444c85b4169817205a42708e42830b1e3c0c2416981723b1c17e80450da61d543bc84e101b607440fd8169037907ee21b86b903f61174266880282d3427c3a28169005d07460e89098839f15741808ec6817301446b580b8837b390c5a340b995d602e42778051091e011402880db159d05a6305810589de002c0158d6c8173036c02880b9001a427c36987551e3610ec7b38d9c8173014400781cf213e2a12022c1bd008a28dc15d816901720ddc08281ab05ee335417282b7214505a615d80450b7606f402886cb02d2005c6f840b9817201142dd82bb037a171402886d309ce274c62e84390a9a2eac30382d0817301142dd80db037a02e488c41698cb205a2022c045057706f40288755246204160de80510da2139c62e893f0235011602289890f0e06f40288105008a13bc53181bd00a21b4449f40498eaa3cd2022c2d50fea041427781bd00a21d543c382bb0b22162402480450ea206f402886070da22b7421c893f14f215340fd885485770aec06d81bd01720414277800b00a21d543c382db08ea12ec25c8ae5008a14ca16dc4931e250b560de8dfd00a10aee0de80510f0e15e43fb8b090f6e005c5608499185d04160de80510eaa427c16d80db017204145d38579199a1a2c7eb4105837a014484f82db0eaa036c05c8787020a1b2c15d8b0d0d1629743dc86930ea2209466142bb837a014408286cb213e0b6c3aa878705760b545a442bb837a014408282bb002e007c1b284d1185d0d9602883238fea3bda15dc1bd11660142082c2db0f0e0aec66687b9020a44aa15dc2db037a01443aa80db01721e1c3458323001e13b415d432385b606f402880db01721a2c3aa86611fad0b6e06d81bd00a21d541b282db08e2003c330878706461ee405c857919863c7c7eb4365837a0d92191c1bd00a21d5406d84930da20b6e16d860d21de125216dc4bd0e663b9c014909f17390946087825105b60dea0dec40116820c8c0de44018b8230444db8401089e31044f580db13fe10044c887870b8213843c9855d0a262e8c0328757007e25ec63b800f22ba0fdc2f1852f00fe023263bc55d0a2610241859141046e27ca620c5c109c21e1c63b855d0a262e8c0378c4098ef1004227c5430b8213843c3844e9883109c586907a94b7036c63b810b1a061edc2ae907914b633da583c33104ee08922bace79198e1c2c2ba46a5936e26444bd82a11aea071465e864f113624144ff8a3f0d4a1e143f48c40953b00bc045853094cf17fc632428585420a12275c4eb09d2148430987d1153915263f884eb0e8e1d5c7908e050a9217fc8108f9114cd2a0e4ea85e71a9d274e274800d00161d5c2a684310a5214bc09d8e08925324a44c48757160e1b648198eef007e34043f48448925300fc4598757160e1b648198eef11de39e44e98929138d274e3ab86d91dde2782494c03f00a203544c8892913aa165c72b8e6112ae179c698492991ae2a8c3f4803f00a234b44e989db12522a0a696ce610bce34b273cc78920ed39ae6808e618fd227fa72ec1cf150934163c487e91a09367672e873300562392459c659087236744598a111c8539766b387d89cb3119c83a45cf8b9e2b02729cdd510610136026800e9ca31f7c09e8c729c930eac1f345818b022732721c54d0da210e462e84c3156138ce3ab854d1bfa1b4421c88030fa21dfc2988e5b01160c0a717c78d0ea61fc47d147cb8f961f82711caff114e1e6c2b88335018a0ca251dc49f169e28ea52cc1610ac2190a35aca590d69387e1b88e0b8ff21eea1e5c7b707961ed268dc3791a35381e3a991c89c0701b470f4dff97c621542948531005641126f8c54d0dae30bc21c8b11096e215220ec41d0d2d37be36b900d0e7e1d0c1e68d6506f2361a2bfc7f50afe36ac6f4c379161936863658da098c726dc6318d709bb319740d94bff9bb20ddc1bc8b0d17fd37663c287eb1b552ffe6628bfe9ba7058c3dc4dcf81b61fac2ec42118cb208448d784b7168d36ae3da87b70e163312302c067001d0f3638583cc8c07180c3024da18a9a2c4421c872910a936363c288ea94cf299c2984b078fee2c1a6c3c2f910dd0a5e1f283eb04e20a5a6b5c6d32065359636b820e8c0b) (q (ReplayFast.packedGroup 6 0x1c8c7684c438d9e1daa620c76116023dda61cc2a11d7530de15083551a1244b2613c5f107221f12610c7251a492fee1a68eda97f31d542a68dfd08721fec6ff801705fa3b1a57cc55515f12eae3f78ef6974f155431b83fa974715646104ba185fa24825cec01717d12e6e36884e703792d9e21c84e70bea458a5acc425235e13445ac8699004237625adc7fb1b752d262a18ce29683196c0074b1b8aca34ca584c55d0efd22ce0c888b31c2d2bf6257826110712bae78f82e295d313545094ae589be15345f28ad50bfe1fbc340910b088e1464320812d14e10fee2a6875715c2005c6fe8c2f0da210e422d8dff07f618cc26f868095bb356c0d4806a914b1d2c50889c9114a355a561c60101160cba559c2fb1d052a9e2d98a7980b2306a535cf79174220b47748a6391d21f0a52ecbc722aa28ca52dc38f0f85280e2f6811d0c450b0e55c82c31dad24ae5e289a092270a9c02a82ca91671cd439c8da490f3197c330912690ab1d1c3a288298a8240c2412c7470e8a10e42a38cd681a30344026481b8fd21e14751480f80d61d42376c793207d10be09b842e87af193c376428b89d20a2a06cc0d907ad052629c81488f8f28448cc44e5a12e4572074c4e919c901ee26f920a80d7138c03d400f80d6003a068c0d1001d036606c800e80cb019400740df81be003a021c043001d012e025800e808f011c007407b89ca003a020c041001d00c6018800e8017002c03d40e38016038a073c00b01d1002600480e68f070024071408f8012023a399c4350a9e14c235ec7630d8e25ea0a2c59702891a9600989628d17013c76b462f8c5e281230ec9fd0c1b27fc009899112c641344db8c85138d15e64fe89e1134a258c4db91b315fa27520ebc3eb03ae0f922b1c38107c913f656189e689eb277c712896089730bc4469446382c23dca0c3c5470e1d019e03387f908c5019e150899109720a7c1b882dd031a2e7c02789fb0e6e27840c389c70a6e13d44938ab9095a165c4ea87870f721bdc129806717fa27ac0d48709224213ba108c5e31b65019e4fd806713d62824364807712f5019e36089fb035206bc586897b00da019c3638017001e08444f944f593c227ec726818793c20a844c8829f06e227ec88189630a7a1d944f082a113220dc414f910309722e7c039806b1f4227fc4928aa3030e27542f3861d1b65061e3c989fb0f0e1ee4586818689730a844c8829f173e0dc416e84b909df0aa44d244b98b2a013c4fd87390f1212543fc89e10972271c276c537183512e60888cc70b8201ac1228bfa895b1ce429b8500892b0dc45b387b5022236a45868253093e1c547d785d888c70a7c15482a1134a26441b08789173e2d9c3da902f05b9113e39a879709ea19da1b6c01d11d62c340d686db0e8a1a4a1b2c6c920310b6685690d284d70dc403b87b483d71e147d0849f0f6907a61ce826b0f8d075e138909a81e71e140388fa105e242448208cc680c71664623401380c6004c4ea836500a20bfc48e89eb03ae26444f984e10aca03cc0ef8ae912f5077e15086470d8a3722079c063002627541b2805103ae264415080f283af138417f8c3705b201c41b68bc281e7018c17f836500262754028891d13d6036c4ff89f3012203cc0f0897a81e72524482889b10f2071436280f303862d5c75d880e8027018c33e806305fe004c69d89ea8027018c3fb89fd0ff627842cc801305fe1594048836513e6327c4ff82a10776191c03e897b0d8a065c200835306aa075c47d8aff111e22f46d28deb1256394a0ebc6c5038a21e444d8905129207a475d81c316ae0a32079c1c50d8a07aa009c75700c60bfc2b28c9f13fe2644009856706ca1dfc73f86c115062782076c17d03ad018e03e81df01da125406d878d13aa018c1c080f30b3227843f78d1681e725ec1b289f308c627ac36281df136e018c1c4838b0702125406d89d501da1e343a981c50616113c4c882f9056612e44e384d501e63b6c19a924305b903ce323838101b6275449e8937184621044368f8b16a21c5c25687e7107a178c0794463936e018c1c4838b03be125406d89d50ea625ec076830b0aca0d944f986d7201a2dcc4c889e1069a0a842cc856317821004027893d126e06340c9818f1736224443689c709aa35bc02a88410ca23a2c408885f107a118c091406383be12544bd836513e607144db87930aca018c4c8834d05423c5c44d8aff111e310c164818d032e013c4f586d717362dcc2c18bc080c7077c24a80db13aa1d4c076897b136e15941b289f305f24034159897d0efe27ac4f086c10b3213b479d8f3d05be361c03144ed8566036c00f847909da0cd416f82dd00c7018c7d88c4a89db191c0e2879b127a250c6508c231046244c5e88b5107860f04256814b1be512e62b282f90efe1b04159900d0f26399c038833505c20634535449592f60d944f981c5136e077c4ff904d092a1b5c1ff8fc913210ffe1ff8f16892b27fc4bd836513e626dc4f58db11f0103b61b280ed13fe159424a89e112fa2dcc36b86e4892b0d945f3889b15fe03b44ff80db13aa077c247c9b7134a08de19e8a9881db077c4d2885b13220be43de89b7067a1e4c2b2836501221d5c64e8617134a26dc1c3897b13e62f9c15481c517b6226c44e87230e4a220c45c831701da0f0a0efc36513fa01f44bd82371322) (ReplayFast.packedGroup 6 0x150c26f8fd305ae1a82156c2b30f1a1a9405389e107da26dc0a687530c46354c29a8539098e1dfc4e38c831e66137c7e982d717d2397c350866284e71a9402b89ff01b6275405389e10e2e011c16d89fd0b320fb44db840b134a0acc0a6801304e61ce415684650dfe1c0489f86e118de0cd41a8923f105a005c4bd860d13e61c6c38e81c51072020c2f482ed0ade21ac4504465829a16643cb894310460f0c1e2834f06a2098423285e508ce245a232c5990f2e250447a893710da147c2f4891708ca28c4264451f9066396443080cd0ae509ce352805713fe036c4ea80a713c21c5c02382db13fa16641f689b708162694159878d029a1d4c28f83c3066a09cc26984d50ea2271c57b86a105ee3ccc89f897b0f2e2fa449e854913e509ce023805713fe0fb44db86a5014e27840a6871705b627f428f83c504c20f0c1a8834f01b627542cc82730bca17a441c8027105a245437f87270c9e4012139c6a5008e015c4ff83ed136e1c5c16d89fd014e27840a6851f07860cd406d89d50b32102c4d286b909be271c29c862311e22bfc139913f0f2d1ae6352805713fe036c4ea80a713c21c5c02382db13fa16641f6840b134a0acc3c687530ea21914420900511c642ea139c2b3247e25ec009801701b627543a9860d13e60714139842d0d42271c26a8d748d43150c56585190d0e0b8a139c4d304e518360538da08a3f1a9402b89ff014e278438b804705b627f406d89d50b320fb420589a50566004c45c88b7113a2bfc5e289eb15320cd491f801712f628fc6d089f2881726dc15491b3067a3fe445b8aff11061b8c3ce43ed85e646e216dc0db13aa1d4c3c287e9142e206c72887790ef60b6c57980d505ee26dc4d283b112f609ec1f8851f138e1ae426a89f30c9e2ca216dc81b0702285c3f48785014e004c1d68d6707e20ea420540578c1a015c4fe804513aa1ef43528db10eaa011c77789e10bce0fb44e385970d420b6c4c88af301aa318c4d246a187da36c40238717127e2d1a1f6c05713fa1ef40238db10eaa3bbc00983ec8c1b015c4fe86a5002636c43aa87bd008e14d462489e10a72271c1f6c1fb173907fe0ff8c0080af004c6d8804717f2015c3de860d1b621c5c588801307f636c202bc0471b62015c4db81cb80262fe202bc793002636c43aa87bd008e0eec02b89910a861de45d3880280af150c352834d07761c843de8db10eaa1a6c1f681dd209a12fc11c83ff00ae22440bb81cb09be1a0443b831287db0eec0238db10eaa1dfc15f821580260c0a0b1c65f0cc2003a023c0470da236c2023c6d713fe0fb438b881b142e359c1d489b700261b444f58d8913fe0fb438b881b142e359c1d487e90f0a0eb44d286110ea6394405380450d821b742a680170efa0c0c68d88c92122137c8d786a10f6e085412989f312f62f9c0e2889f12122d442158457150231640b1808f008d23264e389f312f6275426a8b288c4b155473f442d8f1a17da1f6c6c10e2e1b4436b86dd1b6236244fe913f13d6004c4ff897b13e6005c38e871b01b6029c4ea81c507da38bc4d29203140e26421f6c9e10b321a944db8797029a24f44a08ca1184623d433b8b51081210ac1f6842d0a9a115c46484c7103217a43124a078a9a48324b2ca070ec624945518964960f24b449289091546114c6a04ae5868641fa56fc6c71aea2e5256ac37103ae0b72528cc27107223a452847a59c961e9253ac78d160d19ae33581b1162a146416f841f1e3d19ae170866b05c912ce21286d70ab2117c22d84b316b119ae3a6866b1e3d0dde663837714e92b2e32e8b4094eb17546638b0d036229d4171874d1e3e107c34b4a75998e06c42ea8b0d0a2229d250ec7890aea0acc50e8cc70b821eac0d88dd305c629d634b8df91681287615987890aea2b747538b0d0e1220140398a1d079e358476c4a7380421c247ee497d8f1a0cca4b3c78f066524063ae82170a9e022c5b69162875b1d6c63287df075a359a086c10d065d1fbe4ea86a51cae26423b8cf931f9e1f1a359c58b10ae2522340c2a1071a35a4510464184920ca22a4c89d147d029e2af80a70dae2dca223c5a5106109fe0719024821b09fc8bf40a79202157c3f787530bfe1df4223802b086a13340c3860918da029c2a4810c888f17fc5f2855f0fde111c6738ad50d66152452a9002888f2b7c5f286d10fde157c48087530efa1b042ff871713d639cc017827f087e424c6c487470f1a1a044d2842b088e1904053810d164a2b944c88a730ee227dc4bf896714ea272a480c9010ea6157c5b9897d1cfe1d4c3f78bf70abe17fc80187e31d421a04673844702720432480c7ef0ea624042ff8c7292032b7c2af8b730fde1d4c3608cbd175627ac6c4913f12f626445fb81970cf224045659027058d32f63a987ef200e2fde3c68bf70fba0eb4301485791f62bfc33b87970812215a546c07f1519189e3c786268df31be420942c38b3e0b0a64ec75b1ace01ec228802e85a30bd41684c978b4a44b2642c3911a19320e2188cf298ef17f480d4b8387222e0a637cf570f3507de218841703ed31762d28d1296270a84589907e989f1e3c06e8a24912b14e444a44c5855613124e4c75d141e14ba044c75d141e438c294808b01122722625c2a906c904ce62581330f05312e8e1813301c505660ac8e48807300e46ed4c4796c6)))) (q (q (ReplayFast.packedGroup 6 0x3c7a27bc3610e7a1d0c69e84a394761ed2223c6db20910e6e79b806f19a10d0e1a18fc3034201aa1a1c0711f8606ac79b431b8bce36ca189c60114e107be0008b92831f128c311412193ce14dc4e640cf85de210a012c0230b922caa000c34305460afc57f888f0cae1b2c0c68025000226046e38933059227c402780cf1b320c9c4e640cf857e195c01280011b8e185c447834305460b243658981031e36f457f8fc10f36122c40b88e7062616d402a86548003077418d81ef0636077432b80250d96220c57f83430546279c54c8fc10f3608f4245881710c2033c35b800102de048218dc88f15fe0d0c432879a819f1b2c441913102de1ada012c88f15fe0d0c3cd886515fe3f041a1879b09161b2c11e88830546205c43084f7004a077422386b7000205bc18a831b0736033a35bc6cb15fe3f0411e83430f36122c71b44f78c2e1ada0f7c2a30d962bfc1a1879b1f82122c0f788bd047a185c44782c909ee111c71d46b78d962bfc7e0823d06861e6c2458883111e0a8c1cb91110592219435c84f70e35111e3658aff1f8208f41a1879b09161adc22346558b6213dc32a88308e3715ac71d46b995fe3f0444182a3117a0e5c74246b795fe0d0c3cd85a51f82122c44182a30d721ada373c9d50dc73b6c4e346b783de22f232bc0db13aa223c53b831395fe0d0c7e0879b0b4a195c18946558caa22f232bc48b11060d0c15186570d7222f232bc6570e021ada370c7df202a1f7235bc88318a61b9c35b46b98ad637540b7906e8d6f363c18d41ef847a21c40f7460f8c1e08bc57f83430d6e276c76d89cc8d6f183c57f8793014e1ae2307c22f0c1d19f617e8d38845f1adc117867d15fe0d0c5ad8cda8d970d0c65446b795fe0d0c66d87930f7a059433ecaff0d6e19f476989e08cfb1adc33e8aff06861b2c3328db88d972bfc1a18fc10dee014444789c30d9619646e146b7845e19f41008050845f08bc4db467d845e223c57f86b7137e26bc370867d15ca256a33ec7fb0cf91b863c986b991b2315235bc22f15fe0d0c15f830b0d6e26b43de87930f3645cc50a88d88d6f2bfc1a18eda845f0a8c4478343045e271c5df86a4845f2bfc5e082a30686223c11782c883df19b40f74327884a154c28c851d0e9616541938696899313245e045df804200742ef46b5946211fc244812382461412350c33522591a5620b8f930a3119ae0d68e2c8c1f036c4ff460d88721ad2272d0970f1e348427246059ffe412a2fcc78f01ba29022f0c74f1ede28422edc07f0e2515fe2a7845708be10e43b5454999022a3c09d808e8a3f13f4479440b80d615048648da30a32251c00b800f004610c420544c98b2a1472233c7bb1e4a11960398b0c828b17a40a243b38c9a0abe1578918828f1e3c2db80dd0bf62eea097c0650a31015e16b805708de0fea02bc2d7025e271c4ff805113aa27f42cf805713fa27fc80589ea825f0b5c4e389ff025e26dc028897b13d61a944ea89fd13e61b1446886470be217bc2cf83b308ca20e4416904d028d11960e18725071e241a1d9c70311fa3e1a0a3c14706a231ba097cb2513fe0b5c1d986d100a204bc23288d9227e23fc4fe412f85e60dc43fb908d163604bc2338749098f346c1e5446786e22b5416e8cff0052426a1d9c2f3156d0b5e1148fcd04520ecc028810b05ae26921d9c2291bca1fec4ff89c700ae0ecc3e0846593aa0f362f389e08767252c46d83798fde278216bcdc705b63bda114c013002e08a416b8050845327fc02b86d701a2004c00b829d0eae0b5c4e389d506f21d2c114897b209a27cc21587c3038a3094596437993fa13542cf897b12c641344f987c316fe07144a58b8d0bc2236c44e840905da025428242d78eae0b5a14ec8031bc908a62a68b210a510346068821900263b9210cc7f71bc9034e36b821881a3011406a86d701a21cfc32c8af313fe015c4d287ad13e6252c44e8d2681a31b5c068869301a61b5c1e68d6506f2034406a869508323c7c16e82f312b20b8c0279175081227fc02b89a51bde005c2bf87b70eda1d442698df10c1e44f43d640d18dae034420c8691045215fc36b8def002e1d5c2a684311bfd08a636b80d38e7a1e8c57740d181aa1b5c1e681a9045235941bc8def1e3e1814069829d08ca1d1c39e8eef0766005c36b854d1bfe37c421a80ed0bb60a04017901101a111960d4875714221d420dec6d109be06f221bcf4d1e3d102e24b845687db01c4335426f84de0f820efc1df12090c9e37b879e826b04d43c142db8ff6371a0c1c6bb03061ad213dc32b12ba0edc13d86b682cb17e46dd81652482200a16bc6d70cb22a520b2cdbb123a200c17982fd002e12ca05ac6d7084a2d2405a8e28825f1fdc179837107c60fac0978f0702c90ab621b830284e71024263845e84bf36249164047808e015c4ff82730e2e0b6c4fe899101b6275405389e10b321d4c352801305420ab44db8579064e0d340a68ebf17821e342008c6f138e24f44a0894307022bdc44e88f510461f9c1818bd90bc607743118d5304be02542528e3111090ab605389e101b627543528e2f0fe226941f88895138d09ce023805713fe0fb438b82db13fa036c4ea80a713c216643a986a5081626943c68a4704e60e043f385e30c220ab44788aff114e2f144f582d7138e1e5c26a90ba85af0acc3c6875315ee) (ReplayFast.packedGroup 6 0x12541ea851f005e21dc86b83df0a4515fe43780228a4713e439d84e705e214a416f90d90e7a441c8a1451f89ce153c86b860719b214a486c873d0c0912562a7807901b603b4170873b0282435c04382f10122003415a8f39102e10a422a8495095d13e6045860b0a6112be8348763124a289c551892d1212249c57f8f41007a24e428f449589ce1e3c43b8bf51fdd050606d854f010e0bc4048875f085610e4218876b1e3e0f5479c82330bf20502170c0ed00f21d7c06d854f010e0bc404880210ffa0f7c14b835b05c210ac21c843104660f543b58f3887ab076c1ec80bc85c3007c27385310a5241f47fe873d241d08ce8348763124e24b449289091546289c6a0803d0447268c4d08c9512d900f644182a91446350c1cb8d9f1d7612bc01e8d7c8393153c66c8531013e0b7a0a0c78f05660d6c2188435005e0e8c13b8f430446037a076c15509ce036c03c854f21ae0bc43af89ff0ffa03b41ef8cd905c23fbc119843502820724017423389ce153c8b185310ed6029422e414185e201e40aa875f01b627fc07683df05c2153c66c815b0282139c86b808701220eec21c8431086a1dac017825904663b7c16f83d90e7614b4211873f17de163c348423393fe0f5483489c713c226943b185370bda0aa41cb89fd124e24944978cad15fe220c55188f51f1e38741198b3c85c3153c66c84e701b61cf43c78ce705c214a414583d9035210e46d8896487bf036c4ff90d70bc60f7c3c783d487bf2fd42f180db00f21d7c3fe90d705e20f7c1ad82b31f290f7e06d89ff07ab46944a58b27042f129c3b241c986b63e52076c0db0ebe1ff44ff84e721ae153c17880af013e085c3b580ed0bc62fd45f184311e3e271c4f085371b3626941ad878f1f2903b627382170ed6153c67385311fde10c42bf81db1e723faa03cc54f010e0bc43af837100f2036c27387870392056c0aa84f9015e027c10b876b0a463364399853105ba00bc2158495117203b41ea83df1f6241a47a188cc8a47153c5f184310a462c640ed44f98f2613e20e4c7930a9e0bc43af81c909f32e7c0808cd883931e1c27383710a9e0bc43af806d0392336416e88b909f21ee42c4825321ed13e61b882f10a9e336416e808700da22e427380db146e092c0d283e103b60e04218916320d23b320e4c793020101e604390d703920dc42a782f109f2056c03c874f0e860ad478f889508622c3429789d7013e0b9203cc4f906e2153c04382f10ebe2e7c16e80af013e23cc01684350e6637846b184b50986115c34686df00f23bea479c4f905e22e7c04f837105ba05540ad808721ae07242a78615005e339c29883cb085610e421883d507be03b40ed81a902fe41a47a288cd85021d8c38b8b0689f3021c86b81c906e2153c17888cd11e61d1c3a4873d0f123c1416e88e709f200a4647909b027a0f8227cc54f0c2a0a2c29481db087206a483484f891cf00b488e8a9a919b0bc404390d703920dc42a788cd0e9a1d3c3a182b31e3e3364218852f011618546aa911d093a10641f0824f0e21233604382f10dee435c0e483710ebe2e7c16e806d04a62c3486c890121ee3e0c24e849911ce233421c88f11df523360c6875f20d2362447e87630856249c496892511f6242455186791a8223346d948f3810e435c0e4837105e21d7c3dc8895173e0b7403685d90042125c24d849111ce23cc48088ff13c124060c081db0cb606d247fc0870ebe1d543b1892d121223f4215843103b606a45418d4091fb153c22a86df0352284420381da91e70dc42a7808705e201e437c84390eba3e0c35f88f19bf638541f048e78a9e00b421a8de108aa115c05087330986239c0da86df03023bea473c1a90d0628446aa81da912b153c3a6874f053e1d0c1598f1f19b2225421887630a5e249403f808b144e0bac30a81bb19e213e2438c37115aa0a5c4388749175d07261b882f10f0a1fb41e587b502b621c20e0c1c1039225e2468c1db05bd09b61368c9091932bfc45e879b1f6923062cf89c690371fe440d487787463d0c13683e090370dc404382f102c2206c3a4887689db13542cb84ec917f06940ed48b98f0e2c3469548b7899e16e431d48a18ac2058417882dd05be06c40d481db21b2284432d84150862133c20384910c7521ae78f874f0ab621aa44acf1f0e9a1b0421b8ce120d121de3da887187d6093c14b486b80e2317a432c5df052d055e0b082f10c7a055c52c85fd099e00bc39d92269037058404382f10ff22b5240bc6610eba10e45c786ba9007021c4bd47fb90f2248a3f7ca7117720b8a3eec6b10d751e8e21c86d5141e287a044c6d50872153c04441cb8da2072a3cfc75b0f1a0d6c1598a0d1f2a359a0abc60102ad1e762a08e2a835b38b40d68cc688e70ea4239477f8cba196c09746f98d9a19643ae8439168e1aec22a8ba902fa12dc5088ab08d6b0aac91e43ef87de22fc37c45ef8bde17c43b1892715fe3d6476d823f0b3e13544538ab9107a286446086b5003203ec07885050ae60fbc5e284128d6b217426a88a715721ad23bdc54b1d711db64cd89a91db626723aac6c10d2228223a9c029076d1c9e2d88d768e4b2ccc4c8471d94221c6e21c89008d9715042128cfb128d1ae63a58a1102fa1a4a35bc3770a36109c20f8e6515d5195e67d8a0a8cab172450545b58db606bc16e874d1732)) (q (ReplayFast.packedGroup 6 0x1e6003881b05e2007c1ad80ed0fe60c2c86b808711a641a44ff89c70ec624b44928909154636cc4fe906912f627544f989eb038617ba00fc0070a9e021c04880790e76007c0528763124a289c07380bd01da1fcc4ff89a5046646f46cf40ed903605842a790d7010e0bc4432815681cf153c315863302ad02f62a78cd91141029639d81610a9e021c17886c120d23ce41ea84190cb618fc14b857f0c66336200fc00702c2153c04382f1014a1b0483482e9003d029686b80071036058453f89fd00f2153c0438763017a02942f1846319b2177c86c40bd8ec6249c57f86e713f901e6003881b02c2435c2a7808705e2133c53f89fd00f218ec2f180af0ec624940528aa3225a469465240afa0d2108c00f40a5924e24944538aa3234a26044ed89ab13f21604652857105520c3c5154079a1ae001c40d8161099e29fc4fe80210ebe153c04382f10122165424d801f225a0cd414b905f19b2228436f922f0465007e2a786c120d23ce422a843107a9001e2a790d7010e01e4076801f066a1cec1ad8479014a199421186f9000e01e42a7808721ae03b400f873b06b6029421186f91006027e36389f2800f23643b1912d124e27644e589e5135227dc27684d50a6e0aa40df88bd18e2027c3298033000d029619a80af0ec6249c57f80a50ed902be4f089d5138e419c7528a98814b0aa419a88d90ec644b449389d913961354464409f8ec6249c4928aff144e1e6c175897f038a27da00fc2f1003e027c21880bc813f0bc400f820b05ca029404f854f0a5e028405780bd9e3e0b72057c41508ae123405f82dc803f029404f802100f2153c04382f10ebe007c0da871d084602f4218865b080e1234249875508ae1d8c4928a27015e2f0c16f852f053e01fc17589f3038a25ea057c0af0142075c297875b0ff902f678f88d0803f029486b807901da236404382b5035205f40c0801f0182153c21c875d21c633c477d875101161f5c30a401f82fe06a405290d700f203b446c854f010e007c63684390181007e052809f003e03b42a78087012202f439e8ce7191e14a4099842b087210d4119802f07460ca205ec079056a029404f801f01da435c04382f1163202f43ae878306620912052c09f003e03b403c90d7010e0bc43a584d30e821d1c3a78a1109d20b7416f81a902fe0294073815503921e0c2158439066241a43b182232362249a073c17d02fe008400f824b01ce0eac04581f1001204fa073c75f05021b7c148901701ce0f82148c54f086a1ccc0508fe2850310e472d8efa84971d7c3fe81d6848b024425740bd8a9e024404581f10a6210ac21c8232814b28440be817f0e9e1d1c3a0874b01221d7c05e824505221e0c19880a4848b1d0446c861103ae13ac060d06921d502f62908a1109d21d3c3a387410e96153c048875f02aa02bc3c18fe3066202943088d6707521b7c2759082814b185467884ae813f0bc404f874f14220b740d290d8813f03b42a782f101820a0404f837d017a055430a8d63014a02bc5e1852e817b0df404f80ed01820a042a782f105c202f4297806d0e861cf41058023049609140d283e107aa04f407183db0c290b861be809f01da0304140807921ae175c2a7808705e2022c30a8d63096a028422a82e507be008c17081151e7210648e143df85e23c1417280ed010e00741259041048a04cc1f0889507b70cc488e437d813e01e407680c10502435c46c854f010e0bc466c91630a6214a416f82dd21b21cf403680a1031a09140d8813308b641a419884090ec6249c6c4837d11f619ec1ed409f81da030414080790a9e021c178875f085610e4218843507be0fac0ad8023013e14b45e188bf0415027e04f83d9034a0b921f5c75f05e202441ea8f3904660fac045802f07463baa1f5c0bd0a5a01b488b820a87bf0bc430a8155052304f477542818a9e435c178875b050218446b3861307520f7c0ad802305220f8c3e484d107d610c42928f1f11ba039422180af03b6117c79c842888873c7c17281a500990fae2a7852f014a2f8a1efcd67075218442a790d7010e0bc41f0829109a2008c03680bd05ca149422a82e105d33ce420c83d485c33e7c0da42818eb6153c86b808705e231b4228828b0a5a10d41ec802f1e720ea421484d108be029405083e11e0a0a44073cdfb0fcd0306076808705e21d7c060815b00460f7c174875b02b6008c360808705e21d7c6b3829107520f8c3e887c90ec6249451380e7087210c422186df1e3e0b82073c29105e2056c2a780e70a5e091403f8133050228940dd84ef05d50f7e0aa86c101da01e42a7808705e21d7c3b18925154627fc3fe82e90bc618543e284350702039c12583e285d3153c66c81c90872110c36f82e18d0635ea073c2e50416027c29740c180f2153c178875f01ce10d422580c10186022c036802f00460a441f083eb07521ff2073c6c101da01e486b854f010e0bc43b1892d124a24245518a2701ce336463691630a6214a403f82df05ba436439e806d048a092c09983e106620e044a282e881cf175c178875f0bc60b843ad8d670c260ea41f283e10fa21f241488cb3004601b408a90ab0dbe12e490c80e707a90b863af89ff0ffa158c3e240ed8a9e1d7c27380ed05c21cec0a084950ed60f7c8b144958a9e12541ef8cd8892b0bc407682e10e76153c03c814109f2) (q (ReplayFast.packedGroup 6 0x13c449f8b9b1b4e275438b8d4500c502e64f0829d0b5202e44a4845595fe075a05cc45513c227fc27880b902160c6c4ea44558f2610a205cc45513c227fc27889a50c1e252466e85e70172275222ac4f101721b7455d89d50eae48c44f089ff0b5226242f38953130a26ec616429d8f260a743c9854d02f9112e2da8c6908461cea221c7f11bc910de009832313f910b640888808647029c4ff842d06460e043d8839713490c8e191855f014e1d5c62486dd085a12144f986c113fe25ec4c88c9b038a0a84653442d814e0c8c3fa87570abe1df462486dd0d8227fc18180d5134a27cc6938a4d12f510a60e58ace882b191c57144039cfa19ea0dcc75717d2320461786d1037109d617e87570ab22d7a0efc64703be2f420bec6d715f61d5c33e817c83ab09d40ea43f387f62adc7998df086f724fc1bd43e58872029c84a90c317d21f443d4801683cf079c1f243ed8cb613a43ad842c856b0ad47b743eb80aa0174516411b823632021efc37100ee1ee21eec5d3198e17043c49079162e21221edc74b0efd0f5638b8b5287970b045c942d1802a0bd470182d0875720d444542cf869a0b3c713804f0cf6102426443a58f6a33341e543a385e61fc43cf4285832e0a12180c75706022c2217bc6d905ee2ada1bec4df06ee12a205fc0bf20490dce1598e9884ff1e1406d81c310020cac217827e86df2bf441642f99582382a14bc5590e8e1d1436b90308037006c46240d38aba0be414b40b5807e034c25980b5002d06b636d8daf0d962c340d643218a82100c641820718b10c76285806a80f7184403d430f89be342a17fc021139d0ba615a86610ea10b960bd8e6485c3003c28b429780e20fb476f806a8523137c414428186e23a32137cb1d23d1094628e8519198e37e403540b5816a12ca125c07105ea416c86742458cbe316a121c37100ee09ac3dd87490ba61e2a119c97b0d8a27ca112c5951cd1080e212849f092e080c716422380e62b2c1b9802284171d2c844806a832706bc36d8e2c82ff094434b417b8ba62a4a0a3ca910f6a174c560413fa3ae265a09ec13b177104c64ee895f14ca303a082c541110d040632d865d03b503660c98353199102de0d080ce815b03fc71d407589c21e3c01480dd02fe003405682b3094204f409c807514860c742df861b0a1e14c2056c0dd015a1e4c2e08045020201d2056c0dd00521e3c05684e117ea0c7484a40ad815a036406e802909c21e3c5fa8075063a165405b875d141243f205bc02917ea036c5698c6b00fe14d405b8765124e249457f8a2703ae26543178bd6816f28044dc899310763262056c17f001a037401484e10f1e0e942508743016e0c7469483a5189e1e3c06e80b700ea16fc4008a43048600ac270859319620d740bf800d027e0f840568541020902b605680a30a3102de1d28c4f02fe003406e84e10f1e04c40a3817b09ca11c428d8513044a0d7c400801d04863e4c05b83e0828f036c3c7817f02620e9406e8c4f028e170482e85c30b7e0d744008243195e0f8410587750ff9084637d8b74841704c41f084e104160bfc34a420b81b61ff20ebcd450f2d06162ad851c82ff1384015860b0309036606e802b09c21e3c0eb820b042240941118e3d12ce1cfc82e817b08ea0364249817f2471084620f865b001a075c10580dd00521e3c25082b30422089452142118f1e18fc6218210844b003401484e10f1e4174112817b0a363a042389079021e0d7c1bf41d781ba00a4270878f0eae3c440eb905d148605ec09e86270a36088c2388023044a043c74042239e2203620ebc0dd09c21e3c0eb841f204a443c71e41d789c21e3c3ab8f1101ba075c71e874d056618fc36c82118afa1a5c12a864083af138409e86d703ad082e3c780dd027a290c270820b03ae1dac09e878f01ba290c5c5820b8f1e138488741d7805618fc32d818483931c0437f882c83871fb41d384f682fb059416b4157902621820aac34b0dd105062e98cc715821c2c3da40ed91c624f44a585710ade350c19040e7847222741f940c1a0d207d205ec5c90aa631fa057d19713f1029606d83710f0a1fb426340a18cbe1984808401f9e7e449a003c54f000e007c561843900f217fc3f991631cb63a8203cc0070a9e007c21c8ac305e2206c86b808700f20cd439d835b099e028419783dd00fe165424d845513fe1b043b1912d124a26a45138d9e81432d9c3ae84390bfa2db401789ff015e438c050874d0ff502863ae8ab10d821d8c493892515fe2a8c5138b890ed901e6003854f003e1d7421c8ac3010e01e42f185fd005e27fc05790e300fe02843a6829f086e1b043b18dcb124a1c5c5138ced0d7d028600f854f0872438c1788087000e05843ae82df014221e40528824815f178c3ae88a4814b1b046e587170d7e355c862826e81430b7c43c875080f310e4561854f16ce0bc40b0808719b2458c83680bd0e8e284416e836f034a1e0c7d88f8306623bec47388f0803f0bc400381610a9e435c043875f003e17d4273876b116e336439d80bd028214ac29482df05ba1cf405081d708b62ad45de914a803f001c40d8087003e0d6c07680790b2a18b405e80c080f3001c40d82f1003e0d6c07687f302c2435c2a7808700f2133c0578ceb0c761d8c2f185fd124e24940178aa3074608441f089db140a1604652826d1c45) (ReplayFast.packedGroup 6 0x1d5c4c88681136d01a626f8069224e1e72034c0cd204a150c26f8b31009a003c0348dbb123a109436b80b5216a040c06d81648207282c17f85dd040607cc0d940cd89be0334020879c819b040c26f87571e221e3c0998783026e2cc2050c2a11b2101260bc80cd009202843a5892103960ab20bcc1bd01990286066846f09420fea024c0cd17421b4c06681cf02f20fc41a581bd0a92320454789d30e8a1d34050804910f2470c20d87cd196a09dc3168bf28697033436983f1039e0f920bcc03f019b271c02889fd1a0a271c02889fd0f1210dc08580cd02f21fdc1b080d1074905e64db89ff008e0e343e1894b0216271c02889fd01aa10dc46d8378819b27fc4e3805113fa24a44e3805113fa3a4406a84370216275426a875702f226144d880cd13660a8491886490dd6255a0bcc6d3138e01444fe8e91008e035421b838d0f86252c44e803b0a4e37d443f403b821601444fe80d5008e0e343e1894d11ea275426a830b0b2e179c616803b2066254a04cc9ad130e02640aa80371a6a018408fc8470109046608c838b18dd03364d68597136100ee1508b77011a351c614894b129205e444888a70ae215bc01d811f07ea204442f803506960332194c1d5218a0ca22b1c4c3096e18ea0f9c49f03e512b603189e089070c944db441b80d60dfe2a185868227044c1bf4107846627aa081c103020e32d2139c85704e50de61bc89c6826b04d419541f78eae198c407412b95960bb2084c1f7204a01941ec841b009a04ac084434b86960b22176c51b0d6e109c34791c081ef03dc241882c80bf0bb4422803700be03ec3744037806e23b2176c84d1072360413482ec877f14dc60d84ad09b235f218ccb1f14d50b5e16b8ac6845b0e1c78e83bf10ba28c4116831888c70e1c23186191ae1157e29e8f0d1ff1107656586870b090b4e3a68f1f05a610722aec7350cde2e1229cc071191114be2178f188a571ee419a85688a4b13fc20486308a47148c2f58a188a47249c4928aff154620bc3e045219c8a359a28fc925144e249c1508bd7117a01fc5b845158f0a1fb472287590fa61f2a13fc78906c21fb41d38d3d0f6a331c2e985d5049209fa0a0c7850fda0504285c7850fda42f227cc28b07b106d61ad82b305c60b7c17781b489ef16b437f81f489d72a5c51143dd8baa0f72274cd451ed5139636d866a85c301ac85c82e0899f2b7458143a191620e82264c6c11049131e6cf8eb50102292a25cc2a11d0d12ce2678ac082a704640a944af8eb21fcc5448f210dc21ca4017444b85de112a23cc7f914f60a0412987148627320454783131cd10b460358b0f05c10aae043824b8ab60b44125425b835e11e448141e5871628620b6c16d05560b9a08bc0fb1d3d03d619b82a3129625244a78891164e220c4118bcf05921d8c18a8c17078608d41e081e501ea096c08b88888953274406d89f089431b3432c8290892b197467c42e180d60b8223dcb6f0c050df63c9843706fa12ca00dc97301b62602001c0030035106620c8f1e88f3040486a44639296253c59388230eca187c1e1445b9a8a2882209c7e91bc906ce0d98e2c87ff0a846cb4251961a01bc128437b8b3207d2198c92f11ea24945518a0285af24945138aa3007a249a15bc7a50a2e146424d85dd020e2912142c5ad172109ce4828949056d097e4db89f3014e27fc02b85550eae097c2ca8bc115fe137c142425f93fe0e3425f80e7009e134c28b417d871a0ffa077cc27151620e202bc051138d002e00583d880a31e4c028855f014e03bc0be84f100ae1872077c0ef134a01442af879309e2029c4ff805704be28548e2425f80a2029c07789a513fe097c42d80ef04be0144278851513aa1e4c053855f00ae46ec1398eda84bf01442788793014e157c02b899081df1e4c278805101de042c4ea859f04be28544c889b717820d34139c93d112209ca142c2a11d8109ce03e907f12c5097e3c984f100a203bc08589d50b3e13546a2827304be2642139c55f014e1d5c3688439040224fc55b80e91fe60c0c7f180ab0e1d03be2af80a700af1d5c570805680a31d5c4f085a900a20b5c07789f30a9a2b844bd81c504e627ac119804718a2075a139c01312c6153490689b7029a27cc3ab8ae112f6071400b853901b6275426a86d71bfe011c215864f0d5624144858ab911ea13fc1398628826b04d419840ef932203bc0288443050a27842d4837b127a2f044db437b8542014406d89d509aa3c22142c2d713c20a1415089b51d7e004c4b0428581de110c02840ef85ae27cc4f0805101b6275416b8991050a1fc407786470542014406d89d509aa27842d486eb0d4903be26a85a913d240dc4d980ef064a3afc49e89371286015444e884110da208c3288653101a2044427885f06f615c42098119071642c2209c08521e200d21bdc84f0bca17a450c80851b2d0a16680899113d6014406d89d509aa27842d4801312f60a144b1401b8036104a16bc05105ae1b4c6fe854d0872283c63687d119250b5e16b80170eae1b442a684391bfd0b5e02884f108de1b442b282d701120dea16bc7f108f50a767b684fe81df2f044c84035806a03bc06640b980b60b0a028c9e101720a74278805113aa1e4c16b80571322004c15084d50b52258c29c805b0dd62d0c5aa866d13d50a7605c84f105ae1b4405c89e113fe))))) (q (q (q (ReplayFast.packedGroup 6 0x8be17a825a84530ae41ee42198f1a0eb210ac6611cb908063ae843a83f7196418f41f79c1a03520f3cdb10176372a0f0c76513c214d429e8537138e1094505877f0b2a47c20efc3d91469069e3b186c309e9004e00981a683a3004c88f41cf80261d520e5c0131439019e0098066837b004c65f41b98026224a04ec013013906ce00987e48313004c75b4181802644ca0bcc01320e5059e00990e482cb004c182414780260c220a1c0130ffd04f600989e2826b004c4dc41338026201208cc013060d042e00989fa820f004c3fe41038026280206dc013100d0356009899281a7004c4f640d180261b7a05dc0131411029e4ef89f70b32407202bc05721a102664fb89ef00fb191c1548c0680b314ec27f850100b239ba03ac01309be146416f82e307fa06040d583d9061101a61b1821f1a95015e864849b0a723f0c6f68f3b20850146027806f161a1ee4288877f0f421a42024c2a91cc5011e1bb8466808b079c1f4403f8f0a051a01dc5210a29004e01f80130eae00ec58d80d0807700fc022804900a2004c02386d11b121fc43ab854d16721b74360803b134a0aa405380db13aa27cc0688785074a0cd44e384d513222c4c05d405180261fc461a40498026110c022c03f0026153401d89a50eae034458d8045090a0c8c6e3403f809201444f989ff007626941cb82a90eae004c02b82f315ee1b042ac84850c4a059401f897b13d6071451f889f113a24244a58b5103a2337202bc03f0ab226444ff8057002600ec16d89a480af004c01d91e31349014600982011bfa1fdc21440498ab21d5c00987f10ef21b045d18dbb0f02483426f804713e625ec4f581df132100fe13a801380d2012402880d3007e036c3f4801300e90146024803f00ae27f43f48dfd1bca01a401d86e4809300ec4d2803f01b627543de8069200e012473589fd00a246ec2cc8a99127a250c448889d104601f48c18987135a0b2408c809880fb012401d803f0f7a39ac03489fd2376036c4ea8a991286208c49e889d11221b742a69007134a1d5c26f83011ff629dc4db82c9031a0e0c78b90f11abe013c0dd807f050614647e38a80807f01a401f803b134a371c03e803f0dba07ea03ec03b007e01a44d28dc700fa00ec01f844900d3004c03440cd81b62752034c0cd05ee01a2066c01700d203341be84130451033601f803b019a036c2bc40cd807e0594114406980d227cc4c4897b007626948d9803b134a0aa40348a3f113e24246c48047020e2f4205dc95f082a254205acf1f19b210c409e8a8080eb00fc01d857880d300fc23786d107e501264f0803f886e01444e385550076269421b80a713fe1d5c01f8b3512b2401c26f8ad9045e264201fc03b134a029c4ff803f124226dc1c3867f086e01244db803b134a27ac19e8b7c807f00ec4d280690552029c4ac8f330092155421b89ff0eae1a944bd89eb136e0cf426f81b9059a2b644f983c305122bfc01f81431ed60ee4391848b050d01a605389ff0076471a024c555086e18dc250825f132101163ab82fd157d00fe05382bd13fd00ee03a854309be00fc023803b00d2012405a89fd020e03540668045136a26140ef896e808b033405d803b007e02d44fe80d513c201144ea804900ea1d5c08189ff0bce264452f8a8d0119040e01d803f016a27f406a80750fd2034e10a8af4819b01a44f540b5817601a44f089eb009201a46c48075007608cc6a280b501b627543c980bb0a86137c01f87570b3233d449e8ca10cee1024795851905fe013c241807b14aa26443c680db05663f4c2058189019902d60348d4500ea00fc01d80491b1227fc05a89ea817701d401f803b009201a46c480a7086e27fc4f58d45016b08cc3594075807e00ec034804900ea029c21b89ff13d601448044075807e00ec3ab8013138e01444fe80d50606278412087e90216275426a8049007601a408380d5007e36244ff89eb1322179c6a380ba807f15340348049007e1e4c02280d50f1244d41b087f718221ec46978437074a331c1da8ccd09be09240698695026a07da01fc9fd00a2271c3ab803f014e2be44ff86c100d244fc4fe80491b1227cc13989ea807f01a401f80b513aa004c03a878f0eae034c5bd82d50c0e2fd41ae821f1eba0caa069c4df0eae034a01fc4df0eae1e347388d830c2600fc069d02517722c2a01fce2f0eae1e347388d6704f2360c1d383a309be25f41958e4b06fe0d7a01dc03f13222cd401d40cd8a5e25f205ac04713fa3514069403f807600fc4fe804900d203346a28543008e07844ea80b505fa327c069c4ad13fd02d603481e1007600fc4fe82a1057e35142a184df136e0d3405a8935009e14643c680490076033401f854309be1d5c03d9231082e295481282b6819b00fc4fe8757142a097c392403b938e01244f9805113fa01a455e805113fa10dc4778c110216275426a80491b1227fc36e803b05422a1c45e85e712922f344d8403b80a227f421b88ef182203544c5803b130901a6066806900a2034a034c069138d034e10c89fc819b01a4066892901a1033669d80cd00d20c0c06a80d0819b01a43ab855124660334068c05713f9033670380d080d31d5c034800d0cb6107c06680d302ce1b5c6e040cd80d2107c32d84df0eae150c4a385191f260a5c2fb406989be1d5c03482971e2102d64ff854309be) (ReplayFast.packedGroup 6 0xddc56e878517fe0ab409581cb00e62c348e087b9084e05fa0f2c1330f6d06160388421030907362f38dca833f1e142bd4061806e01820b2c5e91431043e1c481e48117137c3ad87850a8205ec05a80d11cca06ac17180438086022a068c711021d010e2ff807b02f613443f687c90a821d6c26f819f01a2059413a81cd0086081c12a87af0999081e309807b04821b920e6c00f1cca2c620cfc17b0a821d6c0cf821d1cca06ac05a82750862316410382dc811700740bd87eb00f613443c285410eb6137c640852d0116067c1558b3b1ce6333a045c10b0a821d6c26f852d0a5210c4893817b0fda022c66c8e65034a05e20dbc763124e24b447d89090cee1a8c4f4408b8a821d6c26f852d0a5210c4893801d009e03344c888a9095a022c14183a3036e26920cfc01d0eb6137c272821d0a5a22a489380150506028c0cf81cd051e0822272c431057a005462c44ad8546004c52484fa843b1f446b3875b09be0a3c64984ad043a010a266c4df02f61e146d785170f724704027833520f2264408589a5054613ec05d801309673204861872b192512b63ad84df1ace1f543e88c091926010e0218b4c821f008c6638517021e1ee224ccac10ba6137c2144497892a1f12122c417048912562f18c810cfd11ae16d87b30f6e09541bc8a6906c5118632c86cd0c19117e3ae8aa90a51116637986ef0e3e11aa22bc74f211601aa223c59f187910f6088825c886b022405d425d8a9e00547fa825c88031fe41f085cf096629621f1c5ab0b4e22ba1f0c7f9239a1eec14a8cc4844f0d2c3dc40e581ca002a0e1c1f31581030e0b0870d0ff2070c388849907c1002e2a7801504ba089c061802f0016043c39843759eba0f8a113c08b04b9070e14a82552399039600a86db099a15846918d631a0d02ce1ba820e80173ea400540a98fda0a0c0bd829307522d82026c7850fda056c066801504e61b6c2858227161a008c10784ad092e117c22c81c30e7e1d2c3a6865b016602a45d680e500990f863fc8cc50c850ef606b837c802f15046d190c90872320400b8457092e12d42684203894227ca0f0c2fd05da31e20e9cfdb12f506b6581874711d501062508040822733ec2a08447092a08cc36d82910cb6449c29687c7086a06b421283db1b46165402786cb019a405c56b8d67077a33bc149849f04061a641f0818d066a2d72020c1ad0db60a441198acb0a8210941ed8495088e196c3e389fd10aa368c2ca874d008210d467d91270a5a178c08981d30d9626444ff80cd202e2b5c6b383bd19de0a4c24f82030d320f84150818d066a10020e9cdb10f82252457f89fd03a60f4c19a8f5d0659044e67d8541088e125411986db0522196c893852d0bc606b456584251b4616540898db10f8243cc4a44113835a125411986db0522196c8938041084a2b2c3a68da3009e1b2c08981e115ae27fa0f0c9ff019a26441de80210fb629d480388a313f9044e0d68cfb092a08cc36d82910cb62b2c020874d009e10946d186f70216139434c85c9022606344ff899114ea401c165888f1122249c49e81e08563165474a8300855f0abc158442d801a197c21e8a11080d0c0e17f83030045098e071804082eb134c39a84d909ae0de423086f504c605d421644e786023a9a097c431025d138e16f82e3035e051a270c1b31cf21ed418f9078895b197465c44a38cb21b3c688448789be321a233c35d08cd121616f82dd090738e4184440b89be15042128da30536251c1bb840b00420ef2228ca110a5a114427c447b8cb21b343ae871d162210e43ee447785e6091a238d1e5056911be2f1871288cf0c7c0114309980a352a09bc029180607c2034c2f30eba1e2475382b305d21d441ae831f0cbe008c06f828700d221e409b871285ef3214531413786120bdc01740e5826e0392224c379231e0df2221caed1962383c1b1443b8cc2197c03244379ef60352214c55b1655106e45388830b36031c75e4415a1be27ca209c963029a27821fec7eb0eb211ec3f043fb8d9a196421c8fd11aa10fe663d8bdc87eb022425080130ec50fce044898e87e3209425743ef853e401c1b084a287d313547368eda816b150405a42038db6080a1f2c021090d0ab656e82ac85b328e416c403f8fda00fa0f5c7ed03d50f763c48574877b159c2ee43b58ace1e421d6c5670c290e962b385d88013159c00443a38ace1e0a071c56701c50dfe2b3847681cb159c072437d8b2227521bcc58913a90d8e2c689d481bf037c4ea435f8b7e27521aec5c713a9035e06b89d481bb03744ea434b8b822752191c47113a90c7e2e289d48613182c4ea43078bf62752182c5f513a90c0e2de89d4860316ec4ea42ff8b72275217ec5b713a90bde30389d485e7139c4ea42ed89c2275216dc78713a906ce3c789d481cf0e3407341318f2606ca081c54f1c8d026604c810281a704c406942d587f232da166d1d31b2502d643580b48407080c32b411b8236371215ec4e30d290ae629d8aa6856f302c08140258aa60092156c37705d90a5e24483ee825f01ac09741f183e21d4a0e5c36703950a2633086b0844f1b6c11342878042186a141c4df193905663f9815884eb150464141eb86e207aa079c7ed01e509ce36d916084bf0bbc34440e18cba038212dc78d11b906de3c681b684831e3472f41c383860ef2119c4df0f39)) (q (ReplayFast.packedGroup 6 0x1e243dc8cc50ba207c2028c9ff136e41343e182a111d208d46b7882c8067479471c8e34802f1d6452a872917ed002608589b70066002400b8991008212844d289f312f60a8c19b86c709f6013c119400980661284212801713220184004874b00d614240e78229031a3eac764400980c200cc00483dd002e023466385d50ba61ebc4c887850eb608cc2a0807b02fe295414f8051034102360198425002e00244c88785054214aa030c03307ba1eac6d74049884a156c1284009802e002401989ff02660f7402091c6807301fc0244033821600cc2788009002e03344c88061007202346c489b3134227a44ee876f017e0cdc151888f110606fc45e8bcf0592305c18a84dd0ada031c2b5816f103a204c42591ec807326dc0308017200e02340048033132203342788d890126032c0508927111e033426d84dd09e224c441189a5066e2f3c16481911026212c5ea814b0071032e6c488bd017f249c050c0bb0ec5024e4cf89df17020cdc36184fb19921d8c0c88927124a24c444188bd18a6289c4118c1709ba202c2bb8bd5018e211404991ec811b005c0048061006627ac4c880cd09e2023405f84dd09b6278429e84f1136e258c05083f4817f13c40668991011a278429e891b12c624941fa408d8eca02344f089b709b61374050c927111e24c441189a500ea29240aa8d35014102363b2891b1249018626f803302f641e403d85410eb61e1406680d106fe05fc8128417086202fa019c9ff00c2002400b84f1011a04f401980d4811b018400b800901aa042406589b3133226c46e38d4912962c9c3b18e250d860232065c0170012018406a8109023613c44f0811f129625244488b2711061d8c712813505460e1c19b8bcf182e0b2418a816f0196379c41f41359342255456386c312da02244d1411f802e002403080d50212352208dc98d130604fc6e3894b164e1d943b181f70d860fca084c5e30bce32048ec89b113ba267c4c5814d13be1b0c3238763124e220c45e856d182d03562a080610696010a046c957011226d2030c4df13fe042c3c4800902f641e403080d512962c9c3b287630a7a1b0408d80090ec61b04286808d034e257a046c541011a08a4084411b82362a3c640865f0cc21d3409d83d91bba0c4206ac0d500c2179c8c84061802e00244ee811f00c2252c44e8b270ec61b0c4ef8a8f00fe21fa030c5e300c1047e0048c8113ba277c361821c81ab1e240048017069602342a08da302d6145a046c789085241e40f2406180120692019c5e7026a26941c380d5066e35240cd81ff129625244a7808d113a106c411803300c20e1408f41e783223752016c02d0759074687b8166829b05344d841a596ee26c20d0ce4b1f26225a0cdc135086e269c44641858a26105c2108e4b030901be06b8b0c801300243c287eb00cb137c3ad853f0bfe072a004c1a10b960c3c6d1841700ca01bc027817b09be155c0d280430012066a0d2c0230f12409483c822103e20cac182910108ea0de20d0c553002e172c5c3804f1c96066e00b8daf1b46105c0bd84df13fe26440c2900712b226940cd894b11222924164419b892a46420c2c78920f240940688e4f0f7105ae72581e6829b279c1c3899e8257249c492893111062a8c41183c1078604ac857896882571f143e18b1f023a09842f9814d029608b44aa410593fe0e1c4d240d39b7e27fa03ad1b31349005e172801680e71d74174404385da09d428b4017802e1e14095804300e2156c4358fad00e6331c18e81a50a32105c7e980750cc501ce4358071030a1ee41f287108087010c00b812b0f0a0a3c039408b8e8602d2023c047019901ce04587b900e6146a045c74f034201aa039c421082e07443884043802e3d840958785019a042c15f84f100e6165466385d3063a143c115808b1b1202ec03d875b0086134405a8ed9039642442f186f704a605e416e876303ba0c84493892f001e23ec45388f502d6041406989b2820b19e433b819b10e6230c208856f09ba136c40a408b8f0a03343ac816305d23d2400782b3008e0912039c0170256022a023c37f097612f477940178216005c038855b10d601cc29c8fad008e3ec40c681050696331c18e81a50a32102420b82ad07b22a3c834821d13fe41a46c48adb0d5a43d44a542ad87023d144ac4105a1a2005e00b8073008e0414147ccc7063a150428c841703a33c7c0e84105802e04120f3c37d15da0d8a039c5cb0aa6133c17085170a3a1d1c842842117c1005e0f38511069601cc023810b13fe005c05d8db1039a087200bc54109be10e400b81630daa117a0f3c0730a820b841418275008e042c2a489ff13c2179c0f3407380e605ec01185410b96368c17084171e3e0a3c0f8810b099e172c4ff831312b202ec4fa41f18f12088442481f107450a3e2e58da302f6008c2a084df05b60c1413a884906f237740c38cb0808f04cc02342838f12079213ac2db05da1124221851284b7279c4ee897505ae267a0e8c2e3034a0742120c42d06fe00ac25d88e4843b279c4d882bb0435074617181ab03a100a60068e3501c600a468c81f0840f119415641a185c60b7c0d081468397315c7f08c6c80eb150403a8a8e82ff01ec12d8a551ace430c7fb408b8f0a1edc26f875b0a820b8404581471631022e26f875b0f0a150417082e9011501d60b180748257) (q (ReplayFast.packedGroup 6 0x2ae4326864b13c2028474483eb09d90436085810d002e012c3f58785031e060e3ad90930306299a0c7c53500961fac3c280cd0eb617fc8498a671f72411c0e58a55142212dc3048369117605746628b4f07462122086c01700961fac3c2875b2126299c08681838ee63f92086c04b21260e043f5878514ce17fc3ad80171b1200c44c88a550176130428f8766802f012c3f5878507fa005c64685ff021a299a00bc7850fd6005c1fe40318062042a0b2c5e502c904ce15981470909011e6ee9127050e454a018c047006200240258bff094d011e0188535008e03160aa817e808f012c3ad87850fd6067c2ff909314ce10fc68d8cc10396060c12a82530ee60ec45e48ac31fc900c63b28031008e012c066817f124e13544f984ef1ae900c6023804b0eb603340bf84d5032a04cc5ff878506ce0acc1f68c1b009e3b7415a84e30bc206bc184803101221d444f080c50c8a26dc3b2892f11ea249451384d5124e051445384c50ae215cc45e85e508d21ad4406883d109e043c0e08a56808f05fc0ca8133158a063c025875b019a13543c284ff0a021024027819b1aa23c7c21680470e12124416987b883370ad46f4829a831f1964025878500120d9c1598bb31f76063c6a885e10f56044414d849b1b9d0656025813317fe03340bf859713c1063e32c804b0f0a0d9c1598ea71f76354458687090bc206a479e806d042a051a099c9eb0012065402580cd057e27844db89c7186613542cb864909da249c4978ab9098a3b8445e88f5014213fc099840d11aa204c0c7884b243506564f5804b019a05fc3c287eb1a36060c4d284d512761d920c1c19f0fd61e14066836705661edc662824903463d146a583af0746098a0bfc009138d05ae32386c30eca249455189271f8a22cc509814b967e2862099c7391d8900d626a8ab9006904164e08f7f135902fe54b87ac8137192437e809a806b229c2808035123d026e0ca867880a3249451385db1b3d012e08580090096085c4928aa30136012c4ff80511b6204cc05f831b02961eb205fc04b13c1026e4db89ff017e01464db809b00a2012c09989ff001227844e38105134a386c56d87c505b60bcc2f1846b063e0d740118b0d09462ebc6e3409b80a2012c004809b136d04fe044895e813727fc4e389e1020a269429b8765124a2a8c56d8c850f8a1f0c17b82f30bc6221439089eb13c21d74493892f126223ec42c88230872458c299854f00fe258c2098df7078a031c04d833b06721b240f18d9480a3012c0998789027e39e402887b520f2126c3184051809604cc09f8bb31cf216540048b0d06ba271c02881558a6e2782028c9b709aa1d944938ab909fe24c4411892f11ea2494551888f13fe309c4ff89e11322179c2408050827f012c09989ff001204fc0a689c702aa27844c889eb186624c441189251546249c44789b70df63214028413f8eba1e2402580090dee33340aa8367056604fc24f83a500460bcc0d180730ea200cc32f81da82ab06244e38155011202720aac76513d626444db892f10b2249c4478ab903ba2784044896a829b1e241b387b4829739e4270835d161904fe0258367050504f602782b08273065c26a86490ece0d9449382a5054e23ec55c872f0cf639bc09ac4d50b4243ea06ec0dd060e0d8a025c04b021503d64ff89b7134a27cc6d88c67154a1af206ac9c71322209c4b1404b81aa25640258009021204e409a89ff138e26446d887c3129226dc4d289f30c9e03d426a8d84827325644ff8db118c21f0a09ac04b021203544ac8009045e27fc08fcdb10f86252c593811b837a1d92084c54716221b3421c86590eba1aec66b8ff314221ae40158187011e1c2c5868cc502ba158a070d04d12f607e44f940d593fe03546d880e10f120c2c00489b7138e41344f989910c9e1f0c150894b1292253c5ed88911082243c411823509aa0c04182817481ab1e242a3804b0d9a1be40748423204a41e406a40e18f12151c02583670566035407089ff136e36c44bd89f30d8e086a070c2b306ce1e2400486db045e06bc2718e3911be352c13b910116460a64618802f041a04e4298844501c238d434c40d58d9a10e432c875d011a060c13d40cb85e60c1429440c7878a3e341e1404b8012012c01c810a80c30bcc50f4039807227fa02ec4390f5230ec3d1403993d600e405d80130f4602244d285e3037a366a01cc9b70436192463a8db1134a38442f18a1f065e134c01c404b93fe00243c4804b00ba36c405d806080bb02340098189021626dc4e389910ec6249c44788fb002627ac4bd86fd0c92065c45989130cf639bc02e8348811b10e42a387a3042a1b543008c3b01d227243d49025238609e4767833280c3042c10d89b68097042c4db804b0dee018405f404b936e042c05f83670a8e1e2421c806100961b040098089042a27246ee8e3480c30d9c1598ea709ce0da431680611422287a025c9eb02160024666804b018e032c6db897a809733343ae843913d61924085836705661e240c6830904a604dc5fe802321ee06f424e808d085a0e8c02581de81970d9c159878900123b7416e803301460cbc2f19190818f0d9c15987891dba0b7417a8032817f36c405d821a80530d9c1598789198a0c040d181f10052076c01940a189aa103c2ce40938b4229e2046c305060201ee179837880c3) (ReplayFast.packedGroup 6 0x7403c801f134a0aa400589e1003a477400a89c70a6e366c04485ed019500564c8800b003e477400e8009093201a416d8014803f0074004807913d6192400589e100120d843c4801d13220a8400a89c70a6e1d9449389251546343c0658089002635fc4bd40159322002c4f089eb002a004c0c4801f0dee089a00ac00b13d6002417d806906961ee4064849d0e220a5412980150426082436a81bb1b621052064c34b090d01a64f589e1086a007e2f382a10c9202443b18dcb124e249438f8c53117a2a8c51384d309ba343c064854503222aaa00ec00b003a004c00f89eb0ec625ec4d28043189604d42698050803f0074009800b00121e241b0801f056627ac4bd89e100862fb449689251212326c4f98109138e03440344109802625ec4f58bed125a242464d89f3124a2a8c15987890012125c1c083731f62019c74d4069856600241b0878900d20bcc66680730066275c74d40d189aa165c5e9406789be058c68f401f86160074009800907761e4c08c8763124e223c4f5897b13220624033819704210076005801d013a03440848765124a2a8c8d289e10bc6179c2298db105e60b6c00483df042a1c4c1ae831f003e097a084c00901a20bbc00e807681a30074005809d0eca24bc47a8925144e2a8c493888f1572271c4f080d10bda17ac44789eb1322258c32482a100b622f425c8ef9029503464f5899112c60a840f4805b104e3ad461581490f8208ec38f8d7881971d944928a27154627ac4c889f3097205aa059c23b07c501de00483710f120acc4218483173d01466cd85e300a10076005801d0087258c29e89e0803b007403b834b0a82010a045c08b0f1501de00e800b0eca2494018caa300530f348d2401d801600243c48361003a0bbc26580cf016e0acc22b8b9f198e07441848137001e35741ef80e3017636c46458378803b00741a58028803b002c3b28925154600241b087890a82137c0bd80d1003a0af4812803106362782018ca8f190237742f18c13065900a626f8541030a221a00bc9a5072e125a005c9ff005200243fc836b0016005c0b091c7028a002200bc0170052332c0de400b802e14d40148ccb001223ac3a487f9029a00c40b082fb00ee190c31e84b50db6002a03bc0090b9e1e9c1f040318052002447580170a6a332c3a287f902120db436d811f041e02cc1c0815f17620f9c1498c3a805300c403b80cb005227ac4f9897b138e48744c84029819601dc01880290279051617888708197005c03b80c38a6a00240a281bc80ef00c400487f90b9634f409e80170a6a137c0a8873d0b96144c2048b87006236c46c480bb001201dc0bd8ac105f2030c37b8ccd0ee210ac0db407782a21d242e580091c3e07cc3c5403180ee005c01881570eba004c29a89eb12f6271c4c88649032e0a8421c80cb09aa246447c888d183d055e00487f9037a0bc40b08870806301dc00b85350b96137c5c38513009e1024018801313d625ec4c88649032e2b3433d40318b964344018407780ee005a061c00901860f820a8c5cb00121fe43bb81c30f6501de03b80a1811206f203bc9eb0c9201dc29a80090ff2172c69e89a502a21d143a38513160a102402784c90142226c1338dac8143264415088fb111e028433b41518b9614d400487f90eee1ecc56084df03e501de00487f906e2090c03b81bc802f005c4ff407d938e27cc4d2899112f613541518ade802f002400b807d1b621fe41b584eb1349053600483711f7d04f64d2813593e637444bd407d8212005a025c99113e60a846b9401793fe04f46d88d890176005c00489c713d627cc03e899117e20a84493892d1b4a012c47d888f121e3b8445989090332135426b8bdf1016034c1f5882d05b60c0418281750682462203ec017138e04d401484d500fa269203bc07707c104f600b8009138e27ac09e89910542012c26984d5060a287a025c04b13d504f63248017138e00243fc8371026a135401489a50552312c48c897b11ae09ac03b82ef1e0a04f470f402980121fe40148d3c828b030c200413580120b6c180828080970d94324897b0cea013c02d896302c22aca014c5d100121fe4014814c802f00240d6801700121fe42e58d3d200e137c29f851308122e1c02789eb009602ec4f98767124e23ec44790610143462437b8db48097172c26f853f0a262e1c00487f90062058421d86430882113422f40178b96137c29f8513081200241408e1f0e921bdc0f9878b002d00c62e58312802f004c4f5897b0c9219dc5298bec8013042c0188009094e028400b804b0fd61e140c140a18062002425380a100961fac1b54035957200d470c81568063042c01889b6819320340a840318062012c4c880c9019a05140bf40c9936e27840bf804b019a135405087850fd636ac19a836b0062401c4c88765104e249c55c888f117a04d416480550142012c3c287eb1b560cd4018836b200e26443b28927111e0b1c0b980cd134a0e0c0644151909e286404283fe828b13b402a8765124e24bc47a8925144e0a840a285971572395c26a8c53098a2034408884f10be02148788d9702ca00d2064c883062e03243b2893110460f0c0a88ddf10c50286050810a821b0b145c240c587d60b2c334855c81430434062804b019a05fc018810d132213543b28927054222f412689eb0eca249c26a88bd111e)))) (q (q (ReplayFast.packedGroup 6 0x286551838d16ee1f0c58f81271af901de0d980dc809b27ac03b804d1322005c03789e1014201f603e87648143249c4928aff1546289c71091d31a2a28c468784b90a4501de4f5805d8012264400989fd0f2a25ea026c9eb13fe01dc3b2806f009a017403ec089008501763b285350ec61b0400a805d01d208546408a8f0e2e449c2f18225201501de0378991124e2bfc02680771f0a278203bc92715fe388462e8925144e2a8c48784b91872017438b8e5914c101364f58991002a00d4026801300ed00fe613803e80ef13c43b181f5124e1664160404d801200d4054403f91d2296c52840359a8a01ba00ac10b138e27ac01a801500de264405d8155007d00d64e38015006a002403e4035801201bc00a8991006a1d94493858308a900d604e8537011201da00ac9c70012013401a89ef131a26cc8a38015017644b43b1859f164e47d425440158142004c00a8c19027d02863b18015802a249a01ac04d006a02ec05080cd13221d8c4938aff014a2fec4db40a580121d8c49280cd09aa27dc3238c14814302ec4c88763124e24b44928b2712122a8c0378aff1c4226dc4ff89f3178e191c62391ca809b002402680cd014227bc05290371b1244fc22340a5801227bc066859f095e44fc00489ef099207d2050c0a10176013406684d50ec6012c49340a1809a12bc3c680cd09aa2644037859f07a6246c49b404d814226444f580bb00de01343b1892715fe3ddc7108925144e2a8c4968909187201244f940a193d600d64c880a500de028401a897a81533ed415b40a58eca249c57f801700de167c0eb406f801227f201fc765124e2ae44478aff1c4200fc39b806e80fb27bc53689dd18661154493403f807e1d9203bc03512e901be39a864d0c961c9c062406986aa44b407e84fa802b2bfc00a40618b2a075a026c9f90c8e1d8c49388fb15fe22cc7c38e211eee20b46f18d8a807f249c459803e8093191c6238a5c807f1d844938aff1c4223ec6208f87105a378c50982a71cde043454f403b803e1d8201ac6c9032e2b1c49388fb15fe223c4598e211eee37ac489882d1cde100a014c765003f0b0c4934017860a018200ac0091366116c4f7400b80f20272004c10b0012005c00a8371001629f47d08cc5049e05646c6878508f217443f684af1c0a1d6c2ff8a671d263f9425b877b17921fbc2994017802a00240058fa103d6033400b83a502220dc453e87850eb602942f080290ea2106400f40298e9a1a148ba401f8012002c3c2875b002a07ac06687511e3e10c420382d5097a0dfa00bc0150012002c53e8fa1198e094c127831d01e607ac1b887ed0f0a00ec3ad801718ca3a4c0e585331ce6143c5dc915a802f359c30983a923390056005801f002a002400b850b1b1a05043f68785019a25ec4f089f3138e14dc26a807d15be0e9c1f7401f8016002400b8d8d002a142c2ca81411322033400f89e113e6271c150864f09aa21a4375882112c6140417d804f009a18d200fc0090a1636340a08535013a0bec026843d1a45005e0058991002e004c00487ed0f0a007c257897b13e60a840e28e0514ce0e0438b8a4e803f002c4c880170026033400a89eb12f6278401489c70eb6007a014c5370271007e15089f300121fb43c280cd007e09fc37b89a511ee22645bc8341067e0e041c98395061a23e43ef8e59121a1c5c37840178016264406689eb0542005405d89f30c8e005c00f89c701862ba200bc00b019a26441508015017627ac4f9864713c2005c4e3853715d1005e00584df002d007e00580090fda1e14032800b0012005413f90071b1202ec3b18927117a134c00bc009007e33343f687850eb615040bd81cb0e22359c0548cef08e50056005803b001100363ae8460801727fc006800b00f20022005c029002e00340488015001600244f08991138e14dc3b28927124a24bc4478aa3144e23d468784b90092007c2ca84671c262fac41e885104e625ec17980850e3630fc7ce401f93c2343c04880090776059c01a8b0d17d603ac0a786230bc60bcc00f4049807a269201ac9910542278400483bb0f260c2c1b08167161a056c06b8115009e462405982ca8053005c006801505da0d2c72040178016005c4f089c70b2e135429b85e713221d946cd82a1124e0cc42628c530069005e00b800d002a128402484250ab636c41ed81cf0399005e00589e0801b005400589e112c6010c00689c70eca24945518017132200a403782f3134a01a4229402980120dc4551802909aa165c3c482b317a5005e00589e10eca24945518d0f125e23d45138927121e223c55c89c7002a199472b907f165e12e41798017144601a60288db0802f08ec02d8e5700120eec3c983e3145e38645f585070e6a135c41c883d103222ac4888811119e0d640b78e7700321c1c379400d802a003403487490f1205344d2897b1ba2080a006c00b002a27844b180091c4a24945518017092e1e241b0838100ee0bb41a587b9003e2c3438485e301ae0ef46d987c1065a225c70086590e2e1d0c00682d906521afa03bc78912c638944928aa30636179c26f86590eba1f041238f110e2e4094100841f0d9e29cc120406f85b600241b88bb300ee0acc1e8832d1c72035c5568b0d08ce059a034c37700120dc410387b8803f00241b082db06c601bc764401d907a37542f940158012) (q (ReplayFast.packedGroup 6 0x18e08589ff00d2000c037899113e626dc4e3806301ce12fc59384f30ec901a60a0800301c22642031c003209a08e44db40038006042a02dc4af0e8e29ba001c00300dd01363ae87a3087218045b640298a9619643ae80688007000c026899100c600a402d89628053000c02686590eba00a40b0854b00d32b0c3668b1108721c6c37c847b1946108c08680f30ac5018e00180170051016e00884a1138d00a603780030052264402d804d019a128404e8765124e249457f8a2700861b3432c8759162210e439586bb1ace018a021ccf50085018e0dd86f70d72176c7ce405b8052000c02680458d9a1d6438e8b110872153c5db87291ace2a72014c9910006013402d80290eca128404e4029924a2a8c02d8003009a19640148dc70eba03ac4ff84a10d9a2c4421c87170d761f0c3e0827d0702178c08c846103aa3edc0228cd300c61c4c3a382f3066604e2031c12d011d016e001804d13fe016c3b289e109421c6c03182f280b7000c02689251546249c57f84a116221c6c38b82f308f61f0437b85e700873d644e040299322000c02689ff00521d9425081348053000c02689251546289c1508659150a2c4410a81bb0e2e284417587c100fe11ba001c00300dd004626a8136800727cc4c880030d7a24b4484892712f601a4021802912c627cc4c880030d7a24945138aa3125a24244bd86c7124e000400881e1054207140df8f9d00fe020c0408ad713fe2a2c6108a1b107a1cd446391ac8087271c05c80cd012d00a604889f31322000c35e8925144e2a8c4968909124e223c4bd86c700d200442a582a1038a03645158c371f3a01fc0928029138e02e4066830513fe14c46108b57085620cc50c86a710a628c439a8d810b62306a014cad701a5000e0ee806913e6004430b83bb008605044e389910eca249c05c80cd13fe2bfc4b180010cca0a840148765124e223c59789251546289c61c8c2105422bfc7bb805b125e2164496890901ee2d8c39184ab00061cd426c84d70d56071c40440038eca249c57f8f7700b62ae460e8503117a16c40018d3681ef20cc41e88671056054c7554043802200040a08042812f3f6c4ff4069932201a40a18011012e27fc072c7f3074e1e3468b409793e601a435e892d1212074a034c0110002010401d804385f6058436d80e504b900ee02081bc802301bc4f08991007600441dd89f312f6258c02186c70d7a0a840e28a2b03de03644968925125e2c9c034881f1212289c47a82eb0106025c27b883507920e8204bc1c5144e0bac0408083154628ac3638b57073a286c41c828d0f7e025c07b403b93c204740668991000205143b289270172044a014c3530f3208f4568401180de27841dd802913220244008800113e625ec0a186bd0d8e0a840e28a2b125a249449780691212289c47a82eb00fe04943c680cd0b3202443ad812f0076271c26f854515e214b421585e31ace1aa4311862104b212940a7412f8a6a14dc4e384df15e21094788812e802327fc4c889f312f61af436382a1038a28ac496892501b20e7c1ce881f12122a8c5ab883d051a20ac00881ec828727cc4d2897b0d8e07ba014c02900dd05060208000805327840a180cd132200040488145005205020a2c5370227044c4e3414380de04764c889e113fe04740008537028301044e3413f95fe387474b8048827b16644e04139820e266c4aa84d5183904de2cf8c1c82471bdc0fa407d80fa2864244847f10ba048a05ccab901723b5a090c1c9105a168c3cb405185e60142031c121013a2c4423d87170dee018a08ec11d0ec904d604e82150e3904a67ed8950823b249c4928aff154634545d282850239049e7618fa6823b20b46878b44801300241da40a78012029a04cc0090131045600484fc82230024470410d801248d2084c0090b05041e00491be81fb00240c040f980124612079c009176903be004814281d7002408340db8012036a074c0091395037600489f681a300244f240cb80122812064c00913dd031e004870c818b00244d44001800227aa00ac00913de33d44ee4001809a27cc03786c30ec6249c0008991019a00542788aff1a8a33d41604001809a27cc0048001009a26444fe89ff01761d8c4928aa3125a24244938aff13c2388468a804901761d8c4928aa30bda36ca052c7030b5a07d2025c5af03ad00060268015014a03344c880c50d8600043b1892711f62bfc447806f18ba38844db8a210e0620c429f82cf03ce012a000c015009a02944c880c50d861fcc037875b0bfe28345c9800113490316004861709e203144fb40a5809a0054052899109e2185c062c0bb0795009e3618763124a2a8c49689091f32249c5e3864711f62bfc06189311046009c08e83911eca0eac06340278d86191c6238f990092009c1a8888b01f244b2061c7050f3208ec33c40b38d861d8c4928aa3125a242449380a9068e325a054caff068a1b0c3238c4714ba0e5c77640a5801201344fb86470d8628144ca86170ec624b4492890915463e6400489f7140a1d8c4928aa3125a242462389271caa372c3e18129107a17cc1508ce91bad01f63b18925154603bc416805d86a2325a026c009009a033402e89ef014a27742cc8d4503ae24f45938e25027e062202ec04d019a01bc02e80a513c2351467a893d164e01f2052c04d1dea0052026c04d13fd) (ReplayFast.packedGroup 6 0x406684d50bfe151c66c864f15be24644bd88d70d162cda010c0110016033405d80210ec6249c57f88c10771008603c80bb0022002c06689eb13e626944e381bd0c8e13548094011800200842128081008200444f989a5136e34fc35e8c7d124e165457f8c791ed61bdc10540218016004405d8763124a289c04089a5024e26da008c0870096002c04080870fe600040328011004202f2043c0bb0ec602042a980bb125a242400587f313d627cc3ad85ff18ee31ac80b842b07aa1f8a041c7631602336a040c06f0102002c041809d0eca249c06689a513e63f644e340838106278201bc041006e0042041c0830116021c493408b80961d8a043c0010016033457f8cf50dee064c2054083801602ec3b1892713c22bfc066859903ad020604080790106000411780fc8107020403c800b01a20314066808b00020aac07e408180f2021c040800b019a025404186bd124e249457f8a27091e101204ac001084a01c42ad8e2b0a3a01ac1058b4f0569023e26a829c810f020400580cd0a1a249c57f8079077216644f040818002002c0668087055608bc05d89a50ec6249c57f83b90b3e0202045c0e909aa14dc04c40858b3e3b2c60c4083801603344ef89c51d4a029a040c9ad046e270203cc007000101a66a2876303ea249c2cc8aff136213a44cf4059924e2bfc021405586f6277a005c9ff13e6000402a800b12b203d45578d3f045e047a025c6c1009501564ff8001134a002c6e686c10096001c08d89251546289c5118dad0d3e27ca029c09f12f5012e0008291159608ca024c079000100f60108011800210946d78011046500de0008daf093e102a008c2230b2a048a005c9eb006e002c00889f9135626f4361833d07f1004601b800b12b200444d2803d136a271405d8068807b00dc4d286c30ec6249c496892515fe24245518a27068a00f409f804a801700440058617009227a44f889a11386014c49389251546289c01e804a80a700043b2853b00f2257a025c39705522a8c513804b1a8501260058617002202040058617002201244d189c500b21d94493892515722bfc02a834500a60b0a02cc001138a14ec03c896080ab268c1cb82a91546289c057804b9d0e2c7c041404980161b0c3b18927178e012430b86c30ec6249c5e380588093000c47d86470d862bfc06183bb0022266c6a281f50f3216cc74f401d80063b6c08b8ed680170004008800b0eca2494551801d13d227c438c91a8803b1d944938aff002242a43b2892f11ea24945138aa3124e2bfc008801d1346277c4e2804b068a16a470e8d0f014a2fac1548054803b1d944928a27154624b4484892715fe23ec00886470d8645540618c47003a012409f8cfd0552020e75d85f2810327e404089cc80d30cf43b18c7d124e24944988f650b622bfc5518823068a35c46338b8306de0f0202cc0b31a8a01a2029c53b09aa167c76b83b300a60162040c9ab1a8a191c3618763124e23ec7c381f50b3e01a63618763124e23ec3238aff018624940fa879920c20d1c056840d105a113c157404b8eca24bc47a89251546249c57f8ab912621b0c4d189df138a0d1465685a91c3a3a5c5f591d3146220b433886730cce286416684ff0f861ce46f1826504d220da00ec763124e2bfc083892a8023004402580dd0196032432386c3018a185c3b18927125a24944848aa3144e0e6462382a91a8636b475d88bd038e0072025c0bb09be004429f804b13f201a44f8404b8ec6249c4928a271546137c008853f0102012c4f9803d95160aa46d6803d037e131a040c9a313421b0c034c763124e2bfc03480610a2501a63618763124e23ec2048d4520c1012e00889a50176137c29f82fd0a2610243b18927124a23ec5518d4d09be14fc17e851308124602008c0370022012c4ff90690a1a249c4928a27154624b4484806913d22da44bb406995fe0d1403489df015e029470e8e9705523a1c2f58a3280d32bfc1a2813f16d225d2025d0691542143201bc0dd0196032407c8b64802300444d2833d00d200dc025406980020aac04086c300d227e2040c9dd0abe257a034c33d13be2584231887a8097000419e83bb12b21d8c63e89270b2a2bfc8688f6b091604aa008c04b002201a405d8763124a2a8c04089f11c7e2772040c763124e24945518aff00923e144f340498166277c2f380ae802300044da89b3137a004436190d1055216540248347225901a6000808b00c70d7c54940559d0e28ca024c763124e2bfc1a28925144e2a8c49689091d760122025c9a31356267c4d086470d861d8c493892d124a23ec57f89091546030c6238d0f0096297201bc763225a249c49689250b3216944848aa313be279c05489dc802326d44d98999137a26c44ab86c3078e249c496892515fe24245518345027d000e15f800182162644037805500d20d34000801100060a844ff804501a9000e3de8069069a000c000866500221a6c8268239054212fc0be8891113a2c9c0bb819d17ae00dc3b288b5012a028202ac00109420046085806f13e601a4040806313220d3406689c717f6167c00882a1127a44b419283e9113a015432886530d3a20341738f9d109e0e2c042408180de00044f980810d8e01044bd408180c626441508069069a00040668763225a2b2466489270b32013c0c68aff064e2782034c003136d))) (q (ReplayFast.packedGroup 6 0x249c07b88fb15fe14fc33c8014803702fc0784003800601ba00cc1710179000e0018079000e022c2a5801b003e1d7432c80190d821c6c58886f9008a209421c871d00520fec6ac87d9084603bc7f9815d01e61cb200fc01b003203d40294019800e000c00d801900ca01e40fa87630b2a249c57f8799066a23042a5808b019a06cc18282f3003e00e41b180ef0c7a124c06b80e7004602c404280968033006c37b847b005e014c00380030036019403c86f7003e00bc460912d066a152c04580190f1a1d6c2ff887d020611440ec874b01ba020407d818b00da1f3a00cc00700f2000c00d86f7003e01944e380070006006c032801913fd00be07a801a803f152c04580cd03660c14077801f05fe0c0c05480e7010a09bc05783b7014603b411085310d2e0fdc069401f85e60c140d9854b011600e41b180770c7a18e406b848d096202a40738023005e02c4042821f0172095a00dc01f003600d4028808900ad0146460805080af006c00f8035118202ec0fa4047946202f4087816c8037000c18282f3143e00d405d81f50006033400f89c7017601e407782f3060a001c0d9854b011616542d9803900ee18f431c815d091a12c40548023005e087c19590e104e21d8c49389251546011c2c580590035011e03a807f10e9007e0018007011601c4070830f0b2a00d402840038006015c00f807901b6001c02d89ff008e010c49e8937164e2a8c4f08c330209011e00180470dee11ea02dc75d0f1a2d2c10c8a550e56359c3f040578006001c04581b308ee011e0018035008e022402840478212007e04a80690026015c3b1400d811606cc1768750800702440238003138e007c4f0400380f203344ff8b9700f203344ff800d008e2784030805b188a14dc61985a9124e2494498833115722a8c5138823163e000a006c0f50019011e04a800d801a271c4f085a90a6e04c2001c091071a1f0c00183be801b00d4006401f986614dc00f4001808e000207ec133000100ce019800081f70a6c000407380e6000202fc4e30001000e001805e81f3107400040f785a2000207ac22f000103c60da8000816f02dc00040ed82020002074c3730001039e469800081c30d0c00040dd8bc20002067c0cf00010366565800081ab2b9c000400f801e0002069c1db000103460b480008197173400040c983f60002063c1b9000103163c58000817f132c00040bd800646d205cd16d000102d60018e9e81672ab400040af879e0002056c179000102ae0018efe81533cec00040a79aba0002052ccdf000102866268000813f31a4000409b90860002038c071000101b6036800081332894000409785c60002047c2df0001022e1598000810f0d6c000408583620002040c1a9000101fe0d5800080fb06bc000407b85de000203ac2f5000101a6000807904950036000807100f2001c159800d061e165406040658002152c03890c909be0e6c213917c80c30e34622405b92e21b1c4e240198ec62494551892715fe01e47ac8edb047e006461383190ec6249c57f8f79124a2a8c6138f591db608fc26a859f1572229c003830b071e1abc545807c8033000c4938aff1eb23b6c11f84d50b3e2ae44928aa3114e2c9c003830b136a016c0768c21151600642f88a19115a0d5a02dc003047e001c18589ad136a3a7c26a8c21151603b407d80f10be214142b98297143101664f88aff11f635146a6844f0c92026c2628ee11cdd015e4938aff000201c4030830e809300fc0904039860a01ea015cbcb03ad007655c8aff0039008602c8760802326b429d8956801b015c0004007800e01ba005c6f7011d00262cf813c800f0004005800d00121d6406686cd094219640038439008a1aec0dc81bb0eca249c4928aff144e46842cf81111976266a004c001001600343668659000e1d7421c8b111fe612dc01584c305163c7c0088009048e35445078f39028e153c39980ab08b90046005800d000e1964366875d08723fcc58884c30e2e0bcc4ff8a3d017d0036005800d002200e40108012807300446a2800d019a00c646081f4804302240de806480230034066800700163bd4259801300d100360038011001a00e437689ff006224da006c00d13fd00466a2800b002e27fc0068011138e02440448cad04b50036003800b19022a3c2f1807f2322252c44e8d9f1349001e024800b001a000400381b908961b3425086590eb2033421c8b1108c21aec14486f707e20082024c00b001a01240008007037a03346a2805b0041019621c80cd0daa283c6a28a6f00410126000800b000e01240098763124e2bfc00085410a9201841704049801a12cc005400d8002012437b800b00ca031c086844b000e06f468e8335001a019e23880008093002c0248065037a1d944938ab915fe019c4e384d50b3e14940eb406780020194024800b00221964366844b0d2606a40064011801606f400b801080cb002c2508d4500ca002400084a10eba150405a84df00ce221c28c8595093607d43c5801280cb002c2508d4500920004250875d0a8202d42a4806305c21e2c2ca8051802607d2010c0590ec900463b2892715fe002c0eb8d45022a041c0218050801701bc00580cd0022019401089a5136e271c042896280430004010822f00ca27cc4d28075145225ea032c00b01020044010807913e626944e381bd0552) (q (ReplayFast.packedGroup 5 0x1d8c4938ab915fe1b8c19a805f009e38e405083af14aa29c40c3809d1dae271a008c0090006001c006878d000a022c7e984df01f2036428d805f0b2a1a82004c007001a0394003800d00220eec0668003061602740108009138e258c37f912d09aa0ae40554011800a001c00680cd01ca00da006c06f001a00444ff801900ba1d8c4928aa3124e2bfc01f812103923bc200cc019138d0036002800d002b001c04581b308ed004600684a1000900364ff8763124a2a8c4938aff000a001c185867f070241341dd80a5003a004400a89c71db63d6400686ff015500560028763124a2a8c33f904d0702007418d89e1007a005200ec0070366000c04380a501d2026413680d7003a078471c80670166037c1818023064600e200ec0eb229d006600181bd0039005626f853f0ca900464968909000625a40948960801b135429d8092800b01bc00280cd001a0062002c003001a06f43b0892715fe075c4608003001a06f43b0892715fe336c19a8005000e06cc07e800d0776271c001800d037a1d844938aff03ae336c07f88fb000e0c2c2d880b504763d6c4f5400583ba000c00681bd0ec2249c57f81d71182000c008800d037a1d844938aff03ae336c47d890f002e0012006c00d1a8a004400181f50b2a166418989e0801b0044000c2ed000e06cc001875d00e6003454780630cbe02a4000400581fe351408a8a6d1eb6192411d8b6b105a02f4465800502de1162008c015019a0044003808b1a8a3624041850d01820cd4493859f11f6271c01380ad031a19e44f540278022001c00a80cd1a8a03042cc80e513c100560088007061635146c489eb0106030428680ff124e249447d8aff121e2a8c061867716d602d441688cb13fe36c46d9803f08fa2982008c0150022033400ccd45006100466c48d45005e00540ee876303ea249c49288fb15722bfc55187990052004401a80ff089e1c9c0618bfd0032284a008c0350006004429d896912be009c4b04035935a27344e18027138900763b0892715fe167c00e8796805f0eec00a89c71b123514003830b0ec607d449385b30b6223ec57f890f0f3202d4061823113d227c487c902a803b13542cf800706161d843b48c71124e08fc244801c805327a410289f0802b35140ee8007002a00a4001800701161e347e986450eb6033426f876303ea249c49285950b32168c2d288fb15fe243c5138799005e17fc29f80cb1cd23ee459d402f936201544ee834f0cf20f5c02340298eb6022c3c68fd3019a01ec05b80a701aa198c21780e2802b00543b189251546007e2c589fe802b36246a28007011602dc06280cf031a018c0fa87630b2a) (ReplayFast.packedGroup 4 0x85806f0012001436080030002031c32c80070eca249c55c8aff001a167c0058796800f001c4e3400d800200540044007802200060008013000900060048003000e00043c6800d00fa032404f8011093a02a4057810d0065003600080cd0006003c0de800d138d003e00084b3001100060008011000e01f400480c9013e12740578003018e1d944938aff01521bdc08680330366013402140018012000c00081bd138e003c015801d0b52005c4f0400f8002271c00181bd000e01ec3b2892715fe075c2cf80188003003c0008009000a1b0400180070116137c2a08549151e320421c845f1bba04ec3a287cd011a00b2007c00500121b04003808b010e02fc05b807b019e0314053801b00d60344012800f01d610cc12290db08da07f41ba401d9a8a000c0de87650056347449389250b3e04442d2834f15fe2a8c02489cc803306cc00380870006022c04d808f1c723032000c001001301bc00480530009002600c80cd0012001c045807d0042271c00e84d50b3e32ac49e8edb066a007a010c0410011007e7a580968033006400e8cab1296007a00ec00500a60024001803a803300140048007014a014a008c04b000900362cf802a801302ec002c06f000e00343c680cd000a000c04580090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457713 : (runProg 6 (evenMask 217) (s2457713,get4 s2457713 0) p2457713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h53 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2457713 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3313,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z991,Z4165,Z991,Z991⟩,(R u65 Z1681 65),(R u107 Z2415 107)⟩,⟨⟨(R u27 Z477 27),Z3521,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u6 Z1918 6),Z2570⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R Z2140 u58 58),(R u53 Z2762 53)⟩,⟨⟨(R u65 Z828 65),Z4047,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2311,Z3103⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3337,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1035,(R u100 Z1730 100),(R Z2456 u64 64)⟩,⟨⟨Z555,Z3578,Z555,Z555⟩,(R u57 (R u27 Z1220 27) 57),Z1952,Z2607⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1460,(R u107 Z2207 107),(R u53 Z2821 53)⟩,⟨⟨Z873,Z4083,Z873,Z873⟩,Z1558,Z2336,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1079,(R u100 Z1826 100),Z2486⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,Z1274,(R u71 Z2003 71),Z2647⟩,⟨⟨Z739,Z3878,Z739,Z739⟩,Z1487,(R u107 (R u100 Z2251 100) 107),(R u121 Z2937 121)⟩,⟨⟨(R u27 Z903 27),Z4115,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1609 u28 28) u64 64),Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3446,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1120 7),Z1852,(R u121 Z2529 121)⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u121 Z2096 121),(R u53 Z2703 53)⟩,⟨⟨Z784,Z4026,Z784,Z784⟩,Z1511,(R u100 Z2267 100),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z955,(R (R Z4143 u56 56) u120 120),Z955,Z955⟩,Z1634,Z2381,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3317,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,Z1693,(R u107 Z2420 107)⟩,⟨⟨(R u107 Z504 107),Z3548,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1174,(R u6 Z1924 6),Z2579⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u91 91),Z2148,Z2796⟩,⟨⟨(R u65 Z837 65),Z4054,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1539 27),Z2323,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3352,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1055 u69 69) u117 117),(R Z1744 u66 66),(R Z2461 u64 64)⟩,⟨⟨Z560,Z3593,Z560,Z560⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1974 7),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1475,(R u107 Z2217 107),Z2849⟩,⟨⟨Z880,Z4088,Z880,Z880⟩,Z1569,Z2341,Z3194⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3415,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1093 70),(R u100 Z1833 100),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,(R (R Z1292 u28 28) u58 58),(R (R (R Z2034 u8 8) u36 36) u56 56),Z2662⟩,⟨⟨Z752,Z3882,Z752,Z752⟩,Z1492,(R u107 Z2255 107),(R u121 Z2941 121)⟩,⟨⟨(R u27 Z916 27),Z4120,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1614,Z2366,Z3240⟩⟩,⟨⟨⟨Z454,Z3479,Z454,Z454⟩,(R u7 Z1129 7),(R u53 Z1869 53),Z2545⟩,⟨⟨(R Z632 u69 69),Z3749,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u121 (R u107 Z2104 107) 121),(R u53 Z2712 53)⟩,⟨⟨(R Z790 u72 72),Z4031,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1516,Z2280,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z973 u28 28),Z4147,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1638,Z2386,Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3321,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1002,(R (R Z1715 u2 2) u36 36),(R u107 Z2425 107)⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,Z1191,(R u70 Z1940 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3810,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,Z2161,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z854,(R (R Z4059 u56 56) u120 120),Z854,Z854⟩,Z1544,Z2327,(R Z3155 u117 117)⟩⟩,⟨⟨⟨Z368,Z3375,Z368,Z368⟩,(R u6 Z1065 6),(R u107 (R u100 Z1774 100) 107),Z2467⟩,⟨⟨Z565,Z3611,Z565,Z565⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2627⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1479,(R u107 Z2221 107),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨Z889,Z4094,Z889,Z889⟩,(R Z1581 u91 91),Z2346,Z3204⟩⟩,⟨⟨⟨Z424,Z3425,Z424,Z424⟩,(R u70 Z1100 70),(R u100 Z1841 100),(R u57 Z2502 57)⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,Z1298,(R (R Z2061 u72 72) u120 120),(R u100 Z2681 100)⟩,⟨⟨(R Z761 u8 8),Z4015,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1497,(R u107 Z2259 107),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z931,Z4133,Z931,Z931⟩,Z1620,Z2371,Z3245⟩⟩,⟨⟨⟨Z463,Z3491,Z463,Z463⟩,(R u71 Z1144 71),Z1883,Z2553⟩,⟨⟨(R u6 Z641 6),Z3759,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1413,Z2117,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u1 Z800 1),Z4037,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1520,(R Z2299 u61 61),Z3095⟩,⟨⟨Z978,Z4152,Z978,Z978⟩,(R u1 Z1649 1),Z2398,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u53 Z1022 53),(R u100 Z1722 100),Z2436⟩,⟨⟨(R Z550 u28 28),Z3572,(R Z550 u28 28),(R Z550 u28 28)⟩,(R (R Z1213 u72 72) u120 120),(R u70 Z1947 70),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3833,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1452 u61 61),(R Z2167 u122 122),(R u53 Z2817 53)⟩,⟨⟨Z863,Z4077,Z863,Z863⟩,Z1549,Z2332,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3382,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1073 6),(R u107 (R u100 Z1780 100) 107),Z2482⟩,⟨⟨Z570,Z3616,Z570,Z570⟩,(R u121 Z1260 121),(R u71 Z1997 71),Z2643⟩,⟨⟨(R u71 Z729 71),Z3874,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2236,(R u57 Z2928 57)⟩,⟨⟨(R Z897 u66 66),Z4099,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1586 u91 91),Z2357,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z434,Z3437,Z434,Z434⟩,Z1110,(R u100 Z1848 100),(R u121 Z2516 121)⟩,⟨⟨Z618,Z3708,Z618,Z618⟩,Z1309,(R u57 Z2074 57),Z2688⟩,⟨⟨Z775,Z4021,Z775,Z775⟩,Z1505,(R u100 Z2263 100),(R u121 Z3036 121)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4138,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1627,Z2377,Z3255⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3509,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u71 Z1152 71),Z1905,(R Z2563 u58 58)⟩,⟨⟨(R u6 Z648 6),Z3775,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,Z2126,(R u53 Z2758 53)⟩,⟨⟨(R u1 Z808 1),Z4042,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1526,Z2305,(R Z3099 u122 122)⟩,⟨⟨Z984,Z4157,Z984,Z984⟩,(R u65 Z1673 65),Z2411,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3314 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z992,Z4166,Z992,Z992⟩,(R u65 Z1682 65),Z2416⟩,⟨⟨(R u27 Z480 27),Z3534,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,(R u6 Z1920 6),Z2571⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1422 u91 91),(R Z2141 u58 58),Z2770⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1535 27),Z2315,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3339,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1041,(R u100 Z1731 100),(R Z2458 u64 64)⟩,⟨⟨Z556,Z3579,Z556,Z556⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1462,(R u107 Z2213 107),Z2823⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1562,Z2337,Z3186⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1086 70),(R u100 Z1828 100),Z2487⟩,⟨⟨Z579,Z3639,Z579,Z579⟩,Z1275,(R u71 Z2004 71),Z2649⟩,⟨⟨Z745,Z3879,Z745,Z745⟩,Z1488,(R u107 Z2252 107),(R u121 Z2938 121)⟩,⟨⟨Z905,Z4116,Z905,Z905⟩,(R (R Z1610 u28 28) u64 64),Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z450,Z3469,Z450,Z450⟩,(R u7 Z1122 7),Z1854,(R Z2537 u117 117)⟩,⟨⟨(R Z628 u69 69),Z3737,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u121 Z2098 121),(R u53 Z2704 53)⟩,⟨⟨(R Z786 u72 72),(R (R Z4028 u56 56) u120 120),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1512,Z2268,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z963,Z4144,Z963,Z963⟩,Z1635,Z2382,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3318,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1698,(R u107 Z2421 107)⟩,⟨⟨(R u107 Z507 107),Z3550,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1186 u8 8) u56 56),(R u6 Z1925 6),Z2580⟩,⟨⟨(R u70 Z673 70),Z3791,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2150,Z2797⟩,⟨⟨Z840,Z4055,Z840,Z840⟩,(R u27 Z1540 27),Z2324,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3353,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1057,Z1746,Z2463⟩,⟨⟨Z561,Z3598,Z561,Z561⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1976 7),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1476,(R u107 Z2218 107),Z2850⟩,⟨⟨Z882,Z4089,Z882,Z882⟩,Z1570,Z2342,Z3198⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3417,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u70 Z1095 70),(R u100 Z1835 100),(R u57 Z2496 57)⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,(R (R Z1293 u28 28) u58 58),(R u100 Z2038 100),Z2675⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,Z1493,(R u107 Z2256 107),(R u121 Z2942 121)⟩,⟨⟨(R Z921 u3 3),Z4121,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1616,Z2367,Z3242⟩⟩,⟨⟨⟨Z457,Z3483,Z457,Z457⟩,(R u7 Z1130 7),(R Z1874 u5 5),Z2547⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 (R u107 Z2106 107) 121),(R u53 Z2713 53)⟩,⟨⟨Z792,Z4032,Z792,Z792⟩,Z1517,Z2283,Z3083⟩,⟨⟨(R Z975 u28 28),(R (R Z4149 u56 56) u120 120),(R Z975 u28 28),(R Z975 u28 28)⟩,Z1639,Z2390,Z3293⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3323,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1003,(R (R Z1716 u2 2) u36 36),(R u107 Z2427 107)⟩,⟨⟨Z528,Z3568,Z528,Z528⟩,Z1194,(R u70 Z1941 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3823,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1449,(R Z2164 u122 122),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z856,Z4060,Z856,Z856⟩,(R u27 Z1545 27),Z2328,Z3158⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3376,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1067 6),(R u100 Z1775 100),Z2469⟩,⟨⟨Z566,Z3613,Z566,Z566⟩,(R u121 Z1249 121),(R u71 Z1991 71),Z2629⟩,⟨⟨(R u71 Z723 71),Z3866,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1480,(R u107 Z2222 107),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R Z892 u66 66),Z4095,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1582 u91 91),Z2348,(R Z3205 u122 122)⟩⟩,⟨⟨⟨Z425,Z3427,Z425,Z425⟩,(R u70 Z1102 70),(R u100 Z1842 100),(R u57 Z2503 57)⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,Z1300,Z2064,Z2682⟩,⟨⟨(R Z763 u8 8),Z4016,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1499,(R u100 Z2260 100),(R u121 Z3026 121)⟩,⟨⟨Z937,Z4134,Z937,Z937⟩,Z1622,Z2372,Z3246⟩⟩,⟨⟨⟨Z466,Z3495,Z466,Z466⟩,(R u71 Z1146 71),Z1889,Z2554⟩,⟨⟨(R u6 Z642 6),Z3760,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1414,Z2121,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u1 Z802 1),Z4039,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1522,(R Z2301 u61 61),Z3096⟩,⟨⟨Z980,(R (R Z4154 u56 56) u120 120),Z980,Z980⟩,(R u1 Z1650 1),(R Z2404 u43 43),Z3300⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3331,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1025 u5 5),Z1724,Z2439⟩,⟨⟨(R Z552 u28 28),Z3574,(R Z552 u28 28),(R Z552 u28 28)⟩,(R (R Z1214 u72 72) u120 120),(R u70 Z1949 70),Z2594⟩,⟨⟨(R u7 Z694 7),Z3835,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R Z2168 u122 122),(R u53 Z2818 53)⟩,⟨⟨(R Z866 u2 2),Z4079,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1550,Z2333,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),Z1784,Z2483⟩,⟨⟨Z575,Z3619,Z575,Z575⟩,(R u121 Z1261 121),(R u71 Z1999 71),Z2644⟩,⟨⟨(R u71 Z730 71),Z3875,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2239,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,Z1587,Z2358,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z437,Z3441,Z437,Z437⟩,(R u7 Z1113 7),(R u100 Z1849 100),(R u121 Z2522 121)⟩,⟨⟨Z619,Z3710,Z619,Z619⟩,Z1312,(R u57 Z2081 57),(R u100 Z2689 100)⟩,⟨⟨Z777,Z4023,Z777,Z777⟩,Z1508,(R u100 Z2264 100),(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4139,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1628,Z2378,Z3256⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3512,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3776,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,Z2130,(R u53 Z2759 53)⟩,⟨⟨Z814,(R (R Z4044 u56 56) u120 120),Z814,Z814⟩,Z1528,Z2306,(R Z3100 u122 122)⟩,⟨⟨Z985,(R (R Z4162 u56 56) u120 120),Z985,Z985⟩,(R u65 Z1675 65),Z2412,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3315 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z993,Z4167,Z993,Z993⟩,(R u65 Z1684 65),Z2418⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3545,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1164,(R u6 Z1921 6),Z2574⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1423 u91 91),(R Z2142 u58 58),Z2771⟩,⟨⟨(R u65 Z832 65),Z4050,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2316,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3341,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1733 100),(R Z2459 u64 64)⟩,⟨⟨Z558,Z3589,Z558,Z558⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1466,(R u107 Z2214 107),Z2824⟩,⟨⟨Z876,(R (R Z4086 u56 56) u120 120),Z876,Z876⟩,Z1563,Z2339,Z3187⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3412,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),(R u100 Z1829 100),Z2488⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,Z1277,Z2005,Z2651⟩,⟨⟨Z749,Z3880,Z749,Z749⟩,Z1490,(R u107 Z2253 107),(R u121 Z2939 121)⟩,⟨⟨(R u27 Z907 27),Z4117,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1612 u28 28) u64 64),Z2363,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z451,Z3470,Z451,Z451⟩,(R u7 Z1126 7),(R u53 Z1860 53),Z2541⟩,⟨⟨(R Z630 u69 69),Z3739,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),(R u121 Z2100 121),(R u53 Z2706 53)⟩,⟨⟨(R Z787 u72 72),Z4029,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1513,(R u100 Z2269 100),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z964,Z4145,Z964,Z964⟩,Z1636,Z2384,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3319,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1701,Z2422⟩,⟨⟨(R u107 Z513 107),Z3563,(R u107 Z513 107),(R u107 Z513 107)⟩,(R (R Z1187 u8 8) u56 56),(R u70 Z1935 70),Z2583⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2154,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z845,Z4056,Z845,Z845⟩,(R u27 Z1541 27),Z2325,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3372,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1060 6),(R (R (R Z1768 u3 3) u36 36) u43 43),Z2464⟩,⟨⟨Z563,Z3599,Z563,Z563⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1977 7),Z2625⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1477,(R u107 Z2219 107),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨Z884,Z4091,Z884,Z884⟩,Z1575,Z2343,Z3199⟩⟩,⟨⟨⟨Z417,Z3422,Z417,Z417⟩,(R u70 Z1097 70),(R u100 Z1837 100),(R u57 Z2497 57)⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1294 u58 58),(R u100 Z2042 100),(R u100 Z2676 100)⟩,⟨⟨Z758,Z3885,Z758,Z758⟩,Z1494,(R u107 (R u100 Z2257 100) 107),(R u121 Z2943 121)⟩,⟨⟨Z925,Z4122,Z925,Z925⟩,Z1617,Z2368,Z3243⟩⟩,⟨⟨⟨Z459,Z3486,Z459,Z459⟩,(R u71 Z1139 71),Z1879,Z2548⟩,⟨⟨(R u6 Z635 6),Z3757,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 Z2107 121),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u1 Z795 1),Z4034,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1518,Z2289,Z3085⟩,⟨⟨(R Z976 u28 28),Z4150,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u1 Z1644 1),Z2392,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3325,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1004,(R u100 Z1720 100),Z2432⟩,⟨⟨Z531,Z3569,Z531,Z531⟩,Z1200,(R u70 Z1944 70),(R Z2591 u122 122)⟩,⟨⟨Z682,Z3824,Z682,Z682⟩,(R Z1450 u61 61),Z2165,(R Z2804 u117 117)⟩,⟨⟨Z858,Z4061,Z858,Z858⟩,(R u27 Z1546 27),Z2329,Z3178⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3378,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1069 6),(R u107 (R u100 Z1777 100) 107),Z2473⟩,⟨⟨Z567,Z3614,Z567,Z567⟩,(R u121 Z1251 121),(R u71 Z1993 71),Z2641⟩,⟨⟨(R u71 Z726 71),Z3868,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2223,(R u57 Z2926 57)⟩,⟨⟨(R Z894 u66 66),Z4096,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1583 u91 91),Z2351,(R Z3206 u122 122)⟩⟩,⟨⟨⟨Z431,Z3433,Z431,Z431⟩,(R u70 Z1103 70),(R u100 Z1846 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z612,Z3691,Z612,Z612⟩,Z1306,(R u57 Z2070 57),(R u100 Z2683 100)⟩,⟨⟨Z771,Z4018,Z771,Z771⟩,Z1500,Z2261,(R u121 Z3027 121)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4136 u56 56) u120 120),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1623,Z2374,Z3247⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3498,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1148 71),(R (R Z1901 u69 69) u117 117),Z2557⟩,⟨⟨(R u6 Z644 6),Z3762,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2122,(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u1 Z804 1),Z4040,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1523,(R Z2302 u61 61),Z3097⟩,⟨⟨Z981,Z4155,Z981,Z981⟩,(R u1 Z1659 1),(R u107 Z2409 107),Z3302⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3333,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1031,Z1725,Z2442⟩,⟨⟨(R Z553 u28 28),Z3575,(R Z553 u28 28),(R Z553 u28 28)⟩,(R (R Z1215 u72 72) u120 120),(R u70 Z1950 70),Z2598⟩,⟨⟨(R u7 Z695 7),Z3837,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R Z2169 u122 122),(R u53 Z2819 53)⟩,⟨⟨(R Z868 u2 2),Z4081,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u27 Z1552 27),Z2334,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3385,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1076 6),(R u107 Z1786 107),Z2484⟩,⟨⟨Z576,Z3620,Z576,Z576⟩,(R Z1263 u91 91),(R u71 Z2000 71),Z2645⟩,⟨⟨(R u71 Z732 71),Z3876,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2242,(R u121 Z2935 121)⟩,⟨⟨(R u27 Z900 27),Z4101,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1589,Z2359,Z3211⟩⟩,⟨⟨⟨Z440,Z3443,Z440,Z440⟩,(R u7 Z1116 7),(R u100 Z1850 100),(R u121 Z2523 121)⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,(R Z1317 u122 122),(R u57 Z2083 57),(R u100 Z2693 100)⟩,⟨⟨Z778,Z4024,Z778,Z778⟩,Z1509,Z2265,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨Z951,Z4140,Z951,Z951⟩,Z1629,Z2379,Z3258⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3515,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3778,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,Z2132,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z821 65),Z4045,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2307,(R Z3101 u122 122)⟩,⟨⟨Z989,(R (R Z4163 u56 56) u120 120),Z989,Z989⟩,(R u65 Z1676 65),(R u107 Z2413 107),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z3316 u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z997,Z1687,(R u107 Z2419 107)⟩,⟨⟨Z501,Z3546,Z501,Z501⟩,Z1168,(R u6 Z1923 6),Z2577⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1425 u91 91),(R Z2143 u58 58),(R Z2779 u56 56)⟩,⟨⟨(R u65 Z834 65),Z4052,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1538,Z2317,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3351,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R (R Z1054 u69 69) u117 117),Z1736,(R Z2460 u64 64)⟩,⟨⟨Z559,Z3591,Z559,Z559⟩,(R u57 Z1226 57),(R u7 Z1973 7),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1468,(R u107 Z2215 107),(R Z2831 u56 56)⟩,⟨⟨Z878,Z4087,Z878,Z878⟩,Z1564,Z2340,Z3192⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3413,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1091 70),(R u100 Z1831 100),(R u57 Z2490 57)⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,(R (R Z1291 u28 28) u58 58),Z2011,Z2656⟩,⟨⟨Z751,Z3881,Z751,Z751⟩,Z1491,(R u107 (R u100 Z2254 100) 107),(R u121 Z2940 121)⟩,⟨⟨(R u27 Z913 27),(R (R Z4119 u56 56) u120 120),(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R Z1613 u28 28) u64 64),Z2365,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z453,Z3472,Z453,Z453⟩,(R u7 Z1127 7),(R u53 Z1866 53),Z2542⟩,⟨⟨(R Z631 u69 69),Z3746,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u121 (R u107 Z2102 107) 121),(R u53 Z2707 53)⟩,⟨⟨(R Z789 u72 72),Z4030,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1514,Z2276,(R (R (R Z3076 u28 28) u58 58) u59 59)⟩,⟨⟨(R Z972 u28 28),Z4146,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1637,Z2385,Z3263⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3320,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1001,Z1710,Z2424⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3564,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,Z1190,(R u70 Z1938 70),Z2586⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2156,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z847,Z4057,Z847,Z847⟩,Z1543,Z2326,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3373,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1063 6),(R u100 Z1773 100),Z2466⟩,⟨⟨Z564,Z3602,Z564,Z564⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2626⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1478,(R u107 Z2220 107),(R (R Z2854 u117 117) u120 120)⟩,⟨⟨Z886,Z4093,Z886,Z886⟩,Z1576,Z2345,Z3200⟩⟩,⟨⟨⟨Z421,Z3424,Z421,Z421⟩,(R u70 Z1099 70),(R u100 Z1839 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1295 u28 28) u58 58),(R u100 Z2048 100),Z2677⟩,⟨⟨(R Z760 u8 8),Z3886,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1496,(R u107 (R u100 Z2258 100) 107),(R u121 Z2944 121)⟩,⟨⟨Z928,Z4132,Z928,Z928⟩,Z1619,Z2369,Z3244⟩⟩,⟨⟨⟨Z460,Z3488,Z460,Z460⟩,(R u71 Z1142 71),Z1880,Z2551⟩,⟨⟨(R u6 Z638 6),Z3758,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,(R u121 Z2109 121),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4035,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,(R Z2297 u61 61),Z3087⟩,⟨⟨(R Z977 u28 28),Z4151,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u1 Z1647 1),Z2396,Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3327,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u53 Z1013 53),(R u100 Z1721 100),Z2435⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,(R (R Z1212 u72 72) u120 120),(R u70 Z1946 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z688 7),Z3830,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1451 u61 61),(R Z2166 u122 122),Z2806⟩,⟨⟨Z860,Z4062,Z860,Z860⟩,(R u27 Z1547 27),Z2330,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3380,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1071 6),(R u100 Z1778 100),Z2475⟩,⟨⟨Z569,Z3615,Z569,Z569⟩,(R u121 Z1252 121),(R u71 Z1994 71),Z2642⟩,⟨⟨(R u71 Z727 71),Z3873,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2235,(R u57 Z2927 57)⟩,⟨⟨(R Z895 u66 66),(R (R Z4098 u56 56) u120 120),(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1585 u91 91),Z2356,(R Z3207 u122 122)⟩⟩,⟨⟨⟨Z433,Z3434,Z433,Z433⟩,Z1105,(R u100 Z1847 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z616,Z3707,Z616,Z616⟩,Z1307,(R u57 Z2072 57),(R u100 Z2687 100)⟩,⟨⟨Z772,Z4019,Z772,Z772⟩,Z1502,Z2262,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4137,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1626,Z2376,Z3251⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3501,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1150 71),(R (R Z1902 u69 69) u117 117),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z647 6),Z3763,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,Z2124,Z2753⟩,⟨⟨(R u1 Z806 1),Z4041,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1525,Z2303,Z3098⟩,⟨⟨Z982,Z4156,Z982,Z982⟩,(R u65 Z1670 65),Z2410,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3335,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1032,Z1727,Z2448⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,Z1216,(R u70 Z1951 70),Z2601⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,(R u107 Z2201 107),(R u53 Z2820 53)⟩,⟨⟨Z872,Z4082,Z872,Z872⟩,(R u27 Z1553 27),Z2335,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),(R u107 Z1789 107),Z2485⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,Z1269,(R u71 Z2002 71),Z2646⟩,⟨⟨Z735,Z3877,Z735,Z735⟩,Z1486,(R u107 Z2250 107),(R u121 Z2936 121)⟩,⟨⟨Z902,Z4114,Z902,Z902⟩,Z1601,Z2360,Z3231⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3445,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u7 Z1118 7),(R u100 Z1851 100),(R u121 Z2528 121)⟩,⟨⟨Z625,Z3733,Z625,Z625⟩,(R Z1318 u122 122),(R u121 (R u107 Z2093 107) 121),(R Z2695 u120 120)⟩,⟨⟨Z781,Z4025,Z781,Z781⟩,Z1510,(R u100 Z2266 100),Z3052⟩,⟨⟨Z952,Z4141,Z952,Z952⟩,Z1633,Z2380,Z3259⟩⟩,⟨⟨⟨Z474,Z3519,Z474,Z474⟩,(R u71 Z1156 71),(R u6 Z1915 6),Z2568⟩,⟨⟨(R u6 Z653 6),Z3780,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,(R Z2138 u58 58),(R u53 Z2761 53)⟩,⟨⟨(R u65 Z824 65),Z4046,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1533,Z2309,(R Z3102 u122 122)⟩,⟨⟨Z990,(R (R Z4164 u56 56) u120 120),Z990,Z990⟩,(R u65 Z1679 65),(R u107 Z2414 107),(R Z3312 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457713 ok2457713)
