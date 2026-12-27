import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1007667) (lf 155655) (lf 155655)) (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 104576584816600607743361050)) (node (node (lf 9961593105864873607174) (lf 1157564759124410560) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 14630469639) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866527) (lf 17114603743)) (node (node (lf 10256524826167014998022) (lf 3506473) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 1026937276964839556) (lf 1892455)) (node (node (lf 14832345237) (lf 3211609) (lf 14832345237) (lf 14832345237)) (node (lf 1396149973103820838) (lf 126458065109076) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 13893198023) (lf 131407411765419))) (node (node (node (lf 873787397950718084) (lf 8389615723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 11274616837) (lf 125906229469349) (lf 125906229469349)) (lf 95509714830349899919622172) (lf 53332555816989)) (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 17046683655) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 6510321745)) (node (node (lf 88520954929289) (lf 3473717) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318524526761) (lf 105565196386356) (lf 97318524526761) (lf 97318524526761)) (lf 5436416069) (lf 127008828350631)) (node (node (lf 12819112095) (lf 3260771) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542185) (lf 128657893703776) (lf 35737953542185) (lf 35737953542185)) (lf 123159329751184) (lf 8389533797))) (node (node (node (lf 1368199) (lf 140754468700348) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 15301640197) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3293455) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 14630469649) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595480224) (lf 6913040483)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550840499) (lf 123157785346106) (lf 12550840499) (lf 12550840499)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 15704391786) (lf 136902151184553) (lf 136902151184553)) (lf 14765695172) (lf 69826572574799))) (node (node (node (lf 1679505) (lf 140754603065566) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 1105937) (lf 57727649128485) (lf 57727649128485)) (lf 69823350956079) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 1613893) (lf 15504007331)) (node (node (lf 1946378261) (lf 3408201) (lf 1946378261) (lf 1946378261)) (node (lf 101716973740181) (lf 136352327729216) (lf 101716973740181) (lf 101716973740181)) (lf 14832738501) (lf 136355080093924)) (node (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (lf 105016045559979) (lf 5704851481) (lf 140203773452463)))) (node (node (node (node (lf 548883) (lf 1666398938913718322) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3473791) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 121510733373595)) (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 15301640199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1144019871287591070) (lf 14967070927)) (node (node (lf 711652314142883974) (lf 3244331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 11274879016) (lf 1450033) (lf 1450033)) (lf 56630151012419) (lf 56631493189671)) (node (node (lf 2214846491) (lf 3178845) (lf 2214846491) (lf 2214846491)) (node (lf 1396149972701069334) (lf 138552693194836) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 16040714439) (lf 130857655943338))) (node (node (node (lf 303109) (lf 8523833435) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 12482723845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557187741) (lf 68725718605901)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 11274616849) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 123710025212065)) (node (node (lf 6789122479188201341064) (lf 3424567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 797232803100295312) (lf 123157382692916) (lf 797232803100295312) (lf 797232803100295312)) (lf 58829979607107) (lf 1044962122311188646)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119913) (lf 139653010145376) (lf 66524279119913) (lf 66524279119913)) (lf 5704933395) (lf 8389533741))) (node (node (node (lf 79791760533807327459983364) (lf 69827243532351) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783718705347707014) (lf 15704342533) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401697948) (lf 139103053766813)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 368677) (lf 15301640209) (lf 368677) (lf 368677)) (lf 5033730115) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3408193) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 12483166266) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 62129454227497)) (node (node (lf 106113677893785) (lf 3342703) (lf 106113677893785) (lf 106113677893785)) (node (lf 1116998273120764072) (lf 16643981424) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 120960574849172) (lf 61030076833839))) (node (node (node (lf 1417373) (lf 140203706269886) (lf 1417373) (lf 1417373)) (node (lf 89464347790445215167578120) (lf 11274616839) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8523341883) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 3391779) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 1876069)) (node (node (lf 4093911069) (lf 3162443) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 14630469704) (lf 103916265447573) (lf 103916265447573)) (lf 5436465223) (lf 136355080077480)) (node (node (lf 87650737709102135901454371) (lf 3473785) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399583387) (lf 8120967193) (lf 1144045712696787118)))) (node (node (node (node (lf 1335429) (lf 206716307046456) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 1105925) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977645) (lf 122060556427418)) (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 15704342535) (lf 1400875) (lf 1400875)) (lf 35738356228145) (lf 140202699612319)) (node (node (lf 2214797335) (lf 3178801) (lf 2214797335) (lf 2214797335)) (node (lf 35737416605737) (lf 125355600674856) (lf 35737416605737) (lf 35737416605737)) (lf 15503777987) (lf 13208364209916567142438)) (node (node (lf 2080595991) (lf 3277151) (lf 2080595991) (lf 2080595991)) (node (lf 3825639449) (lf 126458467762266) (lf 3825639449) (lf 3825639449)) (lf 62127843434569) (lf 8389533803))) (node (node (node (lf 1351813) (lf 8255135803) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 589829) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021045) (lf 68725987057693)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 12482723857) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728441) (lf 141302345474209)) (node (node (lf 828750302635278472) (lf 3391803) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 12080513076) (lf 434227) (lf 434227)) (lf 129206509478091) (lf 62129454243941)) (node (node (lf 8191210140627843104918) (lf 3408231) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279021593) (lf 136354743648356) (lf 66524279021593) (lf 66524279021593)) (lf 1744981) (lf 13429788190295175299116))) (node (node (node (lf 237585) (lf 1720444884831944766) (lf 237585) (lf 237585)) (node (lf 1035923583015338118) (lf 16643981317) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1564735) (lf 139103322218701)) (node (node (lf 46732801122323) (lf 3162391) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 6644392003) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 12885491776) (lf 31339638464533) (lf 31339638464533)) (lf 663629) (lf 66528037642313)) (node (node (lf 7084274890716363292816) (lf 3457393) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 34638710399003) (lf 139654620758136) (lf 34638710399003) (lf 34638710399003)) (lf 1818774) (lf 69826438291503))) (node (node (node (lf 253969) (lf 141304358969569) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 12482723847) (lf 101716168335525) (lf 101716168335525)) (lf 8523341855) (lf 69825364451407)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91277957943850287122169894) (lf 119856968712216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 128108474425509)) (node (node (lf 6241624093) (lf 3178833) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 15704342600) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989323) (lf 7181459531)) (node (node (lf 15235063971) (lf 3219847) (lf 15235063971) (lf 15235063971)) (lf 102816351084699) (lf 52233044189267) (lf 7584210993)))) (node (node (node (node (lf 1597575) (lf 17181909176) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1089553) (lf 125905692565667) (lf 125905692565667)) (lf 68723839311901) (lf 1810525)) (node (node (lf 139273) (lf 3350935) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 16643981319) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 1843297)) (node (node (lf 2214797321) (lf 3309873) (lf 2214797321) (lf 2214797321)) (node (lf 91880723694654925561987088) (lf 136350717116456) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 40136939708425) (lf 131407277777095)) (node (node (lf 6375596055) (lf 3408225) (lf 6375596055) (lf 6375596055)) (node (lf 8120705081) (lf 138553095848026) (lf 8120705081) (lf 8120705081)) (lf 62128917192777) (lf 7181475917))) (node (node (node (lf 319495) (lf 141304224522429) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 14630469637) (lf 56628003266595) (lf 56628003266595)) (lf 106115557138589) (lf 123709890978005)) (node (node (lf 82814444134824463330082835) (lf 3162383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 589841) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 9445746397716005126304)) (node (node (lf 50031738724379) (lf 3195197) (lf 50031738724379) (lf 50031738724379)) (node (lf 483379) (lf 105565599039546) (lf 483379) (lf 483379)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 35736342732825) (lf 3539303) (lf 35736342732825) (lf 35736342732825)) (node (lf 101716973658265) (lf 15435956326) (lf 101716973658265) (lf 101716973658265)) (lf 6241820741) (lf 62129856929839))) (node (node (node (lf 630813) (lf 141304358887647) (lf 630813) (lf 630813)) (node (lf 22542605918217) (lf 17046683653) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 9298167940976811344076)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846773498580123812) (lf 16643981329) (lf 846773498580123812) (lf 846773498580123812)) (lf 13624729795) (lf 15369789635)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 125357211287616) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (lf 94905178124558541550665754) (lf 6510256201) (lf 131407411994799))) (node (node (node (lf 647175) (lf 141304224751809) (lf 647175) (lf 647175)) (node (lf 128104984289445) (lf 589831) (lf 128104984289445) (lf 128104984289445)) (lf 140200686117051) (lf 123710025195727)) (node (node (lf 1237015) (lf 3375401) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 128653061865496) (lf 16040468655) (lf 16040468655)) (lf 954875284410613892) (lf 127558718603428)) (node (node (lf 14832345243) (lf 3277139) (lf 14832345243) (lf 14832345243)) (node (lf 4228325415) (lf 17046683720) (lf 4228325415) (lf 4228325415)) (lf 14027448523) (lf 61030076801067)) (node (node (lf 12013887651) (lf 3441021) (lf 12013887651) (lf 12013887651)) (lf 846779546229620890) (lf 50033349713947) (lf 62129454063665))))) (node (node (node (node (node (lf 286727) (lf 811091) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 3383707) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 104576584825607806998102042)) (node (node (lf 1302673) (lf 1157564759124213952) (lf 1302673) (lf 1302673)) (node (lf 128104984289417) (lf 14630838362) (lf 128104984289417) (lf 128104984289417)) (lf 864796144299262110) (lf 15101321375)) (node (node (lf 10268893331) (lf 3522857) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 57731273482279)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103820822) (lf 128657088397396) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 14966972619) (lf 129207851638955))) (node (node (node (lf 1089541) (lf 8389615707) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 11275378728) (lf 125906229502117) (lf 125906229502117)) (lf 95509714816837451367415836) (lf 51133398294605)) (node (node (lf 1319057) (lf 3547567) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 17046757502) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 6510321697)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783085) (lf 12080185396) (lf 106114751783085) (lf 106114751783085)) (lf 99135754491495030974873608) (lf 131407143297191)) (node (node (lf 14966595743) (lf 3309923) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542169) (lf 15033303136) (lf 35737953542169) (lf 35737953542169)) (lf 123159329734800) (lf 7584129101))) (node (node (node (lf 1630343) (lf 16980345020) (lf 1630343) (lf 1630343)) (node (lf 127004935774371) (lf 15301910628) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971869) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3326223) (lf 12013723795) (lf 12013723795)) (node (lf 4094042157) (lf 14630920282) (lf 4094042157) (lf 4094042157)) (lf 9445602264933327044768) (lf 7181475939)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 136355146301546) (lf 136902151184537) (lf 136902151184537)) (lf 14765695124) (lf 69826572574767))) (node (node (node (lf 1286277) (lf 140754603065534) (lf 1286277) (lf 1286277)) (node (lf 57728185999397) (lf 1187975) (lf 57728185999397) (lf 57728185999397)) (lf 69823350956063) (lf 9298167940976408625308)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 55530236715075) (lf 15772442819)) (node (node (lf 4093878299) (lf 3424585) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995749) (lf 138551351017536) (lf 103915996995749) (lf 103915996995749)) (lf 990906280989769924) (lf 1117020816129425576)) (node (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (lf 105016045559963) (lf 8120868889) (lf 1144045712696983758)))) (node (node (node (node (lf 548899) (lf 1859763) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 3506559) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570860085) (lf 122610245001371)) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 15301927012) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1144019321196232862) (lf 17114587355)) (node (node (lf 1253401) (lf 3260715) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 116559507521576) (lf 35737416622121) (lf 35737416622121)) (lf 12027628456416746422278) (lf 13208364209916567371846)) (node (node (lf 2214846487) (lf 3277149) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 139652204838996) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 129207784521898))) (node (node (node (lf 565253) (lf 8523833403) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472891) (lf 68725718605853)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 11275477032) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 141302345490641)) (node (node (lf 720660063086346376) (lf 3473719) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864788446912544912) (lf 125356405981236) (lf 864788446912544912) (lf 864788446912544912)) (lf 12175328513094859710530) (lf 1071984270166769830)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119897) (lf 126459138850916) (lf 66524279119897) (lf 66524279119897)) (lf 6107586627) (lf 8389435469))) (node (node (node (lf 6198790635083801870468) (lf 69826438225983) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486285992611741450374) (lf 15704563818) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9298023808194401632412) (lf 123709890928845)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 499757) (lf 15302008932) (lf 499757) (lf 499757)) (lf 5570601027) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3440961) (lf 120407060603027) (lf 120407060603027)) (node (lf 837768498751226002) (lf 136351925076026) (lf 837768498751226002) (lf 837768498751226002)) (lf 5436448843) (lf 66527500738633)) (node (node (lf 123705863938201) (lf 3375473) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116998273120764056) (lf 16912449648) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14966907031) (lf 69826438324303))) (node (node (node (lf 1679517) (lf 141304359002361) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 11275395112) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705583) (lf 53332690034719)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 105563317338136) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 6778806309)) (node (node (lf 6241394717) (lf 3195211) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 15033172040) (lf 101716973625493) (lf 101716973625493)) (lf 6376005711) (lf 1925227)) (node (node (lf 11208532131) (lf 3506553) (lf 11208532131) (lf 11208532131)) (lf 105015911276715) (lf 8120770585) (lf 1144045712428351662)))) (node (node (node (node (lf 1597573) (lf 141303956185273) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 1089543) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977629) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3260675) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 15704580202) (lf 58827831877675) (lf 58827831877675)) (lf 35738356162593) (lf 17114587343)) (node (node (lf 3825410071) (lf 3211569) (lf 3825410071) (lf 3825410071)) (node (lf 62125695672361) (lf 126455112319016) (lf 62125695672361) (lf 62125695672361)) (lf 15503843527) (lf 13208364209366475784230)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 8120639541) (lf 128657491050586) (lf 8120639541) (lf 8120639541)) (lf 62128917192783) (lf 7584178253))) (node (node (node (lf 1613957) (lf 2072701) (lf 1613957) (lf 1613957)) (node (lf 3154452519) (lf 1089608) (lf 3154452519) (lf 3154452519)) (lf 139100906021037) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 12483436602) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 1153045214564942032)) (node (node (lf 828750302635262088) (lf 3440955) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 1318945) (lf 3424615) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 138553766936676) (lf 106115288703145) (lf 106115288703145)) (lf 5704933397) (lf 1957999))) (node (node (node (lf 368657) (lf 14093884496544365527102) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 4362592315) (lf 139103322218653)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15704662122) (lf 11879686309) (lf 11879686309)) (lf 13356277955) (lf 106993846205060452603936802)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 116561118134336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 630853) (lf 66528037642281)) (node (node (lf 8264866511433774596240) (lf 3482023) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064487963) (lf 139654889193596) (lf 33539064487963) (lf 33539064487963)) (lf 1622166) (lf 110620845065368920025317422))) (node (node (node (lf 385041) (lf 141304358969537) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 12483354682) (lf 128104447402149) (lf 128104447402149)) (lf 96114251527134608856825886) (lf 69825364451359)) (node (node (lf 7822122132367603810436) (lf 3162407) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 123155503644696) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (node (lf 828761849185206420) (lf 917576) (lf 828761849185206420) (lf 828761849185206420)) (lf 6375989319) (lf 7181459499)) (node (node (lf 11476983971) (lf 3375485) (lf 11476983971) (lf 11476983971)) (lf 855787295844221098) (lf 52233044189211) (lf 62129856716849)))) (node (node (node (node (lf 1335443) (lf 16712007864) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1187973) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 53332555817045)) (node (node (lf 270353) (lf 3416479) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 16644104312) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208974138999439392) (lf 6510338141)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494582086001678942224) (lf 138549740404776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 5436416071) (lf 131407277777063)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 3825541145) (lf 139652607492186) (lf 3825541145) (lf 3825541145)) (lf 101553310987325458780586000) (lf 7181475885))) (node (node (node (lf 581639) (lf 17181941980) (lf 581639) (lf 581639)) (node (lf 6912532515) (lf 14630821978) (lf 6912532515) (lf 6912532515)) (lf 139101174472885) (lf 123709890977997)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 1187912) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 1153045214564843680)) (node (node (lf 32437673615379) (lf 3277117) (lf 32437673615379) (lf 32437673615379)) (node (lf 417827) (lf 12482838586) (lf 417827) (lf 417827)) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 53330676293661) (lf 3391851) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 136354877866086) (lf 136901614280873) (lf 136901614280873)) (lf 6241820693) (lf 69826572574823))) (node (node (node (lf 9887797121271134814212) (lf 141304358887615) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727112241189) (lf 17046741118) (lf 57727112241189) (lf 57727112241189)) (lf 4362592303) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 15235342531) (lf 15369789603)) (node (node (lf 981886983818403986) (lf 3211591) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 126456722931776) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (lf 94905178115550791936065562) (lf 8120967253) (lf 140203773485263))) (node (node (node (lf 385055) (lf 141304224555201) (lf 385055) (lf 385055)) (node (lf 101716168319113) (lf 1105992) (lf 101716168319113) (lf 101716168319113)) (lf 140200686117039) (lf 140202833862875)) (node (node (lf 1677910035) (lf 3408169) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 10201464856) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 1044961022799544484)) (node (node (lf 10805813397) (lf 3342675) (lf 10805813397) (lf 10805813397)) (node (lf 3422871575) (lf 119860995244116) (lf 3422871575) (lf 3422871575)) (lf 14027448519) (lf 109412288176132714901618730)) (node (node (lf 15235113123) (lf 3473789) (lf 15235113123) (lf 15235113123)) (lf 855786745484361882) (lf 104576584825608357357961290) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 548871) (lf 811059) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 3408255) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 122610379350219)) (node (node (lf 1433745) (lf 1157564758855778496) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 15033171975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1144019871287689390) (lf 140202833862863)) (node (node (lf 10671562903) (lf 3162411) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 102265856147496) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 61029942616103)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396146674166186006) (lf 14227996756) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 16040714443) (lf 130857656139978))) (node (node (node (lf 73733) (lf 8389615675) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 12080021509) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557187765) (lf 68725718605909)) (node (node (lf 1450129) (lf 3383707) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 10200743953) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 12986944728738600452128)) (node (node (lf 101715094462601) (lf 3359031) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 116560312827956) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023605) (lf 136354475212896) (lf 66524816023605) (lf 66524816023605)) (lf 6107603027) (lf 7584129069))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3391763) (lf 12013756563) (lf 12013756563)) (node (lf 401453) (lf 15033171985) (lf 401453) (lf 401453)) (lf 9445602263833815416992) (lf 6778806339)) (node (node (lf 102815008792731) (lf 3350935) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (lf 1053962173398221003) (lf 66528037642341)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614182553) (lf 138554169589866) (lf 136901614182553) (lf 136901614182553)) (lf 14295793812) (lf 69826438324327))) (node (node (node (lf 1417349) (lf 140754602934462) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 10200743943) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4228341807) (lf 1826911)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 15772442787)) (node (node (lf 6241361947) (lf 3457353) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995733) (lf 139650862661696) (lf 103915996995733) (lf 103915996995733)) (lf 1695823) (lf 128108541542568)) (node (node (lf 6644097059) (lf 3424633) (lf 6644097059) (lf 6644097059)) (lf 103916399648939) (lf 8120967241) (lf 1144045712696983726)))) (node (node (node (node (lf 9518817198302440767492) (lf 1851570) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 3539327) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723570860077) (lf 122060556427466)) (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 15435874311) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 14967070879)) (node (node (lf 18143619768341) (lf 3309867) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 119858042454056) (lf 62125695688745) (lf 62125695688745)) (lf 13893165251) (lf 13208364209916567371814)) (node (node (lf 4228128799) (lf 3342685) (lf 4228128799) (lf 4228128799)) (node (lf 4362543157) (lf 123159932829786) (lf 4362543157) (lf 4362543157)) (lf 8781650092566125297862) (lf 1071985919098699946))) (node (node (node (lf 1122437) (lf 8255266907) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 103916399665325) (lf 68725987057749)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 12080021521) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 141302345490593)) (node (node (lf 828750302635278484) (lf 3522871) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864788446912512144) (lf 126455917625396) (lf 864788446912512144) (lf 864788446912512144)) (lf 113813212455107) (lf 1071983720075411622)) (node (node (lf 14966579351) (lf 3539301) (lf 14966579351) (lf 14966579351)) (node (lf 35737953443865) (lf 128658162139236) (lf 35737953443865) (lf 35737953443865)) (lf 6107586579) (lf 8389435437))) (node (node (node (lf 684626317392527492) (lf 1720444884832075870) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035920284480454790) (lf 917509) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 9298010295745849426076) (lf 139103322218709)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 15435874321) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3473729) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 138550948364346) (lf 1482805) (lf 1482805)) (lf 6241755211) (lf 66527500738601)) (node (node (lf 123708011454621) (lf 3408241) (lf 123708011454621) (lf 123708011454621)) (node (lf 1116998273120665752) (lf 17046683760) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 1818822) (lf 69826438324271))) (node (node (node (lf 1679533) (lf 141304359002337) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582280) (lf 12080021511) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705567) (lf 69825498701903)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 10201137176) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 13134550210374361710628)) (node (node (lf 4093878293) (lf 3244363) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 15301640264) (lf 103915996881045) (lf 103915996881045)) (lf 7449747535) (lf 7449960523)) (node (node (lf 11476967587) (lf 3539321) (lf 11476967587) (lf 11476967587)) (lf 105015911276699) (lf 1549304248150851608) (lf 7584211049)))) (node (node (node (node (lf 1204359) (lf 17181909224) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 1106053) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 120960977551514)) (node (node (lf 927837191354318982) (lf 3293443) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 917511) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 17114587295)) (node (node (lf 2214797333) (lf 3244337) (lf 2214797333) (lf 2214797333)) (node (lf 62126769446957) (lf 128654135607336) (lf 62126769446957) (lf 62126769446957)) (lf 1035941177349128326) (lf 131407277777123)) (node (node (lf 6375596059) (lf 3342687) (lf 6375596059) (lf 6375596059)) (node (lf 4362543145) (lf 14630649946) (lf 4362543145) (lf 4362543145)) (lf 62127843418185) (lf 7584178221))) (node (node (node (lf 73735) (lf 8389369917) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 139100906021021) (lf 68725718556701)) (node (node (lf 5570224147) (lf 3293453) (lf 5570224147) (lf 5570224147)) (node (lf 1053944578930204834) (lf 12885426193) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728417) (lf 1013431976714698912)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 57731273498697)) (node (node (lf 35736342749209) (lf 3457383) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288703129) (lf 139653278580836) (lf 106115288703129) (lf 106115288703129)) (lf 51132995624981) (lf 62129856929895))) (node (node (node (lf 630801) (lf 1720444884026638398) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244527) (lf 139103053717709)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 917521) (lf 12685025453) (lf 12685025453)) (lf 13624713411) (lf 15504023779)) (node (node (lf 120409073868947) (lf 3195205) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 119859653066816) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 761933) (lf 62129453998121)) (node (node (lf 8265006124671624773776) (lf 3539313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 94902964506261946789871642) (lf 14899789974) (lf 140203773485287))) (node (node (node (lf 647185) (lf 141304358772929) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 12885426183) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405487) (lf 12913153249393756454942)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 125354526933016) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3162451) (lf 10537361557) (lf 10537361557)) (node (lf 846776247694688404) (lf 16643981384) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449731143) (lf 7181262891)) (node (node (lf 12013854883) (lf 3391869) (lf 12013854883) (lf 12013854883)) (lf 855787295844221082) (lf 51133398278171) (lf 7584161873)))) (node (node (node (node (lf 1597587) (lf 140754200363192) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 10200743941) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 53332555817037)) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 16912449543) (lf 96218878664867) (lf 96218878664867)) (lf 106115691421881) (lf 6510338129)) (node (node (lf 84122774184073) (lf 3391797) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645491191824) (lf 139649252048936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453641) (lf 128108608413863)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 8120639529) (lf 125359358771296) (lf 8120639529) (lf 8120639529)) (lf 123709085573325) (lf 8389484621))) (node (node (node (lf 1122439) (lf 17181941948) (lf 1122439) (lf 1122439)) (node (lf 6912598055) (lf 15033171973) (lf 6912598055) (lf 6912598055)) (lf 139101174472877) (lf 139103322218715)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 4094009387) (lf 14227767313) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545776) (lf 1153045214430625952)) (node (node (lf 50031738740763) (lf 3309885) (lf 50031738740763) (lf 50031738740763)) (node (lf 417811) (lf 116560715481146) (lf 417811) (lf 417811)) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 53330676293657) (lf 3457387) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 138553901154406) (lf 136901614280857) (lf 136901614280857)) (lf 12544200348022960848916) (lf 62129856897103))) (node (node (node (lf 1286289) (lf 141304358756543) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 139271) (lf 57727649128487) (lf 57727649128487)) (lf 4362592287) (lf 9298167940976811344028)) (node (node (lf 86321931657363) (lf 3244315) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 15235375299) (lf 15772475619)) (node (node (lf 1286173) (lf 3227975) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 128655746220096) (lf 103916265447603) (lf 103916265447603)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 3422855203) (lf 3539315) (lf 3422855203) (lf 3422855203)) (lf 94905178124557991190806554) (lf 6510256153) (lf 140203773485231))) (node (node (node (lf 647199) (lf 141303956119745) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 14227767303) (lf 128105521160357) (lf 128105521160357)) (lf 140200686117023) (lf 123710025195679)) (node (node (lf 2080579607) (lf 3424553) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 1026937276495052932) (lf 125909249589412)) (node (node (lf 14832378013) (lf 3391829) (lf 14832378013) (lf 14832378013)) (node (lf 4228177943) (lf 123159530176596) (lf 4228177943) (lf 4228177943)) (lf 14966989007) (lf 131407411962059)) (node (node (lf 8338730055520019054755) (lf 3506557) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1548349) (lf 104576584825608357357961242) (lf 1007715))))) (node (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 3441023) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 122610379350171)) (node (node (lf 1695889) (lf 1157563659344150720) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 15033491552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1144019871287689374) (lf 140202833862815)) (node (node (lf 10671546515) (lf 3195179) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 105564391079976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 61029808365607)) (node (node (lf 1302559) (lf 3440987) (lf 1302559) (lf 1302559)) (node (lf 1396149973103722518) (lf 136353669906516) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14966972615) (lf 130857656139946))) (node (node (node (lf 172037) (lf 8523833451) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 12080685108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557187757) (lf 51133398294557)) (node (node (lf 1712273) (lf 3178761) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 10201735192) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 141302345490653)) (node (node (lf 101715631349909) (lf 3408183) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 119858847760436) (lf 106114751766697) (lf 106114751766697)) (lf 58829979623499) (lf 1071984270166999206)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (node (lf 31339638497305) (lf 138553498501216) (lf 31339638497305) (lf 31339638497305)) (lf 5704933443) (lf 8389533773))) (node (node (node (lf 79790579942186610048679940) (lf 2089087) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 15436128358) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697964) (lf 139103053766861)) (node (node (lf 801725406134829203) (lf 3178773) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094009381) (lf 15033573472) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 6778806307)) (node (node (lf 120407194837147) (lf 3375425) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 128655343566906) (lf 12550824099) (lf 12550824099)) (lf 1053962173398212802) (lf 62129454227529)) (node (node (lf 123708011454623) (lf 3309935) (lf 123708011454623) (lf 123708011454623)) (node (lf 864792845361676440) (lf 139653681234026) (lf 864792845361676440) (lf 864792845361676440)) (lf 120960574849172) (lf 61030076833871))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582308) (lf 10201653272) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 4228341791) (lf 53332690034767)) (node (node (lf 117110136283283) (lf 3293473) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 8634112179769926238370)) (node (node (lf 2214830101) (lf 3490121) (lf 2214830101) (lf 2214830101)) (node (lf 99517816152213) (lf 14227767368) (lf 99517816152213) (lf 99517816152213)) (lf 5436465227) (lf 136355080093864)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 103916399648923) (lf 6510157849) (lf 1076488969238724782)))) (node (node (node (node (lf 1204357) (lf 2039929) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 57349) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 68723570860061) (lf 999920078253801626)) (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 15436144742) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260913) (lf 140202699612367)) (node (node (lf 1677910037) (lf 3440943) (lf 1677910037) (lf 1677910037)) (node (lf 62126769446959) (lf 123156577386536) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 13208337187768711561254)) (node (node (lf 6375612447) (lf 3162463) (lf 6375612447) (lf 6375612447)) (node (lf 3825639465) (lf 125358956118106) (lf 3825639465) (lf 3825639465)) (lf 1712209) (lf 7584178277))) (node (node (node (lf 1220741) (lf 8255266875) (lf 1220741) (lf 1220741)) (node (lf 2751782947) (lf 12885991488) (lf 2751782947) (lf 2751782947)) (lf 103916399665309) (lf 68725987057741)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 12080783412) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 141302345474257)) (node (node (lf 828746454143238280) (lf 3359035) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (lf 120410416455883) (lf 1908841)) (node (node (lf 14966841503) (lf 3359079) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023593) (lf 15301738596) (lf 66524816023593) (lf 66524816023593)) (lf 12470404363979179180050) (lf 13429734147099646853164))) (node (node (node (lf 756683911430455428) (lf 1720444884832075838) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1035923583082487942) (lf 1089648) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9298023808193998979228) (lf 123709890928797)) (node (node (lf 29139004465171) (lf 3293461) (lf 29139004465171) (lf 29139004465171)) (node (lf 11611234469) (lf 15436226662) (lf 11611234469) (lf 11611234469)) (lf 5570617411) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3506497) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 139650460008506) (lf 29140480991253) (lf 29140480991253)) (lf 630859) (lf 57731139051561)) (node (node (lf 123708011454617) (lf 3441009) (lf 123708011454617) (lf 123708011454617)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (lf 14899789974) (lf 69826438291535))) (node (node (node (lf 918828892453732484) (lf 141304359002305) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678565896) (lf 12080701492) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8523341871) (lf 69825498701855)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 116558433779736) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 128108474425541)) (node (node (lf 6241361941) (lf 3342667) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 15435874376) (lf 846777897163571364) (lf 846777897163571364)) (lf 5302214727) (lf 7449960491)) (node (node (lf 12013838499) (lf 3187075) (lf 12013838499) (lf 12013838499)) (lf 105015911211163) (lf 1794139) (lf 7584211025)))) (node (node (node (node (lf 1335431) (lf 140754200363192) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 1187845) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311917) (lf 122060489179290)) (node (node (lf 1187857) (lf 3326211) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 1106032) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 9371954918371161129118)) (node (node (lf 3825410069) (lf 3260721) (lf 3825410069) (lf 3825410069)) (node (lf 62126769446953) (lf 11275206696) (lf 62126769446953) (lf 62126769446953)) (lf 4899528773) (lf 128108608643271)) (node (node (lf 4228112407) (lf 3375457) (lf 4228112407) (lf 4228112407)) (node (lf 4362543129) (lf 136354072559706) (lf 4362543129) (lf 4362543129)) (lf 62128917192781) (lf 8389484645))) (node (node (node (lf 188423) (lf 1711436586065559612) (lf 188423) (lf 188423)) (node (lf 6912548903) (lf 14228168788) (lf 6912548903) (lf 6912548903)) (lf 106115557138605) (lf 105180088500219139439820828)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 12886089792) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197695665) (lf 1153045214564941984)) (node (node (lf 32437673631771) (lf 3178813) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 53330676293663) (lf 3506535) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184565) (lf 128658296356966) (lf 136902151184565) (lf 136902151184565)) (lf 46734814781461) (lf 69826572574827))) (node (node (node (lf 368669) (lf 14093884496544365527102) (lf 368669) (lf 368669)) (node (lf 31338833174565) (lf 16912523388) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244511) (lf 139103053717661)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 1187952) (lf 12684992677) (lf 12684992677)) (lf 15235326147) (lf 15772459235)) (node (node (lf 837756402579759250) (lf 3227973) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 123158187999296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 66527500509225)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (lf 94905178124558541550665770) (lf 14899789974) (lf 131407411994831))) (node (node (node (lf 253959) (lf 141304224751841) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 12886007872) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 15101321435)) (node (node (lf 7822230220957885309060) (lf 3309863) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 126454038577176) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 127558718603460)) (node (node (lf 12684861595) (lf 3227987) (lf 12684861595) (lf 12684861595)) (node (lf 846777897163456660) (lf 16912449608) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449862223) (lf 61030076801099)) (node (node (lf 15235080355) (lf 3416479) (lf 15235080355) (lf 15235080355)) (lf 855787295844155546) (lf 52232909905947) (lf 7584161841)))) (node (node (node (node (lf 1597603) (lf 8523849851) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 10201636888) (lf 125905692598437) (lf 125905692598437)) (lf 95507501207548606221221916) (lf 68725987057755)) (node (node (lf 663569) (lf 3482023) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 16912539772) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 6510338081)) (node (node (lf 101715094462613) (lf 3424565) (lf 101715094462613) (lf 101715094462613)) (node (lf 91882494649641645356941328) (lf 102266661453876) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 4899528713) (lf 131407143526599)) (node (node (lf 10805829783) (lf 3539297) (lf 10805829783) (lf 10805829783)) (node (lf 8120639513) (lf 126458870415456) (lf 8120639513) (lf 8120639513)) (lf 114912791199888) (lf 8389484589))) (node (node (node (lf 1237127) (lf 140754468700348) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 15033475168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139101174472861) (lf 123709890977949)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 368683) (lf 14228267092) (lf 368683) (lf 368683)) (lf 9445602264933595545760) (lf 1859683)) (node (node (lf 50031738707987) (lf 3211583) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 119859250413626) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 87045020344130017658339344) (lf 3178861) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 139653412798566) (lf 106115288604825) (lf 106115288604825)) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 31339370061861) (lf 1187847) (lf 31339370061861) (lf 31339370061861)) (lf 8523358271) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 1017924579749298371) (lf 15504007363)) (node (node (lf 2214830107) (lf 3342663) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740197) (lf 12885819456) (lf 101716973740197) (lf 101716973740197)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 8120868937) (lf 140203773452495))) (node (node (node (lf 647215) (lf 1157564759124410592) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 14228185172) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866543) (lf 15101321423)) (node (node (lf 2080563219) (lf 3457321) (lf 2080563219) (lf 2080563219)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 127558718357668)) (node (node (lf 12684861589) (lf 3424597) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666500304918) (lf 125358553464916) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 16040730831) (lf 131407411962027)) (node (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 104576584825608357357895706) (lf 1007699))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2032638c78f174531be4fb89e298db2bcc06a8b2898d70e043868c699256319e4e989b498cb2e8c40686d9187f1e3c5ce4c3d87de185a5f1cc35174220845d3882d171a191c5638a3f0c9201bc21988271752200454386050c120fe41fa829f08a211e42408b57012a16142c08861101a21ac5d28ba317c60e6440889e1114a24941c180f90bad30d661e8ba9186a30fc3c08783055a0abc5638a87147e318404a85810a76160c2eb802101862032630c4810d2a21a261ecc61174e30fc61a82ad055e0a9c5638a87147e20a461e8b8d0a7e14f429b8021012a01bc0aa83490c92318a620c8ad1881318661f8c35055a0abc1538ac7150e28fc40f882317522e3429f853d0a6e008404a806f18c205541a4848103060fd2631c3f5035e1842630cc3f186a0ab41578ac7150e28fc40f882317522e3429f8c590042317e0aa861098bb11dc1fa4c51913e26aa622c237070131063d2805a987f30d415682a7158e2a1c51f8c3f18822ea440f8829174e2e340a98155029a0254613806f0f0a191c2c5860c988330d461f83f118821dfc4064c41986a2b1c51f83ef055a2a1c3c28c2710d2053c6284c3f987e2a1c5638c35188a310430b8b8d10522ea44118ba710860a9c4008a3f0f0a20f440586dd184e21bc4358869173e2d5c5d18ba508a20e645fc89e1114a24941c180f9018e06040378655180530fe5438ac7188a310430b8b8d10522ea44118ba70ffa1ecc61f87d509022e8c5cf83f5068220f4594886f10d62d5c5d2838d0e72316e5fc89e1114a26bc3858c538a061732620cc45186a0ab41538c41171a20a44118ba9174e314c3c288591079314e405883d10ba0fd2620cac7150e28fc30a8c591752207c5d38c410c9201ba622cc35055a2b1c54383e9188a2ea46298ba710462e3430b8c598d221a3c04a4c53988a2ea461a83e107d20f94156842b08622d5c5948ba318ae2e7c629886b101a1dfc4314c578dba2032629cba5074a0ff440087391022278c44d891d06aa03246294c55911a0032629cac7150e28fc406877f184e21a406381ad18a31a4c04a4c4d8dfa1bdc3af8224988b30d41f482a7158e28fc40f8829174e2e3421a8c509883191c30a4c35958e28fc61a8c4510160fe46268c411752207c4148ba7171a10d42198c518c2a313e323806e9883313461a8c4510160fec5638a8709023102626cc35188a202c1fc83fb158e2a1c51f8c3d1752120423f80950a6214f46264c45950e2b1c6228ba9189e30fc3c34c4f988a2ea461a8a87147e12041fb83fb068e0d24010878b158e28fc29f8535189b2e344118ba7086a10cc0374c45986a2a1c51f8829171a1e2c29f8c3d07f2310e1a38349004130f640f8ba7086a310a61acac7150e28fc6228177186a054c0aa8c270f0e30fc5d48c43187930d661a8c45958e2a1c622815501820d240a78b8d07e620a45d4847f012a30f42c085830bad312627085c4988b2a1c51f8c27189230a4010834718893126624815902f22e344118c4b90862e9a624cb8d10522ea451f8a87090206a40d283f3187a0d1c01084d90bad311e06485c4988b0fcc3c381a7158e2a1c18280950b0a30f261acb8d10462e9c4148ba9187a2b1c5438a3f07fa0f8c0bb83e7085610cc2188b5700de2ca429a855b0a6230d40a781a900421b943c387b30faa2e8c5cf8c45174a21ac4324c4590021ff41d28739102227844f188a5113626bc48e870d06a608b40ff81fc986b2e344118ba710522ea44008ac7150e02543ee87870dae1b7441d8b9d10d62e8c5ed8ba5074a2fbc4f089e313ca229444d889d124a26bc48e894b06a60d541038209186a2c3a621cac7147e207c4148ba7171a10cc29b806e987b2b1c5438a3f0f161e2437186e5004205540a78b8d105230fc5d44c35958e2e344168ba110522ea45438c35187a31063c48c3f8fba1f6c04a4c3d819215245638a87158a28f42ad85310ab202543ee83070612171c24a849b16fa11740b380d500b6070445789f111c530d6064854910021ff45638a87158a2a1451e822d186a156c2988559012a0b6c1228b9f0e1a0e042e387bd08ba2df404080d7187722ec61cc05b186f223c4574c358ffa1e2c3c486dd0f661c345cf4c3187d2054c0aa8a87147e30c40108c29185d30c65638a87186207f461a8ba10f0e1e2c2c28303012930d611683fd0e8a20043fe8821174e10ac2188b5716520e945f789e113c6229444d89af123a0d4c1038b0f04862e7c619c7b50e1930c63728c2f8f1e2e82616c88b01a230ae444800c98531b8c29f878a984f1b8c3728020984b003402d888913de22b2611c3811843278460fca03124930762198842983714f460cc68f0c19305e1a0842507e93056234884e982713a45b54c118a72137a607c23b047a30360068081111a27c445d4c0b911e302645d8080980f1e845d14c05913a27e2601cba516fa30062ef8b6a97ff135c5fec4d50f092fee4368bf717452fe639c881097ef20443a88b6a97eb0d4c5f9c1ff0df92fc627a86fc97df1d144084bed81ce17125f5c21b068a0d9c0108be989ea17125f3c21306e52f9607685c497c71ce43a28b9f0daa2e725f0cb2d0e722cc25efcb810e722e125eec39307322c825edcbd717622eec3988bc897af2f5c5d58bd98e722eba5ebc7330e8a2ee25eac02f017a05d40ab808300dd) (ReplayFast.packedGroup 6 0x296443286811a810dee07c8d39022603e46a3837b193934c6089811101f234c422f8d4a9ae7301441b4d319a62352e6a58a589a6335cc51283310052009c2e886651a6135ce01480251ae6288452683170932252c44e88fd1aeb09bc3aa8a3086d717141b586fe9ae700ac0148cc90e5e1d7c3ae8a4d148229143dd86c1109e280445289a50dd935c651885e7198a28f26b7c43b06dd32c6015802919613016602891e9adb1eec6b5c6c10e1535a636087bb0e621c326b3c6931acb1f7c4304d63909a32fc4cb4d61860202526afcd5b129115b62b6884c926f24dc2104d258052009451885e7147a33e440c872f078234926aec3b71031356e4fb891c9ab319dc2e84c9f8052009c64f88189aab355469ccd3914b135566aa8d5794a217ac5184d558052009c2e8866510320edc6988a249aa727dc4d34d51983e23e26a7c3c11035330e5fc87bb198535362f385eb147a21f45284d4b90e235026a4cd3d1021351e2e88819102a19943978851005200945008a07114a227447c892904d60e045108331077628926a2c7c50e2535066a08a3c9a872494694ca03128d32762e88819102a19946948c9c9a83179c5184d399462179c69c4d3f913a279246cc9ef11b134f64f289e712953276014802711f2246c64e4d3b8fe2126269ccce9147934de4288577109d34d604081431176236e4f888da993b34cc51083bb193934ce3978029004a09bc18b8a4c9a630d5c697cd29123534b666088509a571f044264d29914a28044284d2788620fd2692c26b144123fe47f8495113e2532691c7f1092934864f48d1f98ce1c3268ec4f700dd346e20288369a3324841358d17913e23fa68ac64d1a2721b441d4d118d1214f430b4d0f8cee1842686c42b1079342e27885c09a1321bc41e4d078eba34161e088169a07236c4f888d29a03195441d4cff906e33f64f18cfb93ee27d267cc87d1029312e6258a0099ef213c3dd8a4c99eb1a0c2e84cf3983e246a678c9a70e1a33be44d89b099db19a44284ceb8cca1742674c6810ba1339e36c86fc995f32bc47f4ce58d1a175a671c4311079338636a8cdf84421be266ec7b30e4d336e29f861699b321e441e4cd78c72184266ac8a31245334e4528a01109d334621e806e999f278c4fb891d06ad333643c8818999721dc40c4cab90e621e4655497d93ee25f2664c3bb1035331e6288920998b1744340867714b220a451c4cc3909e33064f08cbf9406280265ecc8b13c132ee3fd8cb993ca279c4e74cb78d16175a65ac61f106d32ce283870a99631b043764caf93a627a2656c87110ee32ae52c881f14a932a643b883c91eb277c47a4ca787ae24be452892e994b0ccc651c029004e0d5a650c5030ba524064508900993f0edc64ec3571449259e3ac8814914322844b3495d93be257264dc6c9101131be637891c9933169451a4c978876131264ac86f192710ec41e4c9191be242e4e2890a991f0ccc2058352991b0cc41c7823706ae1c3c48d8c8b940626ba644c56100dd321e27486ec990b03b41de887910ee20e432b865506ee01bc10e804f025e04cc0cf81d4990721c440c4c818f4e1ea402d4c7f81ce170a63ec55b107531ee1988a01140e229444e891b128e24a41aa8497021a0e0a618c589186131e63f08589012930d6157878c98630c1404a4bfb8dc200825f1cc35174220845d38be3108631e46188be3186a2e844138ba910422e9c4168b8d158e2a1c51f8435086601bc63d86130a5e2fec4344c7b986a2e8463c8c31104e2ea41f1886898f330d45d08827175220b43458b8c98ef1ed45cf4c3197c630d45d08827175220845d38c3110b220ea63ac38d0e621ff418b8237040e31c6386826718cb26bc625ca0311f130c65f18c351742209c5d48821174e20b45c68ac7150e30c442d8bfb0b0a184c1f1883e98632f8c61a8ba1105a2e3461885850c1930c65f18c35174220b45c68c4b186231661f38610986330d45d08827175220845d3886510de2d5c4358ba518962e8c62c8ac7147e10d40378be3105a2e343088c35174220845d3843116520e941fe8827175220b45c68801158e2a1c0a980950fc22e7c5fc89e3113624741a981ff186a2e844168b8d02aa2f8c5438a3f0c1a20346188533173a1b6c0104c59986a2e844108ba70866312e5f18c35174220846254be3986a2e844138ba910422e9c4168b8d158e2a1c51f86470c9201bc2198c6517f631644328be310d1316662c8607187f0a7c1fb4bfb890211fc04a4be3986a2e844168b8d10422e9c5f1882717522e8c1a48a87147e0d1c010880b0c8e2b1c324806f0866216c42c8bfb07ee185c16784d50dfa30fa5fdc7b3186a2e844168b8d10422e9c5f18827175221ac5d28341165221bc5ab838d17f6278c44d89a713c222944d78ba318ca0d245438a3f068e00844058647158e192403784330ffa0fc43048153012a0be43f082d9173e07fc39c870b0e1a140c11b84df161e138410f86ed173931965f18349150e28fc1a38021186a2e844168b8d104e2ea434785390c2e0fb443485890b992f8e61a8ba110422e9c4168b8d0c8e2b1c51f864900de10cc5438be307e60fd4151815518ca00825f1cbe3186a2e844108ba7105a2e343238ac7147e19240378433104e2ea4543847f18b230f41fc8155150e28fc632802118e631c45ce4c738db6)) (q (ReplayFast.packedGroup 6 0xfca445c88b185536ce20a88369b6303541aa452981021f4c4608993138d149e314862b00b50a4e14982970bfa17ec09c813f0a52149c612485388b2214a4b4c9ef12d1112626a855909fd111e2248069088d340641e8d0119a136be40f883713e622945008c149b5b030c0844cd1887e33426d5c55d0ded36a66d48651107536a641d883d0ca633426d3cc7d0a813696430886508fa30c26d1c56109f136862b084fe9b37366c6d08b090e922db26d0c7550e8e2c426cdcd9b175d367e5238a430df71b5437d4d9d907620f421e8c4e9b372dcc3a78b169b1336145b7874f1625361639a8737161135c63348b969a9b067c0d584c0989f19246274d33877e073c09849a788760dc2089cd4d145a269c510837d0226287407c8a171422008c518804f0eae177c2f28a35147a073c6c28131076a34cc5124d4d8046284450b89a7009e28c4510837d075e044c50e80f90bbe179451a8a3d0ba235c451280ed0b861aa40954cc581da04b24d3c37d1b3628941c9837d1462177c51a8d9b144a36746628a2d1b32247444d89e30226287407c89a7039e04b41be8a3101c2174c6c48810998b366c5128cc5134d248e4918d4d102136766cd8a25134e044c50e838b077e28b4662c029004e0cc41ab891b114a280407c8ce9198a174452c86651b1d366e518837d1b36177c51a4d9b822628741dc89a701f203b409685c30d5217424d3ca31134e0df26ccc029004e34926cbc8291b1d365610a8d938db61be24b2c9d312c9362650880230e5e1d2c39f8a41148a1b5437c8511042a00826c2c38b06fa044c50e80f9026204bc0e780ed145a0e945124d7b8daa1bda699c37d0052009c6994d7594021d4445289e1102135c61be8029004e35c4699c81113c6226c48e8d2499ef08b43964cad8d5a04c2655c4f50ded26ae16b806e934f179451e496188be213a248c6bf045a1c9a1beca5109220e2c40c8a5106fa32b451e8cab145a12443fe80f9005600a401289ab144a0e845108d330e5e1d7c5208a31149a1bb42cc89a71136258467b4d3394a23644248c37d14a2044c50e8491100200a40138815190a28941ab891d1136206447d83c3078a28b46998a20990b0ef440c489f877a205a248ca5106fa32ac51688010ffa00ac014802709221cbc4d58a2506ae247444f8920935729441be8cab022628746ba8a35190a28c244fc89b113e23ec4d586ed149a29043ac875f148a36245104c85990a176452a8a3d103e21c452c4d7586fa29440898a1d01f2285c6c28d7b14b112465288491103533c636e8724892329441be8cab145a20040898a1d0052009c01283bd078a28945108357123a226c47d8a4d062e35d21beca5106fa124464ec38b103112461be8a51193a36442488a2d10e629646788a4c99ef32842914cf1871e33c451044918e5e0e84510875f0eba29045228a31149a32c44d3889b139a1e8452a886b10ee296451e87bb0b321fec2488cf69b230e2c40d4d8b997e27ca64eca5106fa0e2c512881b193a28b4526887314b221f451e838b0226287407c8a171422008c6788a31009e04bc0768d8a9b1b1eec6694c9d94a20df41c58a25103612341c58113143a03e450b8395144228c45268cf11b190df6528837d1939360e1fe883c993b044c50e8d83144a2064014802707860f145168a2106620d5c48e889b11f634cc40a437d94a2364c40d837d147a320c43e8a59193a28b21bec0f914a217443328d931b06289440d872f0052009c01283311b220d5c516891b123a21cc452889b14b229346788a0111f62884428837d04d53646014802706620d5c48d891f114a227450089f91b21364e0898a1d1b06289407c8029004e0f0c1e28a2d14420cc41ab891b123a247c452889b113a28044a489f91b2628f443b887114aa293452c8415062e117c24a4d938ba236463328d8f14b221ac3458a551472105465a4d8f88be21426c4c029004a1cf46c3c31704dd360e6c48a2d022628741de8819149a21cc52c887d147a206c6788d87022628741de80f9142e284401180ed1b0533c6397875f0eba33dc5208a4506fa1b043dd8cf11961363652c8c831b0a3632642c3bd103221dc6428d8d947a362e2ec8a349b0336045224d89891a044c50e83bd103603e450b8c9d14b2320c51e8d851b0f28d42ec8a309b0b0ef464180ed0ba204b42e1869502fa0752642c3bd1032285c508802301da32142e14d83809e04ba67bc72f0ebe1d745208a4519621eec4d5884f113e282264ec45f0e5e044c50e80f9142e28440148025004632745108a4d062e09bc47e889d1296126402781b302613276397875f0eba29045228cb1193a33da6c0ccb11481250645f89c5128124e64f889389aff110441e4d7d8dae20326bdca11004620ac4148827145228e45248341101a309c0738155018d35e632188429aef1b5c37c4d718eae28c26abc40507b115b62b5856c9aab193441d4d4d914627b24c7c9ef131d230e1a0842506dd226604088991185352e20583d89a8f202c3c34d4189a6145269cc7cf109934961988356993f10c4421411381f235c4089490382aa0fea089c1131aad0dee45189028227044c1bd8a2d1a72357451283311a820df469288fb1136247464f4d4181f2044c69c8d5d144a0cc46aa4d399a9a28c2698c9e711f9327665f89a486f734c41bd845108be) (ReplayFast.packedGroup 6 0x1ce405280a100be286c565822b0d821c3411b8aab0ec20a22738c6430bb62afa736ca631436310c3bb806100ba198c32f8e6d1cdf14fc30b83f1185139b656f834714c6286c621880b15ae021c042805f0fce0acc1fb87a10c122b2c27a8e6b8dee1c6426f4e698eee021c0428a6300c2017c02e8a1b10722b7c734880b18860d1c1a083e710d2113c43a8ad70cbe185c29f84d50fce1e8456586fd0dee1d6c1124e6990721ddc4348adf15ae021c042880d1cd22b4c3f3878f0daa2b2a734ce3b15ad309e043808514c6286c5fd8c270fcd399e3bf82b29ccb028c05083bd1c8d38ee36b8e3a9c7b1d64711c6d50df137be1f2878a9a372a9c07683b5026530d6412840b106d23f64128d1a913b20041c04777986a37bc3bb881915b51dde61a88fd1c462b7c57187770cca1864724889c9bdf30d447e8e2315be2b8c3bb86650c320e2c6f78adb113b2b5c3d08acb103e02940518a63143639944528a01109a21446c7845108d22adc55984c107fa109441b8aaf13f20cc444e891f06aa03242e28ad709ea310c71e4e6593c2398e4088ad71cc31d4455d4def903e20543978def0ba6140c72d8acb0eb21d7c56b8acf15561eec11b8e5f909a397670487109cb31b046e54def902a0e2c40f80f91cb237bc1e18c85156e2abc6c784151c89396e3d08ad69cb31cbc3ac875f15ae2b3c55587bb046e2134503889d125226cc1c288050e19395e0418a63023e02ec0844e55906e081c726c9ff19aa0d4a61ac8fd1c46199430c808701061a9c34b86050c0e393461a8ada9ca328046fcca03139530d65718adf103e394456b8e5510260f041db84a709622abc61a8a01114a27cc41b840b0f421e445598acb15a60fd436b8df90df130d60428a63109a21446f187b30f7611a45698acf15661b743938c350491395656f881b15ae021c04287a10f222b2c56987590dae394e3f587849ca32b8c40f808501062adc2448d8f140222944f9883707fa10542028aaf1566393e1a083f49c9b1a9c7104e4b88a20ff425d4e49814602841c58393073e2abc5538e4781da04ca722cd8b106d390e3a888109c4338845634e418f222b4a71fc78f15a538f66f187bb15a6315c5674e3b8f422b2a4ccccfb1331388e3bb80870106190c326869691fb017403086810d16197c563877711fa388a719c7b50d921c2a717c5e9154d38b640681f90f15389e3728c3491fb021c531805d143621ac40c881511fa2aac1e2875f07761d746f785d31a8214542e2801d01e137be0418a6300c2286c084801d017637a627d85c491fb21ac40a881915ae1a045638de9159e38ec5658e2d15762abc47e8e26924b03e465048fd95761664397838b10d60c5c71989cb139e229444e8925135e23f411b83311bde0e0428f84511c5e1c4271dc25310d6205437487649c730cc41a94de990d6205440c8ad70d022b1c3ac8abb1bd2389e55b83c31c3d31260648c489bd32aec2cc8acb10d6205439783171bd2273444d891d1596094c40c838b1c4e2a9c6428aaf040e0cc471bcd8306a537a643587fb0f1e1ecc6f44e27891a042c1e38e27107938d607c85d29c6721ac3fd87b30f6a37a66f48ad29c631144717c7b310c538b655d8c851c3d38ae07383749c530f2407683cc9c4f018450d835d06d220342e284d709f5389626d85149c472b6c710c5e51575387e2f38aa68eef018402e87770d021a2c32d4e0f9c1e2b1a70ec77f07f51dde3bb8e1b158d378e4138de29c37383c55f4e198eb21faa707c5d91575383606a83569bf708dc386477795c637ec55f86650c321a9c33b8ac30b4a20a46ff8adb103220543bb8acf1c1e2abc70c8e1b15560f147064e1b959e2b2c360872f040e2aec64389a5114a275c198880899df08dc404870d19de276270cc75f15762aac1c58829066208dc70b8ab7078617845534e1788be363c70ac3811c27281c708c9e71251383e6428e0d954e382e2f08aba9c13281c703c9e713651dde40a875915ae2b2c3c78ad30dba1ddc694c32f10191dde2d28819102a1cbc55d8ad70eba2aac3ac8acb107a0ff41c587771c0a34a45574e05840e0d4c6638c868eef20641c586eb107a0ff46948aaf06a6246c45287769a53357455b845f062e125469487779052260c4eb8a010bf6202442685250d7e1ddc3d9878515a5380e3dd87b7159e2b4c700c6dd0f0937fe55f8dfd8bbe2aea6fdc06100ba198c33b86609bf3017c50d81ef044937de00d801d0dcd37d611b8aaa97f7298c50d86df17f537ce36a880c9be30ff441b4def8e5e1d645678ad71bdb08dc6f5c31704d937a6042805f10c6218441e883b1bd20f8415881f903f620326f4c08700c21e243c3860509ba15026f3c819093a021404184310905379667983829bc71edc4264de187fa210a6efc3bb102d37762a186169bb711646764dd9814a0284397874d051e2aaa4a8ca0d092e228e45189509baf1f143854dd586720e0a6e9c45108d213042158ab29ba31f143864dcf8702095424a4dcd88a60e0a6e5c2370e1d37261a183450041371e435883a9b8b190c41d488d93e2223262ac1bd0935223e44784e518a930ee61d80809b870cc41c14dc1904e1f144b04dbf836e117424c4dbd81a60d526ddc3ff092d36e61d2833307fe0d4a456c8ad00b536de57187b715ad302e60588ae9b6b0cdc4454c2b88a2))) (q (q (ReplayFast.packedGroup 6 0xeec55b8aab037a0c5c24c4ec790360dcc72d86f515953b163bb8dff15b6173c2e880f915be029c051805d00c2186433186bb10e221f456b8ae3156e207c22f8ec1155e3a344278a0513ee27d43c888fd15a61e845598e7115953a3656b808500be286c53187b30f6e3abc7464ec1866236cc1c68ec092c7279c4b14dff9bfe173c31c8e209d871b243e28dfa9d1b3a345694ec193f23afe70883829d7b039c1b8492d92a624b2746c80d0f0a1e1c29f81f91d193aee633870a9d7300740608ddc9d6f1b5c75ac2210df93ace413884e9d631e0c1fd4eaf8f761edc56786dd15a51dfe3bb877f10c93ab611082849d4b020c02e8ea3818a055a740c7b30f0d39fe1c18e039002213a64bc1091b5a198606083f48b9f1ddc05380a300ba018456185cf1596325c32d86610d763a04742887b15ae2b8c56d8ab70e8a20a422f8e03109e281c4f389e51ce70e644084e03810e01843dd8e03159e3a4c2a04c97992e2b6c73f8e729d37081c1ab4e8b9982213271fce9910a137a626d8de78696203264bce730c9a2b1c2e787771d36325c5718085010e218443288191c7e1f9c56b838b08a2286c030883d1d160ff424e8de70dc62adc5578ea31296279c198891f06aa03246f44e3f95ae2b2c3ea8e3e9ba73a244a64c979ce619345638e9b0eee2b5c561866910523a9455b8c97155e20641c583311ba621445038eab93ce24a4754c3831d4f03e42e84dd3814a028c6e94ea5958619a4414883d07fa117c6c78a011406251c40c8ea38716125c24a81bd062e2a9c1e28aaa9d3739cc3268ac70b9e2b2c561877714360184435887915c62b5c55b88290cd2174422f8e9b0b9a140c7508acf0a2213ec72b85c49d431cc46b68e0910a1380e3d98e029d3f38244264e9b88be173440d872f0a062b0c3348829010e01844288a0713ce26cc6b68acf0a221c6438b85410f0a38fa74ac2430e4d39ce2e78acb1cc3396c56f45cf8eee029c051805d00c2186474a8adf0cbe1aec2e78ae310e221d444d8adb15ae2adc5598e610732398e47e8cfd99fa20422e7ce9500ba018432f866115862b7c4118777014602940428a1b010e18644238e7315b6398c5678e9f1d362abc724881113c627944fb89e713ea281c6d98837156e0ff456b87eb0f761e444278ad308a21b5c3c284bb0a82007426a84d90b8a173c08f80f09d3718643bb8e9a9d3f1cfc55d4e9b9cc62b6c53180870b9a145426985c5157603b474d4e6395b6029c05186bb15be174455d8e631d3e2aba731c5cd0a223a844fc89e713ca39247314ea19436298c61a8ab318863a8456b4e9f95b6211c4408e9f0146028471d81331d353a7e1da8e9b8bd62a9a739c0a701461aec43e85d1156e2b5c4118e9b156639cc07c8ad7104627cc5018a0108be3a7c427838b0f76206c3ac8ace9d431e446be8ad29d3f27cc5018a0113f2279c494845f070e213c11687b30f6e1eec5698acf0dae3a763ac87269d3703e422c88fd13f227cc4f38a031252280442787b30f6e1eec5698acf0dae1d64393881b045a0e2c1c34e959d2a2aea74cccc110213a5e0f786fc9d2b2fac56d8e83158e19342ef8abe9d2714442e64e9181821742741c5e515b539ee2f28ac69beb14943c24beb9cf62b0c3bb80a701462b5c7418ad3105a2fac39787590ebe2aec5678aab0d921ed47428ac70b323a444308759159e2b8c334884d140e279c4d98df49d2321ac43c8ae3156e19a442683171d1f28243fd8e8993a62742742c8770d752fae73d877700be017450d8a6300c2206c40a88770cb63a1474486d50e4e1be4406827103ea2fac1124e8994c6021c6a085cc9d0b298c04386f70daa1b6428a85cc9beb1cbc3af8df50e193a0e042805f1436021c03086d70f0e1e142a0801f09aa0ac47348c4c9cf71ddc042805f00ba286c531808700c23a147418adb1d123a2c3f587590dee1be440a8e7b10ee196c27a8541101a1e2c746cc4305613a2e02f805d10d620f440c8865093a379c22283df10193a2604280870fd21f9c743c86b12cd3a1604280870dae1b543f34e839cfe37fa740c86d0d7539fe3268e209cfb0d144064e7b810e018400f81ed0a821e2a73cc459109d325e05280a3076e325a73bc75b0ded39d64028380917b22f4040499d9c260e0a4cdc99d133538ee0418a6301da039c084489b8efe11e455b861900c2017456f8e3b1586197c411887115b62b5c1cc87a11596399c4f1889b13ea39ce3c88db315a62abc738c6d71cd30d044064e679cc2204271dcadf0efe2b5c71d8adf0eee298c50d880d18860fb430b853f1c8138ee71d8e40914b00740aa8ddc8eff1ddc030805d1cd22294435887115be2b5c434865f1c821ddc5318a1b0efe399c1f9477f94c6286c3bf880d1ccf39bc6214c278a821e12452ce690eee0214041805f00ba21a445283f307ea309c0ac801b1cce2032613c155184e2032452c77710d22b5c56d8e690c320d1c1a08349155e0e4c452886d10ea2b7c55b8e710c7237fa738c0850106017c02e8ac302b2208c1fb8db3056627d43ea889b159e39b64f18bf8914b2b6c1a08aaf07260d241a38a631436310c405832f0eee21a43d98ad71cd20214041806100be01745638e6d1ce2196c0ac83f705661f54567825117f227844f188a5113626bc48e8e7309ea1bf40ff8c4706ad39ce56d8ad7159e) (ReplayFast.packedGroup 6 0x3d9c2598b67157a28d453e8abf146e3c9459283931022278c4f489e513ee274c4f389f5123a27445038d330ada0c2419387fb0b223cc41c98331103e213c2378471010222ec4f888af0be232022b6cd331e9a2e1c7b38f25164a0e4c40889e913a626d44f189f7123a27d41988f6316fa12cc1298a7f157a28d455f8a37097a130c1fe842b039e2e24026881f0f423c645bf856d0eb63c8c5c04d339ec62df42598abf146e3dac1938f311ec62df47b387bb17021e845bf875b1a653dae7b387bb17021edc5c186dd0f6612cc7ae84bc9e4b12cc2128f1716fe1e847924f698a26163245cc8b90101302e40f8eff1ebe302a7b3cb8b09663d8c5be8f658d0221927b1cf4d1ec33d845c344b389662e127b0c5e516cd3d7e3188f59883a20da7aac2ef05da0e0277fc471192f19bc42844b39e9a2e1c5b384b318870efc2f58aee9817302c640499181a610741aa45f1883a20dc293c16f06a912ce7a68b8716ce310c2598f5917163d34419887f1a661a6440f8b8716ce094c53f8abd146a29f43d087a916fe3c5c5928331072620444f189e913ca27dc4e989e713ea24744ec89d1140e213c426846f08e217c464b83090ff6164404088bb117e27c44e288af1322320433a841d0a4e20da2f8c6650f422dfc55e8a35157e28dc1fe8429084e20dc2b6835300de18640ef81ff10121bfc2f885590c1a2dea699ca7f157e28dc3d987bb0f6e2e045c186dd0e4a1c9c2898511048a090c04a80210d06071c0a78107036112ce7a68b8716ce12cc621cb8910f63d522b6c7a9106e0d4c1aa820d02de23c42b68c80916b016c2b6c993116912ce7a68f59171620cc43f8c431dfe0c2425c84b3050615b4330c75b1df515b640f8f4d170e094c55e8a3514fa28dc5c087610dd23c5c59283930ada204457789e913ca274c4f38d330266274450386610ff6213407a858f0cca060435a4eff9e9a3d645c5883310fe310c40f8b8704a629fc55e8a35192e0ff421284b5164a3bfc198881113c627a44fb89d313ea24744da883706a60d543d087a902de2dfc640875b11622e044ef8f2311de0832621ca7f157e28dc3d987bb0f6e2e045c186dd1eba325c19282750e5a144c288809518861e1c1fa82af029e00827aec7871eb70f944064c9789761ab40e78c970ba13d667a68b8716ce21d47aa4f5796ce3d562f28b7c9ea7187c5bd4f519e2e2c927a7cef916fd3d365c28f4b87823d267a48f0d1e433c845bf4f4987823d1643c8b851e8a2e227a3c0f907093d163d08b7f1e871d7c40d4f41839a130279fc6c116fd2236446800c9e7b1c4407c8f3b8a06175261bc31900b630dc4894f399a8e0fca4abc9df12ad3cde17082df07013cd615683f29e6703241aa4f19897a3c64147495593e22552798cb8908563bac4204f2f817a05d407a4f2d83ea07cc1f94cf399e60e12795c7bb17013ca616783f29e4f1ecc4344cf18f661edc6788b829e4b20f45c4456d872620444f489d3136a1eec79189e513ce281c4e889e313ee2474198881f109e11c4237856c9e4708ec366870c92831ef43df8081128211ca790c7a11a1a2e2278fc7c510993c7615783f29e370d041f9456d903e1eec3fd87a90ada020445d89f1115e23b4640820d01a60d5a78cc3fd03fe0d4a78bc2211185325e0cf84b5192d19861a486609e2b19942e64f138d1621a2788c19d02e6074a787c78f17053c2e5be887b1e153c363af88169e171e845c44df98f222e0a4d7cdf9135d3c265be8f078bce2d9a782cb851df62e22781c53b09bd3c0667d89cc9dff0e2c1c98b25084a12ea77ec6dd0f0d3bee3d08b7e9df31e845c249b393ce26cc3864ef7867211a41ec4ef58356121e0d785d0890b121c04784849de72004402889b109d227638889b3136a279c4e98a07125622744274ef1961e2e8c5d48b41062e116424a4eef98de0d4a776c6570caa01ba775c6510ca601ba774c06b00da1112773cb47080a2d72772c3951dc70ce4770c45307013b7e4ec88089dbb1b246354edb842a1be26b0c0411ac13b6601780330b893b5e0d585d09dab1a544324ed3803a007c6f34ed18d821b0c5db48b993de22e2767c4d50a853b3601780330b8d3b2e434886108f2221a764c33306a53b1643588609c4b0abc3c54dc99436298c6e4497f93ce25fa707c53f0f0937fe3ea886094031e8456f49a98f222b7a494c9e71351226e75d8a088eff173c3bf8643157e18f4707477f95be37fc56d877700be017430c85d101f23b1444d8aaf14021dfc559844d104a30d44fc89e7125238945718ec908a2114c4328873156d3b261988ec107062adc1c58ec790e62062712cab3186a27e44f38929104a0cc405280a3010a020c423846909163b041c18ab7071612ea3bfc6190b9e1ddc2e880f90b9a02940518a1b14c6310c26c84d30c2e17141f383ed1cae1dfc25d8ae3156e207c5fdc45f1d8128062e787770ba23b142e68a63010e2804081880d17f63892500c5d10106286c531808700c2042405d85c50ba200744068eb90dae13ea44dc5cf1d8a18e45638dff15b61ddc2e880850106298c04380611cca38ec55381091b5a17140608a0115c6203475c86170efa21a443088731136120a500c5d10182021c0308a0108a211a455988a507f62034746c7830c2d280656f881f15ae3a344278a011406251c763838b076e)) (q (ReplayFast.packedGroup 6 0x17027a6c5c503021702785c823104a2cfa76fc9830c3e27ba6b6cc35184f1e845954aa380d6055a54fc031005e0dda54dc04300821cb2535c1ed14d52a5e3a9881095271b5c3c386f903f229aa547c207191d2a2e3028784950f0dcc1b882d7044d2a0e29f85370c0a13ec2e04a7f86660e8453dc20706a529de2298395092929ce29f84de94df06f41d6849a94d70b3c1124a678672114c1ca82370702298e6a1849494c32ffc36b84f7184d295e43d8da8942b1cc46b64021949e0082501ca37140527de51789f693e3295c4f849ef947e27ba4f3ca5313cd277e52d89de93bb292c4ee49db9466276a4ebca2713ad271650f89c49347291c4d149a1948626824c9ca23132526165158984930728ec4c14095943602524bdca1b12f525e650c8978807b00b401e494580462512508c2f31e15013e016804e809700b4025404d805a0132024c0990091011e04c8046809300d40244047806a011a04aca150129006600c8094802f005c04a4015802a0252010ca970041280e53f802093ef29dc01049f1953e00824f7ca870041279e54d802093bf2a8c01049dd952600824edca7b0041275e5378020938b299c01049a3951e00824d0ca8b0041264e5358020930b29cc0104983950600824bdca63004125e653080208117022c010408981120082021c043004101060208020807b00f4010494594220082046c08d004100fe01f802080b7251402d400d928a0032040c993010122564c9889491cf264c47348cf9326233a369c9c50da522ce4e288b2912f271444b4893938a224a48bc9c5122d22de4ef88b69123277c44848ef93be23ba46ac9df11a9232e4ef88ca9157277c455496b93e225aa483c9f1120d23b64f888ec919327c446448c193de2302482c9ef120923ce4f788f291a327bc468490f93ce243a4bbc9f71dbd07a64fb81e8817327dc05c497593ee2612498c9f7126123a650188e892a7280c4c1493592a624d2404c9dd1011243e4ed880891d3275c40446d393421b4a462c9a30da516be4bc85ae918325d42d748bf92f616ba45bc9770b5d0bc648782f083d323a40f440b9918a02e2040c8c1010122ce45f808080b722dc02d48b19162016a44bc8b300b5003644b800c912b2254006489391260032448c89100190a4e417829298f70e4463d49418f762502702c74f1c0939ae36f8e6a981f00e46074da580863692444c0291111247636b891c90a720ac4294d458d923512682c75f1a09349e1a08d2698f3010c63c4101806e040218ec09d06390c6e04e831a863f027418f41bf813606fa0e0c09b0381036e01380da9e9720ac60a4319813a0c62107c029041d082e014820a841b00a4106423f807208fa285c03b0a1513be01584ee89db00ac276459b813e166a024c0250091011e012804681b3009c06c4f49903e213a686c8791a193cbe1db88c29e1702947854f1787663c5a6a0c0431a81368e0198da29b4300cc6d04dad807e36b22d0c0a70b411456021851489fb00cc27e404f807a013a2d1c0a70b45167e053859e81e300bc07840f3805e03ca07ac02f01e90ca60528328865b029419641d181460742025c03d0095013601e804c83a7028c0e94c31808630c2084c03f0211093e020824e8493010412444f9806613e207bc02f01ed0cae052832a83ab028c0ea424d80820932128c04104a1092e020824a89ff00cc27f44fb806613ea280c0330a0108ae018822a844f00c41134229806208a2112c03104493c460518f109e4300bc7974ecf8ab23b3a224c0330891222636086cb0d9a0034106888913de23aa785c2cd0655353e0de83a3092d33c60c1866313cb01b422746618a7a1e2a259c6890c1912965c28f0b1a9e12cc23c8b8b14fe2afc23a8477012a19841c583c1077e12945c38aef0bd22df467889e513ce281c7a449e593ca3d2a678c7b30f6e2e0c36e8cf104ee1cb42bd85870d7519865c28d4f1e4234343304c0b8a261cb2330cb87096611e45c584511712207c330884f140e279c4f287a116fe302c7a5c8110ea22d9a330c4b308f22e2c5c48f0b14fe2afc23a8477012a19846784f4988a2213c759882917063d145bd4f258fae3c62790cf491709326e728884e93b327dc4ec8c9a9e3314f43c24f0b97022e147a58b871a9e3c2c5c4842b1e4212cc23c8b8b14fe2afc23a8477012a11447924f0b896611e45c587bb08a2207c4278a0713ce27945fc87a118162dfa6a7c4b3094e353c5c38f1908f22e2c53f8abf08ea11dc04a8451170a3c2c3ad86d51e2e302c592833119e2144c7a64cf18a2633c27a6c7250e521f5c1168b830702384c7594f0b970a2dfc7858d4f1ec13d1629e86dd0fae1e12798c75d10353c6625984a308f22e2c53f8abf08ea11dc04a84511a9e2e1c78c8b7f1e4b302c5c08abf146e2e145ef87bb102227944f38a07109e3acc40f882917062e245bd86d70a7a1e2c42182a7189d3c666a78b87170a2d9c2f28f0a9a9f12cc2538f4493a7134c39449bd93a626f2699cdf91709320633286b4988716242eb48bb843e0a3a259c4b311762e1c5b387511709302e1c583931ea127d61a9891f93ce247a4e8c21f0df126ee4fb89ba936b1cbc40d491d8f0a156437b48bb89661cbc6a748af83520fd22f8c2a707e512ce7a68b8716ce310c259456d8f821f0c60544b3970a3d8c5be8f4d170e) (q (ReplayFast.packedGroup 6 0x16ba838c20717d516be2d7874d0edb1d5c5b645af87520ccc2d8881113c627846a98d5b197e2144426846d08d61f2c3b68b8f15022b045b486c3040e22cc47486ed06ae02c427185ae8edb0ea440889e31ab625d43b685e516d91db61d48333040e0d4c3b683fd07a2211430c85fe9ff3098459b8bd3163a2ed47fc8a7f07fe41be6ad894914ee41b618b8bcc98931e3c5e64beb9aa6356c3768c4906ad09865f5826117522e9c51f8ac7161e2ca46d38ba1174a0ea45b587571022278465f8ba320cf1edc7a5426184c22fac833866920d72e5c834c5e516d1419e5f5905aa0cb1b3c831c5ab12ed418611a8231181909865f5826120bf416c5d4505d87fe0d5282dd04517a141663ab8810a0af2ea4822c5e516f109865f58261174e28fc5638b0f174a2ca46d383a9208a2e82745ce8b102141168228a0720a734fc826c8110eae2daa822cde3174509865f58261201f403c5e7501190221d5c5bb500f8bca2dda130c261166640062f28b2284c33f9c808900f140e283448f8e071a7e228c8268b1920022d8422c83ff208a0e8424a82611d9141367dc87412099403e380900ea08b0ffc22c8a5315b62c646d383a11786125476482551ba140a67e98810a0233f9c829901108b20ffc4288a07141a247c69f88a3208a1b5481483a51b72204424a82611f7140a61ff8b19074240a2822c3ff17762c4c82283a51b7241561308494a0a73f9c397901108b20ffc4288a07141a34fc451904d20a32c648118bc8a09f0c5c24a5011a02217948035011a0222d42826c81120930ea47dc504597762c4c1d48810a087170442284f719a140f6203820506a52fae7f388150eb22fac5cc8ba7166a2c6c5e98bbd0cd240aa5f5c8150eb21cbc40c8ed917d619942e68503207a2ea45718b1d179a2efc5bc8da70b322f1c36487b50e16322c4e58f8b0ff60f0c18b8b64a07b410c3348ac717462e7c6d387bb207a2e82821cac3172a2e443dd8da7172640f6364870b18ce28247a54da79b4e3bb441d4beb902a1d643978ed91fce2fac59b8b0316522abc5988b2d1646403c3dd859914123a243fd83171a022c825f5c8150eb23f9c5f5904317512fae40a875910322fac58e8bcd177e2de42f38b01078640ee7f98b6497d70ccc40c838b102a1d643978ed91fce403c5038a051412283448f8e0712623a24451903b19462fac7768da7207a41143e290150d92374438580390a0617342e981ad0d2e1594824845907fe0d5476483d707b212540ec82dd092e027405884cf03123032825c5ad0b5604f46065049a0562c1c5848feb208f179c5725045a0562c5281ec7590e5e40845dc8b13207a2edc2f387b715ee1fec1e1831716b5410e587902b173d41065ab83ff1de140fe5e0859916e1369e36b883d05ae0b4437e87870f1613d42c28da6a07b1d648108599177140ee40c838b2073170c0648ffd06a9403e428884d08b2403a81bc6d70f0a20ec41e8c7d206140d61c58333079e0f0c5aa8fd108d20ffc5038a0d123e38444518dcf9b9e3b22819c6d7107620f437b85612063060c32d502f849207ac37c502d91462832815cf8d08d20e3c11b9024a0533b24813c1ff0df140967098fcaa0470c5c1d08494a0431d645b7501f8786207280eca07140a283448f89311146406e1aa83d91a9e125c0af80ad0312050c06d90199196237280bc4690705405636487c512ee404e502884ca02328cc55d8d00a01f40343dd8b5f15ae293c680500d948e2b3c6808b5aa0171b543ac8724a01313d426f5007a0022d82802ca431596214422c8d0116b1400e236846b187540065298adb1a013ffe06d889311993ff61fe88449ff704fc6124ff994b62b8c6808b649fef334441e4ff59586006400a801713053fce1ff8ff1862e299a7f7c92d07013fb619989769fd70f0c40c4fe98f1e2f2a7f3c82b10622e6a7f2c8d511793f8e7c68fe192ee28127efc61910753f760df889711c93f6e006895e9fb31b044bb4d1f846e347a697c4591a5e29fa7ebc8db18113f567ea83af074a2c0a7eacb0707522c827e9c39d07262c0a7e8cfcf1f1d29fe1ff8a7e9f9f20ac4148b3e9f9b20ac7c74fcb86720e027e4c2a10f113f1e2e284d30ba53f165d2861f172d3f0e349869500313f067cf84db0ba53efe229840509293ef6077843906e13eee1cf839d15c93ee658785e516113ede0d481589f6b3e3459d4fb39752187c5cd4fb1976a1d3458e4faf8346074a7d6c2ff060607f27d5c2470e593ea65a58f8d17a13e9e15787869f4b160c3c24fa3904a20845a34fa18b0e160c26f4f9f808600fc2e94f9d8f222bea7cdc57d0b413e660de86a49f2f208c4108b929ba31b246e84f959742187c5c94f8f9f1a3e3a7c9c1a902ad3e465e3879717693e3e6c78b389ee33dc45e08797175d3e3623488509f172c045d48f898bce2de272ccbb5163a39645df4f878b161a5c04781ad0fd61c642e94f85806200bc1b94f838dca3e061a1880c9eff209440f8b4e9efb1b8c4064f7b9ef63df42f285eb15e53df65b585e915d93dee5d28afd0bce2dd27bcc6df0e4931de63b8ba09eef1d243a98bb09eeb0d0c40681f106dd013e050804e9ee70e541cb8ae49ee31e443d08bac9edf003c008834a9edb1e845d84f6b9ada1e845ce861f171d3d9e00f81f90a821e327b1c6e30dca00827a8cf4d0cbe) (ReplayFast.packedGroup 6 0x4074337866d1076191c64e8d9d16a611641ff90a9214a213c4a58949123e24c41aa83d907ae02b40b090ab85d234d2854c3ff0666281c5028a0d123e24c445190a786aa0f6424a8d4f092e02b40af830b01b6232c45e50a5946e2afc41e83fd19a22d4c22c8495062e2e1280eca37157e0ccc2f78d9d16a611641ff83a1203a2142851c5831d9d0f4684a83d884c309841e890a196522c94820c5d916450f4613083d12082300a84fccd513da4132820c26107a22df45879041173a3fcc84b509d8eb21bda84dc7590df13fce40a88190eb20f0c5cf8ba31fe62d5a84ac935141941065878c9d079e426c6ad8949212a2bcc40c83c32081426e1038c9d06660d5c53f80d521332d5c7f58af2a12f2bcc84ac5e116d5424e3ac854b973e1eec5d143d184c20f445c5854b2123176c5e8506d89c22fca2a5cb8b163a152c5da9015207717745805015902a20643ac83c3177e40ec5e6454b8bba2c0440c838b07862d942298a7f07fe356c4a4906d09290f461308fe707a2152c80a86690bb62dea83bc3a9207b0ccc81e50158bb6405281bc3570b6f200c2db86eca02b0f441d48771137f27843ccccbf1f191dc6408875716cd152e7f3877117122e645e786691f1a19a430d85a514aa2a741998a07140a282c506890f12ea266c45185dd0bf617f409c813f027a152c40c908d071611641ff8495062e2f2a3b8cfe70ee21e643348b7b172e26fc60a8b8e9b9f1eec7a54c15902a1d645c88b9515871eec60a49bf8cd2199419985dd15e220642e8838b078641da3d8ccc706ad1dc6505899b140a25d45038333079e1ec45c38a5115322e5c2d2861b0cd2243c2ee85fd0bf61afc09c813f027a14942a58bb10ee22f0c81b883d10761e2c0c182d105fe196c158856103da1bf22a5c4d11a5e1b0c363888d001a238c4b781bf0d4a152c2b3c5670a551ec65048e890666373c334866f0cda2dec5408ac114762b0c80a8b8f102a1cbc3ac909117222e545b487bb0b321fec1628317061a20f45aa88b919a226fc2a487b0a1232b045408a39140e381c502872f0eb22e445b486c91bae37444bb85050b52418280aca07123e29fc80a4dcf9b9e423e8428b7aa10f169c2d4888aa10b17645b4501596aa17747f58af09b9f42146e79015210e1774846c8151032422c1e18af50eb240ac57b508ba0564222843cb7f1706421c8195015941a228c50289751262281c48f833308b20ffc1d08d4f07b23b241aa849707ae12546518139027e0804102809b062e0c2c14c890d1212233c45a80db0c3a16942fd890f09a22a544484dcf9b9e0ccc40a8819210e169480a85dd21120f0c57a875915ed42265ac875916b5421e5bf875920562e026e7ca0d1146281c708891f066611641ff83a11b9d421664e82072107281c840c91f1b063b2283fc5d915d941562ec8b509e0f3c1c57743d196160f44803c5db16310f465868b0b0c3616941e88b0710320f0c2ee8ae4a00b035457243d18cd229a4510833308b20ffc4288a07140a2834708890f126225d445183d907ae17ec6a7813f027a079c268888d11a62064080838b070509867f3826107a22e9c51f8ac7161e2e345ce8b29200a2e941d4874d1022278c6ad8a7f1a022d5a802c333161e2b1c51f8ba9103220548028ba11a022d5c22c8a7f07fe34bc48d892f197e0f641eb884f0bee0a443d988e90d7e1e1a802c72f07160ccc587820717521b0c5f58927140a3e342348ff987063a9e3328ea687a33f9c7fc83d11606289c5578b35164e19a46808b2108b2214450688a316620c5c6c18a769c7f41944bb8e378b5a2242265c459075e38fa1e8cff904c23f9c19984cb200a0ea41e88bb31596290c5c786691a022d6422c83ff10a2281c506891f1a7e228c1a9905510210f461d4874d1022278c6ad8a7f07a219a451d8ac3173234045aa43d1840e0ea4199874d1022278c6ad835313c232fc42883d11c6e2e646ad8357019225d42e18beb0c32200c2fe4e37840e0ea46ad8e36a00b3f9c8038bb31596290c5c78bb10cd2401440c8d01140e28341c58b59123e3844451907d88b20ffc83dc4951d9241e612a8fcaa00f41e4803872f0e9220545e45079866619943348a3b15862e645cb88190ba234041c5907781f22d5483ac4591bca29fa803cfe71a5e40ac8038bcf20e72d8c7f58b77201b179c57f50079fce34bc8038fe71a5e40341038333102a2064839838b1ab62fac1ab86bf0192170c2e2865509f6007c2698fc70b9a06b47c386970e5a024c1245073940a3e32265c4cb06663fe413085b11fce2c6c5888aab14462c343348d01160e11641ff8851140e2814506891f1c2234fc49888a307b20f5c6a78139027e41cc58c8fd520ea2042839c3ff066620641c584951d920d541608f370406036c14c890b1199132e13084cb20e62c4283ac74b161141ce3c78b1689973fe413084cb1fd22eca7bbd02b1779132e2658669171e16be3c78b948997132c2d7872f102a3ddc5e445af8b5e28143cc48c1959a2a3461d47999fce3e322d7cfe7099616bc3c78799071620645e44799840e1b0c1998bea8b5f2ec48028a091d122db45d785990f6e1fec18b8b591fd6179c57a44cb866616c47f383a90b5e19a45c78a3915821b0c103874d1022278c6a98d5b12ee1bb41a9835701621e643cd84cb0812230445645af9fce))))) (q (q (q (ReplayFast.packedGroup 6 0x3442da88ad1162224447488d9120a1b3c0a1910785320f6a3ccc5db21c909861308799166a441c6e28b24a20f4104594510196621eec59650ff965e1edc598488f81f2267219fd0ef11d21bb419f888ea1df1b1c362888c8f3309843cc8ba721de37145be50ef97522c3c5628a85066617bc8778b5707fe0e8487f910114fe0d547f9cb9d01aa3fcc57951058df2440e36a86d7173e1f145d0510187fe11644158333123624bc65f83d907ae213c428819505d215dc4cac899132a19d287fcc01174943f67f28199070543be5638a3f1b3934be5d187b717411e66697879917a643bc87dc5dd15fd43e62d385a9111943de415875917962ef487ac7bb204b08dc812884ea1e707cc15850ef96360e3c4158b1b0666176c5e790ef16c611641ff90f114fe2ecc40a875917963fc45de50f19ab6438a877c5db1fd62f3a871c927140a0e0c7538850a0df23ec13347999a5e09843cc882b207620ac837500f89f21bf23ccc799163a438c1d0900f16c9438e19990e320de2c048078b6521db0ffc862506f963a176c5e8900f16ca0ffc80a8bb520de29fa871d00f2107114c5b2500f95c6296c6ce47998f32420c8718b19201e3f52871d0830f320ea41d090e316c143962ec8b74a1071e648729082a1d7026404e826ea1d304d430850e785c60bb413350e58bb6438e5298adb1b3943061fe813507b1420e3cc90832181438669f8932a1af1a7c24b50838bde1e6480390d70cde19b422c9083109e0ccc1ff90c50bb60ccc54c8ad921c2246c60f892f07063f9405983d8a1c30ccc854835501a22a6456c8fe521c2249a7f2c3831eaa3f9408050e192620f6485583d6a1bf138437e50d78bde420c42884592181420e84190c18bb62d82841ca07123e40f48548333194628344518a05126211641ff90bd092a0f641eb8ec906aa0c2c0ed80d10bb6050c54c891791ba237c448890b11ab431c14c4799922e0e3c48b908311aa43043cc866f0cda212c199883d1076435c1fe843d0efe246c6278c1f125e284c50c83d907ae0ba445988d7070602cc2ee81008f3320f41fe8ec90f32246a860c9172106235486f866510960f3c41e883b07fa3ba43248ec9088a356c16889490f6643045af87b70f762d7477e8b5aa1bf245c46a83cf107a0ff4764891b21b732fc7c748d583fe081c46a883d107610f43bf8c4f0066290c37f8759149e1eec52348d591aa3e34337820703fe0f3c41e883b1dd2192422290db16b241f437c8b5f0daa43763dd8b5aa1b720f441d864907fa212c33287b3079e436c6ad89492183353c24a83172181436e41e883b0c920ff410282010f660ccc2f783cf21520d5406880d521820c5c3db87c3092a252449883d907ae32460a18c910531430603290c115f5433e2ee8aeaa0fb42243dd8b5e91ab0ccc83e90cf11a9432e5d787b7175941f6503891f21ad235683e866d11a941f650688a3140e41f486550d996ba1edc5af50cb840e2d640ff908b20561be436a8b5aa107432c8418f4aa1973d2c48b90cb0cda19bc1998a07123e235486bc83d10760ff421e877f06aa313c86ac0d521a73fac50f48d5940e247c8548a05126208141008029066617bc46a846b08b22ad453a88bd181220f41fe835501a242dc863889091ab281c48f90a9140a24c470883330bde20f41fe835507b2034406a814311ba2354868c1010705433e2368a051262281c7088333107a0ff41ec90cd83220e0a865c917109a281c50688a320fa247c199883d07fa3b241aa820701aa4232864c77f107541f648f8e1120f9431e2d38fd78d9e243a48bcc9d1556288c7eb86651076313c324864706660f3c48b87b31096403c58383ff21822b94862c0d51a9e430e6af8354a18317442e681050206055c30b858109b2150c7cf8ff78dca0a943c349179556288c7eb883b189e0ae4323866f14d2288455485ef122e3fdc583491788b2245c4274fd7a01e2c1c22c8851193a28344518a051262281c48f83ff08b229a45108aa90bde3b2485e8fd7122d42fe22c891710a142f61ff81b7092d3f5e2038a2315560ccc15d83d71b3a11645834917940e247c8548a0d11462814498833308b20ffc7eb849507b20f5c764835500fe02b40ed814311ba237c4778917112e08343d1831aa1530ccc204901d81ae0d52807ca23155636727ebca0d114628144988a07123e0ccc22c83ff07b20f5c1aa8495015a050c16e8fd69a5f0984697882b21522f4a697c2611a5e407480750bb8032005402050b986aa05841ec50b791b6241c14c83db015a050a85ac907181142ce5358786a1631b5c37e501da15237145c38b0b075229f455e8a37157e4074337866d0ee220ec4f189ed189e356c49888a3214e2d4c21e883ca14f0ccc22c83ff214d42be103874d12463b22852c91f20eb0d547bbc0c90b8534be13090a517122c6c5e9838f1a5e1994337866d102a174407c8f7720ea2ecc3ac8bcb1b9e2ef283ac72f071e295456e8a9d0666081c83a8b631fd62bfc2348f4b0706249c6ad8beb06ae1b1436380cb111a30243e18bcaa0eb0ccc83a4f778666281c70890169a5f2c6c6978f77176541ce5e587bb1779406e50688a3140a24c4503891f066611641ff901a9eef20543ac8f769a5f2c6c6979072a15b179c5bb50a5a14a42a66e28b8aa14b0ccc2f78dc5157e28dc5858abd14fa) (ReplayFast.packedGroup 6 0x445c58e840b1f6630d4199914513f2384448f8ba906aa2a3c5da904517a240540878382982b16cc1e782611efe42641c78c149ea718b47a94c158b6609841e78f7f182a42665878b0d1fe711a48ab4c158b660ccc130840b079e3dfc60a8b8d08d23fcc48d8cd5125e32fc4ff83d910a217cc61a4ff388d226247f98b7d0666102c1e78f7f06aa2a3c0648b9d22a227cc65f884f212620527f9cb8d0666102c3128c351fe627e24c4cb8d0666102c1e78f7f174a300c4c48c3522aa246c4978cbf07b217cc4285035974a427c5d2898908163b2410081ff06660d5481e8ba5215e2e745c6846b08da2b1451e8a85186a15543158c39116a302448689c10ce2426481a911f20ca1ebc3a987c11d1542664f18a05102221343979104a06b24c484c4c158b660f3c1308f7f08d242e48ab8a3915022b048348b97182a246c66a8cbf13fe44d44284c15a2ae2b045408a392172456c5478b8f182a2bc489b8851140a33ec8924c15a2ae40d44f98cbf182940d68ab8ac1150228e485c9135206a20628adc333081611a48ab8a3915022b045bd862d186a27cc4978cbf07ae213c4288d3705d219bc88851578c3e19a461a8d8b10a135c63168c3513e632fc2ed8d7110a145365c090538f762e1252ec52b12de016c52e800c8b67414c58e91170b66414c5708a59175217bc199826108160f3c7bf914d2172455c48d8cd5183e24bc4ff83d907ae30d415f862f112e237c1c19159832202cc0a1515797160f3c7bf90b90666102c1aa915513f227cc708892f07b23e2405680db118e23641c1819102854556205833322a70d540649151986a453e30c85c2a29b414c8a2cba9208a45145e8514b846e1c428a2d145228f3e24580514588a63fac5b251418d821cdc376511b8326444a84cc0ad01620f6c4bb82e72255414e2d985ef079e09847bf9141161e11a469a83a907420e9c84c8ba49a6b2b1451e8a850666102c4c689f913e6247c4978cbf06aa0f6442788511a6e0584056911b032a34d24c6c333081630d42aa8ca70c6e05940b783d913170d5448f89328c6f18dc44b898a8da71b4c4c4d05313f11b4e5be840b215e2b1451e8333186a186485289330da605bc84f83548da71554199840b0c6e26244c6898b11b2016c81e82bf0f3e246c66a83db13da050c4088007001202dc3a086d311d145062d985ef04c20f3c7bf84692282451c8a25149802e264a8a3c38b1fa6206458c514594422aa4199840b217245144288a07140a247c67d89311d920d5461a83d907ae0aec0ed80ad0c5e22c445a889711de243446f820d02861e5c03d8298a28b42e45348aa90666102c337866d227e27e44f9891f125e32fc1aa83d907ae213c05690aaa2830f3c7bf838f2281450e00b89e6a28344f42f78333081642e4866912513f227cc48f892f197e328c764903d06aa2a3c1ec83d7109e214410080ad05d219bc0a188dd11be232c48580db05321f143bc890f116e001489b8ac912ce2b32892c333081630d430c913f10a242945034de586fa379465150b98666102c85c50cd8bde0ccc20591410bde0ccc2058c350c5e449489f8851140e281448f8e111262328c1ec90cd222545064fc89f3123e24bc65f8ca31d9240f41aa83d907ae213c4288201015a0ba4337814311ba237c465890b01b60a643bc890f116e001489b85e915b144fe34d8c34a27b0e3c199840b227a42e67af89f913e6247c49790b8a27b2af451a85ef0666102c89e8851140e281448f8e1119f624c41c18c3507b206443179112a27b29f455e8a350bde0ccc89a913b99f6438a89ccf5f180a264289bc66d0cde0ccc205913513f227cc48f892f197e0d541ec83d7109e032c85551358cda19bc199840b186a18bc6538c39116a30244e09135109e281c502891f1262444c1ec51358666102c3e682e90f860f5c3d78933123e2a3a653c333194d44ce0648358a26314dc27d512f9eee0d62896c20506b144ae3b98298a25303242e18a7ca24f170c5c3512595b2448e2f28ab8a243042c7bd511f9d9240f488ec2011849446627a85c0a2270ccc81e8355112e02b446f81428b6709842d98ba9163a444c88bc3a907420e9c5e88b651fd62c02889c62d186a27e448f83330816176c1aa8a8f17a203545da9015a02a2c022d9c261079e3dfc23485b3161e440c88991170666102c88c8851140e281448f8cfb06aa16ec61a51198666102c0ca83d912663fce48f8355151e3fca889d103161e17bc88c9117158a28f4199840b2236444c427511b8f862e8a88cd103161e2b1451e8a850bde445488bc3a1074e426288ac3330816444469b9113940e281448f8cfb126242a481e8c3507b218cc88488d911594446199840b116622e446f9111186a18cc31a88ad194f40f415f8ca71235444619989f913e6247c497910907b1440e587833308162e941d490af173a443c4f189e1126232fc1eb884f0ede0a443d991030f0e2e82887cba5209a2c3a2d9c333081618b461a89f3125e32fc1ec83d7109e214433785d9161227e42f7840b071e0ba448f83331d9240f41aa9109040216cc46f890f121644363bc8298a217035c1ac50078cda19bc803862d186a27e448f85ef0816176c54c8ad91812236c1c79109866642a41aa80d102851b3e1d483330816278c4f08cfb1ab624c461a90771d9242a41aa85550402)) (q (ReplayFast.packedGroup 6 0x2d8c22c83ff074221445038a05141a247c49888a31d920d5481e83d707b2463c24a8201027204fc1858eaa94171e644c48b990cd21b3c2d88bcb215a2bfc1e18f61140e282c48f8e111336013c5bb8599103611a41c790f722da2bfc52a8add066640f47f983829ec31e644c48b991ae319a48bc49898b621b3c1308879131235c45038a05141a247c4518f611f6a408e22c900787fe408a7dac5b110f22814503891f141a228c7b08a0b133628247448e1110560ccc5aa8a2d156a2bac3348469071e0e0c1c0902b207a08b45ad804f16a216643aa8ff3040e09548448fb50ff53fce07c833306ae3b2406480ab081204ac06d81b3119a1a9430e88969f6b1ecc3db87270dba2d727b0c93110560ccc5ca8a95149a2d7c22c83ff0742125c24a83551d920f641eb903d03760c2c05682011d57036c46389051116419414c4d7184c21b3c43c882b066630846b8845907fe0e8418b8851092a1994755894a9bb703e41c14d7184c21b3c43c882b079e2d543348f8e984320ac5ca8ddb16bd2f5622c885093130984367887913122834451918f184126261d38879131220ac1998851109e34dc334866f15022b045aa8b9507fe463c8b887c3129622cc48f88df1b7a0d540658142931321e422c8c208f331b3c2d883330bde11a43cc8989140e461c48f8e1116c642b457f83c3071e0e0c07c881b009e43dc0978e9b176526d628184de9313295456e8a9d0b6220ac1998851109e34dc332866f0ba203e48568aff071e0e0c87190f1183e24c481e8947214e2d8c1e18bcb136a206c3e187b721ee30245d98907040e2fac1ab86c721de0a6405683dc8f3311a42f786cf0b6220ac199826110f2190c5ea884f140e28248c3891f1d122d7c3cc85c3019226248b34bd58c8620ac19983cf0f662f54503891f071e45a25eac6431d9a2144332860d0c22170c2e0855909aa45cc07580e117aa055c04880891fee3b3a610c5e716a126264c48de106b1262612f87fb0b322d42203c333080e44b23ccc75516a11dc68bd860c8da72e1c3cc8ba48d9f1b3c58c8771071e2e94205882b06661b4c2348b871ae218b461a89f3125e32fc1ec83d7109e3ed442846d3974a2c644158c211fe62e5a367c77110563d845428a3d158a2c3c1d489890bde1b4c5be910f220611b423586ce931320ac81a89888da716c41d4882b0bde34d423686d29f6b0ba48034f61a0923ee42ed8f610ee23ed45028cfb186a187c8264fb59f72176c7b087711f6a19a4826d069184320ac23490b90b6220ac23490cc8ee330845038d3f0ee22c3c5d283a92099445e2c9852aa1cb1bf4852ca6b0f153ea653586f88ee330847d4877121ca2e1a3b8ca071a7e445c1d485db0ee13ea6415833322ca30844158fa923122c64852902b1775437e4828298a14b448457e8b19140e258c708891f06662f248529191009e2dd42cc846907020e0c07c85d10ba6140c2c385110d2e068c09580c901c20d5c4f381ff040e09643708bb121be148a8c8c38f163145ae310916a9d37032474d518f88b246361ff8d4ea31346247dc518b919e24628c4cc21140e34fc1d488110bca1d4c5b94fa99842281c69f8fa9163640465e783a920213ea66108a0712c6384448f83330c863ea458c8bc908d20e3c1c1838101f22dd42cc87550ba6170c2e0850301921384291825906ad461e41583a1203542963aa8b749f533ee4503864306660ea46f090a498430ccc7d48b0f174a0ea48bc866508d217445b580f90eae0e0c6108810a30b1edc5d151838dca20328c0d1730b8545e64158f8ca2d704e42fe454d8bfa15343014fa9a2d645e47d4517f8666356c4ba835901b6002409f852b0c053ea61e7882b1f5145f68b98614a2f706a430a5179a2d63ed62f2882b079e3ed28bbc1bf22eb22cc472517382ea02f4078516b980620ac1999165a2ca2c645e7846922d545c619983ff1a9e0f648b7c931129145ae3348b97071e43c48b5516d840e2eca8b2cc030bca2ddc2f286691f72199441583a908d22da4199864322d6184448d8135125e45928b5c64322d3170c06491679bc20d528b0c33322c145966f083d8982b08dc5dc4c03982a300a855c33306aa0f641eb80d1032a42aa8b1c5db172d16ce3d985b2a2c31024293515f8aaa30e28aec9070531456e14c83dc9b7b0ccc2048dbca1db0ccc87651378b660f5a88bc5db1615355e4f48c670e2130563cc8f608b670a443c34261879e09847bf85b3166e2c0c5948c15164e187c8828d57140e281470891369aaf2ca459386691f1930562d98261079e3dfc59b8aad144a2ca458185ef222e30545038a051c2224c489b862f0c620ce4234840d115a23646ab839b22b60e0a6abc33908d2355c206c40d057e0f5a6abcae708d218c43178aad144a22b446c881906720e2c1e18383164245646ab515ba2b220d41ec514588da11ac604513799f6205440c838b08d23f2c11b8b2d0eb235b45984c158b6609841e78f7f166e445c5948c150d363e3280bc339202d44d622c9098982b11a47c68f4b182a33ec64e9044a22f16cc882cb33213f40045944c238e8208dc6118810982b20dc206840f1829426620281bd092d411619c90e2a02b2abc00a8019002e275a60acb290cda19bc5568a6d144a30546048c390f4e2cc2549ca93101930563e18b308b6709842d98c15163a) (q (ReplayFast.packedGroup 6 0x21e45b28bcd062e0e841ff91711ab6252434f849aa2e32ea40678b1d10f22d945e6831707420ffc19983551d92032434e9169129638444b191530cca2c742e284e10b9a17445bc850301f21d542918259070945b645588b0a2cb190c2e040cf819e454e5c5894f8bb22de2067cb1d10f22d945e6831707fe033c6ad894914ed033e58e887916ca2f3418b83a107fe2b845508a5906660d5476480c904023bc47f38b9b0b8618648b48949128e253c49889751336454c0dd8139019e45ac35283d90b56164c22a84571819454e1d083ff1d920804199835515c22a8452c916522a545a653b8b1ca2a70e841ff9152a2cf06f406d51658b622a8452c85ad0b56224c4668b790bce036a4cfc8a3133d454e19989530bf623a42fe84d1027e153c88f513f8192171a89ec0ab020144e636a87669f53095c7d48bd0a267081c7bb8356a25b0b841364fa984ae415a778c6430b8534d68ba81c08d9f03e4760425784ae09843678ef1174e2c3c4158ba308d234d4896884f0f6e2e843dd8b9f0dba1ecc3d08b9d0f0e424c7d4512d96fa102c5628a3d0666281c502891f19f624c461a83d907ae103431286330c6a1e443d08291171a225c45a8ba1173a44ae46f890d0dae30a43c58537201e07fc1ac80d10b6a050c487807b2243079c8954d35871e44842d8840b10560ccc69a898b227630d24c5c3330c3217cc2e183d90192262a892c91f06a944862d8840b158a28f4542882b066621445038a05123e33ec4988c35081a0f641eb87a70f221e840b28637116222d402d8ba1173a22b409f85f5119624344b786d7121e079c14c888b00fe1b2c5cf87590df207fc64783a722fd226e45a890d08160ccc44d511b8f422e72778cb0f158a2a144158333079e21e45ab8ba308b20ffc1d08ef1129625244a3891f126232fc81e8ec907b20f5c42891099a6e213c100819505d215b660487b722b9095e12b856d16161e662ec8b088adb095c3cc8469162e20ac8ab8a6914422aa4199910910a234dc42786650cde1f0c3db87bb0b9a174445e8b151626144407c88f50dba2034061899303ae08fc1c4856d221f33ec493510994422aa42058333140e281448f8cfb126230d47af83d907ae103430c862f0f221e844588897116a23bc46f890d2212050c00380ad041a0d62884c07b0532170c0ed9132a2071cbc37b42578f32095c234882b0666440c3168c3519f60e3c87151039056455c89e8b7a980b301461a50ed874e36c2866cc0506a942fe2ee8abca17329f485bc5d914f1429e3e08b729a07141c388489b991e446c85342578f3220cc130825711051a863e78507113634e212bc79904ae19bc334840b10560ccc3508469071e44fc85c89f913e6247c708892f06aa0e0c1ec80ad0202340c8ac50ab8f422bd281ac02700520d62350c66f0cd2102c4158333074e44e46108469227e27e44f9891f125e0d54647903d07b20f5c06582010286237c4858cbf109e1f0c3db829884c7179c53c425f8c3e30d212bc6cf0f32102c415903522f2281c5028a09123e381c67d89311d1230d47af86190c5e095c415840b0f521e4461a862f0c323d7c1998469224a0f5c2e180c906b2098c12f90ab0f761a82855c6190b8603241ac82010052101c350c6a10ff5101e14887b30f860a6448688b515a23bf456642578666293456a8afb0786170c064840706aa0d6445a826304ae081c4e08baf0f5e374440d87591771429e1ed8201053141363d08b6ca0931e845d550358f32102c19983a722f2281c502891f19f6454a80dc0c9229d2a4e3ac8a929fe71d6440d4c218bce2dca48bc7a10f762eaa3ccc6cf10560ccc130879916362aa45348879160e11641ff89171616308433286690cda174407c838d21c60e0c6ad8931125a42a48558a0d109d3ed61d190ec984321e458383ff08b229a45108aa910560ccc4288a07140a24c44ba83d70522308458685a50c36243c2fd82930d7e14943c58b1498432c1c5348a21155217bc1c68c209d5704bc098817b03a9308619983ff105611644288a0512620f5c50688a3140e247c76490bd057642fa48bc79916360f3c48b86650cd22c3432185d10c22170c0d280c122e603ac0ab49178b621e6413086cf163621e4583845914d228844158851140e2814506891f1146463c48b8b0d066620ac1ff845912620f6409f813907ae0e3470b8ec906aa0b940f082bb1d55245e41585b10bde0e3480d47998d9e09843cc89171712282e2ec8b76922f20ac1998879122e282c7b0845907fe0e8418b8495129625244a3891f126232fc1aa8ec9207a0f64428884f1a6e058410081950cd21f0c3db8a81158242dc6044a0b90560ccc5c28b95152a293456a8b5f184219a42d2861b08b20ffc5028977126225d435f83d7052617ec1488bc10a4a1e2a48bc5ef1416281c5028a0d1262228c48b90231ec1245e48f882b06662e1454a8a4d16be11641ff83a1217a12541aa8ec907b20f5c81e830b015a080448b9108941717bc415833314163ed43378f6108b20ffc1d08317109e12543e187b71296252448f8931207a0d5476483d907ae02b40b0820119213ed6415885108b23d8682a8b52941717bc4158333170a2a5456a8b5f08b20ffc1d08851109e34dc8718d5b126242a4855498983fe38f23ccc82b066616c43cc8989153a29545cc86691416) (ReplayFast.packedGroup 6 0x422e84688770dd2422a846c3a122b5422e415908b102941ee2f08b52a073193481c4dbd90562d7c22c83ff074221445038a0d123e3844451907a91cf0bb412c88e71b7a42345d9820710fa20ac1998469071e3e34503891f1c220d5c1c18819019203e41e18aff01aa2e242e185c51f8e192c27d508d90fa11a41c790f7102936f66de8d9b10fa45e4503908d0eee36a2846ca331486081c50c8a130046247c49491b10f46321c1c7919a9b7b45e443e91a9140e384448f8a0522fe1ba443e9197091a20ac8708795205620ac1998acd148a2a345c8879320ca11a41c783831f96423407d822f1b7a3092870c82b21c1465e43e8966a2ff21f486491a6a1c340ac5db48e790fa2f2c56b8a4f1b510bb6415833304b21a641768b19162e45fc5838fd508b20ffc473884f0f661edc3dd8b1516261b743c38b0905221d441eb90e11021239e1ff8333140e2814506891f1a7e24c44518db906aa2fbc1eb83d9092e076c15d81610312045410681c111ce23c28bfc2ed1636404412c510994462aac6d450778d0619fc85d501194462aac52b49bf9622132e3c78b1485db0bb48cb882b0666132a35cd10923290bb6176833304b2468c35c8bcf20222ddc8cc83a913c2199460f85eb15fe073c35b86bb0abe11a41c1859f01f215ec2ea46b984b226fc35c919ea0a340f4854917e8d730ea43a98a9713d2345c35c91b713c232fc4f1882b20a246947a583a9152e41444f08cbf237615dc8df86730bbe41da857c03500722a24103826aa0ef0ea43a98a9713d2345c8db89e31ab641dc1998ca316fe29f48578c09081245fa8dfd0510bbe46a45bd51a58666356c6518d5314f22db45b382070f460d5c2db919b12ed41461d4864d20a11ae633291a507522a5c4f08cbf20ce1ae28dec09f013a1fea35cc6650d72469c821cb710bbe2e0a35cc64d2086028c05386b8a087469c5259042a37720ac23591b98f86213a8dbd0eb040e2b224dfc259137e467a8dac17b0d79410e3269042937f20ac1d489bf152d46ce2ef8b6ca34f295c36b91a68eef1ddc8d251b1805e00cc51b864d0b911dde05180a70eee1af28d7c5df1709466e36286c7233546b632685c2a35717ac57d51a98c7a20ea8d3c03100661bf28d2c0a3014e1aea453c8a70091468e5e591a1949e2b5c52b519f94a62b6c52b519d8c7a19dc35b510b86661024885519b866640f48548357185b30b44565051a0a23ff4857505194862b2c68042ed90560ccc12c82ed232e132e265919b233a2a6456c8b6108b241428cec66506662a5c4f08c1f08d23aa28cdd19710560ccc5e48a95149a2b545af8b7308b20ffc3ab881113c627846ad8931197e40f46dc835507b20f5c69b884f04020654056816105d202044598c09111a243446f829920ca050a265d19710560f3c265915b16c22a5c86d89e0a2b720ac22c9195205a2142265c82b17922d7c5b9875709950bb6415833310f62a7456e8bcf179640445bb83a913c627846ad8931183e32fc81e91990bd611a41c18fcb1e9608bc69b819905da1edc0408fe5121a02cc8ad5199a022278465f9178a32f0ea41d08b60a0a341441ff9109929625244a3891f126232fc81e8ec907b244241eb519587fe413a8c9cb5314fe2dfa8c8cb5514fe2e3a8c3c7fb07fa0c2425d505196c20ffc82851318d46125a12cd187019e2cdc4158aad14da28945948b0316620964332866f0cda2c8c3aa859908d23dac45c8d6d13e632fc42787b30f6e1eec5978b2d0dba179c57385cd0ba214442898105020640544eb82ab0f0d3dae3e1830d232135b63d482610f4e22b2130c631081e20da12cc261230e20cc44180cf1662096459b882b16522c0c5918755232621445038e111c0e35b43d08b2b0bce2b9c1e1881b0eb22cb411b87110e1a140c40285d301f20e226b6c82b166221445028cfb16522c8c3d987b70f762cbc59686dd0bce2b9c1e185d9164a206c3ac8d6d1ed618642e08bfd22621e128c9c0cf08d22cda8c4c5e715cd2726235846d1132400c4e4879f0fa5461e0678b3710562ca45818261166a096443c8b211662116418b91870cca19a45938b230eaa16648c491919d1e213a8c4cb31166e1ecc3db87bb165e2cb436e8785101a14fc2e880c313ae07e43c3518796062c84594839508b220ac4288a0d114628247448b03062e2ab45368a25092a12642018401036e2c8c3aa85990ff61ecc3e187b70f761f045978b2d18121b743c38c3914d61e8c84d8b2aa2ff1e8c61c517b875a06f424c42318d9a08c438651758b8245c626a91058ab213ea12cd105019f095c12c80cea2d31e845da4259963a0e3c12c514f8bb22ea24ccc9990d49096612c9079976a3ea63d08bcc84b32c7482b8bd115c62ea452d833304b2246c66a8c1f13fe30d430c8fb30c5a2e2c5bc85c30bce170458084f509ee038407589df00de1b6c10c86f90eb22f345df8791178e0a943c5853d0a2a08dc7a385d284b32ea48a9840b06660d540648c8f163a2ea45bc8fa90cca1a7434d85c5186a13844fc85d11c22258c2e680f90a060e1412d82590a453ea658e8c8f08160ccc1aa80c9009e3ea45b2914f186a27e44ff8e11114645a422990789f53415c5e8840b06660d540648b7917522f342cc85e7229e2c0461a83c3026627f40d9899b0d49033e12b826117a63ea45d480cf163a)))) (q (q (ReplayFast.packedGroup 6 0xccc1e8908d08d221445038a051412247c67d89311d1240d461a87a907ae0f643d387a10f2205942b6838f080d15b6415807100e601d455a8ac910fa40ac4b388c0880f247c199840b06aa323c10081ff02ca40d4698882b0d32225c45a8c39119a24344b9829900f601fc3e1830d05ca444c31285f511ce243c35f84070e5e1fec13680450b35101e37c881510fa2d621e8c40b10560ccc34c8a95149a2b542348851140e281467d8931186a10341eb83d9071e05942aa88b5138222c448f840b06662a3c64783550f5e08040568773112238fc863863684b70bb412c86b9071e11a412d840715b22a64528840b10560ccc1e886710ce636c44fc89f3123e24bc65f8c8f207a0f5c8dd884f040215b26d8c6730ce2102c4158333186a1ea42f986290c560f6461c8935181228348dd43d184b6101c56c8a9914a2102c1998b9707a227e44f9891f1b1a0d545c38da9819236f21e8c25b080e2b6454c8a51081620ac1998699186a26343d386351b1a246c1e8819503320f6475f893287a3102c4158333222a444c1e891ba9b1b102c4158333125e32fc1ec91bb1a6e0654888489b8f222f0a203c40b10560ccc1d48753152e278c4f489e119f6356c4988e89197e30d43d4903506a646ec8b087a70f22080444d83d7109e1eec203489ba2c20ccc20590351056212c8de88ad113624142f9910686170f5c3b7884e84b72f241d48ad5149a2a54205882b06661a64234825b123633544978cbf13fe0f5c1ec884f186a0ba40ca85f3222a263212dcbc908d20ea42058ad5152a0ccc1aa80c906162e141d4840b06660d4c12d840b07520ccc1aa80d121da20ac4278d371b1a30d44fc8e1121f936361d48c518666102c561c5bb06a90c2e1d4830a947717ac5b946b985da102c415833304b21a6435c846910a2281c5028d31123e34fc67d8931186a1ea41eb83d90f4e1e441c781650666102c81a882b191e0d5454b81ff04022b647b68bc3187222b444b86d712e6241446686f905321cbc03d807f061a3dac17291130b3609b4312804511cd2726314862b2005240649a89fe91cf04fc09c80da8ef3240429146b990562f2454a8a4d15aa0ea435c8b850ef2246c66a8cbf13fe27b4428884d186a204431a86330eae1d0485389c88ef30ea44158c8f08d23e3412dca071c2234fc7e5825b10211ae61d4840b06661ae41aa80c90617170c30c8c3516e627e43ab830a8d730ea466a89ed10220c463ab8b72861734fc40842ed84b20bb41858b1b162e0c44332887714d22aa441583330d32404458391a908b20ffc64e8b0d0ce219cc3bc8b0b0b4a1ae448d8d5b125e32fc474894907ae46ec42781e7092a30243db831522b91ae61ff845914d22aa4415833306aa42a406a80d10d7238447f28383109e040450688d7114622cc18784948d7311644a58a07092e46ec69a433f874636c2188c311160e0ffc22c882b06662144502893107b228344518a071c22247c43b8699193a0d5424b80c902c202b40c491ad161603540e088e111a24342188c87722110c2e176882b066609644738a3b06162a7456e8bcb16c611641ff83a10d710c2e18588770cca20ac8d48c9d0622248448d8d5b18a2254c65f89492376334c5168ab514ea2d5456186710ce62d6460482070e921e3c4b5877916a616943d1833f001204fc2958fdf0c011de643b864d235a17443bc811b0d6d334e22c9194958721dc4b391a9193a0c4448d8cbf10562b0c5ad477990ee19348d685d10d6e02ec0bd80f0862321dc4158333062219c4339877919a6464c6c6845907fe29fc8ca835521da2a24564894b128e03447088cbf1fca213a6c6c33319462ad453a8b59040e41441ab88d31812451406a80d1020226748dd4cd38666334c1ff8355019246b2669cb591d3646b23bcc6730ce240f443b882b0666259c6c68cd30b4a36a422c83ff232a3b244a58949128e08044878931197e0f5c8dd884f0ef21eec14c8a8d159a42d26d4c96710562d6c3dd84692049334e4158b53170211648ca87bb19a6251a6c6c33310ee40e2188c82b16aa464422c919512ce251c6c68b9086172d7c1d083ff08b22b5454a887710560ccc8d48b950ce219cc185891b1ab624bc65f894907ae0f6442784950bee0ba418888e918121de40f3915c861721dc1d083ff15aa293454a833314fe3b241aa8baf0402259c81c8bb9170a16940688a67046e0c2c7e58c09124e22343658976947721f451d8bcb1b522ecc10390aea1c31adc35d855f0af6167a857c87d0cca20ac1998feb10322bfc1c58469215e43568788356a15f032406a8b890b9a422e2e185c50c96420626984fa9b7b18e42e14da99056259c5de8469071e43d251dd1a1071e0ccc6de8a3b140e247c8454a3b866621f4407882b1b7a11a46f28777237634dc84082070e9228ec339908b1242246c6288d17183e43ac8578383181236a443e91b121a6169407d833ea11721f43bb9081040e0d5c6d490d5236128ee840820706661a6451d89211236345c60f90eb215e0e0c0cc89949477420451d820707fa3b2251dcda9107e18f451d5081948636a26dec87d193a21f44b387771b7a281c70884691f9608dc5238a569b7b45fc8338f4b19f21eec3ac8bb691cf0bb412c88e71b7a2f2c8468b629b7b36f4846887710560f3c8458b59040e3e3c503838f2101) (ReplayFast.packedGroup 6 0x3c008801323ce2a7c1ae89f7087627c441283fd1db228dc8e18a3f0c5a20dc4f9892f197e019c03186631f1a3bdc3328669026a18444c1435da336289c8f38a9f06820194031848d08960d746658a3e86bb466c51391e7153e0d040318065091a112c1ae8a5b145620ac0098011001e008476c8a37065e284c01191e9144647443ae872f0ebe268c5218a330d821eec2748f4b140e1e944948e07121e1bb479191eba10e23ac10551e9a336289c8f38a9f0682018c032848d08960d7452d8a2b1056114c1fe8ed9146e0cbc50c8a13072a0c5c24a894b1292251c7088931197e0e0c1ec8f4b1a6e3bfc05985dd1fc9479e8cd8a270026004400791e5877a27148f1ced9146e47862f08a32a337466c51951d980c600bc01691c0a39704140ea519b9db228dc00780110026466c4f891cb10ee47628eec6c50d8e222a8e8c065005a00c4145828f05ea0caa8e5c81500263b644058067006246845198ed9146e472c5278a331db228dc0078011002647748e891df878a20628eeca331db228dc374800f0022004c8cd89f10eca0d34405806500c6004c0088067001e1e3c4ee883b107a11141f287870f161f5c2a0863d23b1476e11b8266a3b3176451f51cb8bc2434a8cdd1cb1db2466a8ebc0910a2936963408da4a3ab218c8e9c6950d2611ec04a51d18bc227128e7c7ad239b1b143638c24a397290c8e4c0130022003c27551c78f4227c28e2c31714ed470e43e8d5ca38304cc09791bf833e07528d4c0130022003c3ac91a59486468e3c78020a343403c521519f88f221cc43244eb8f420082272c4eb09ca30928cdc80b0026019c018900ea33300843d08a42a32b1e8437e8a42a32723a44f9519183aa06748ad8610a2ff21e441d4f6f8b0618521aecf6f06ba45764358818a2b7068c0ea515581da0dc28a2c3fd06e944ae220844300dd322641e883b0882110c64449ab907a20ec37c81831355447e1c19115925a2022888cba90bba2e2a884c2d702ee113a883c3f505a20fea87ec4051fe143de18b87530ff543d640680bf068e010a868c80506a542d60d181d0a15f2f8c4188b40a14f2094846cbe3168141465638017002a27ba19ac6c7066a25da81ec03b1872400a6d2cda50b99230e1da88c2a07321cc7f5503590ea3d92815c1a50211404636f86e113b9400e2b98fdf833630227ebc38305d60e127b5c0cb066e0d5268ec5c30b8a060c68e4c338d9230ca75fc6f50ac53a6e3a688109c7f19343594de5802e006401f4db1839e04ca6c6c6711a7133f62f08b7499a733ec6ad9154994f33f461a4c9b8ba2174c2c38d4098a31734549c5891a8127062f58b66931b19c4426498b8b4a17f24b9c0bb01e10f461e88afe8adb278c40843d18bd62dda176c64d0c722e620f3c25905da01f458b846903cd0ba646a83d683cf20ac0f382e916320f442d88a211552102c1998a07140a247c67d8931186a1ea41eb83d90c4a18cc31a87a10f220a445868897116a2c448958b1485d3079c5348aa9081620ac199856d12e627e44f9891f1a7e24bc65f83d707b246ec69b8195181223b4174497394d22884554840b066630d43d486330c6a30e44b9891f1fa62b0a4b9c82b1266281c1ec91bb1a6e065460446b998de0d522b6c1e714422aa4205882b066621445038a05123e34fc67d8931186a1ea41eb86330c6a22d447882e99fa61ae20f3ca6914422aa4415869905d22c640f3856d140a0f4642787b30f6e1eec58a83d1162523560ed82bb05310f4636e87a115262c420f3ca211552102c415833310a2281c502891f19f624c461a87a907ae0f640b287a70f4218dc44b88b50bea2334478890f03ce08346478359022e239a174ca6914422aa4415869905d22144427856d13c60f4235ccbef06a6076c15d820c87a31fb481442e988160ccc5038a05123e33ec4988c350f520f5c1ec87a70f42059444b88b50c6e233447885f5121e079c106835306b20eac473425b83be083203ec2ed04b2096c1e882e908d20e3c03e456d881620ac1998cfb126230d43d48db107b21e9c0b2863680fb1ae42b68973081620ac199807d11aa15b44b9898d1236262a4c6cc350c6a20ac3d48633116a243420587910c4a0ccc4978cbf1b1a0f5c8dd80030531262e2b68c51186901f6415807d00f201fc33891148adb25cc35c856c92e7203c1998de48d731e844158ac90d722b344b3875910fa2ad4669894b0daa247c8138c8e8d731cf43dd8c9b237915b6205882b06661a642b686b911ab27e44f9891f1c2224bc65f8c8f207a0f5c1ec91bb109e08040ca87b705322434040803707051ae6205882b186a26346d8898b14f915b641586711a6e362c4c644079b5a2032185c87d1fd50ba61e8846915aa293454a8407071e102c4158333061627e44f9891f125e32fc6478355207a0f5c1ec884f1a6e0804068819505d222f40408891121a2352185c40b10560ccc61a86330c6a329c45a8c3913820c2c3d78a8f123624bc65f83d707b2213c69b819505d23022185c82b06660c2c48f90c706aa034488f430b905624cc503830a880f0e3c5c28ad5149a2a54205882b06661a6420389f913e6247c4978cbf191e0d5481e83d707b2213c69b8201019202b40ca82e9117a02044488dbd121a2e5414c85f71fad101e5c28ad5149a102c4158c35131626321e8c40b1056)) (q (ReplayFast.packedGroup 6 0xc146358a470fbe02542cf81c51d0948ae20a845f06620e345038a0d2453247c70888a306a60e0412a9223882a125288ec20522394076209901ca43f06cc0954dbb871a114c6dd521d85fe02543ed82b2a4371edc759521990a234dc4ca51f59db248728f9c0f919d146962bf80949457033c517835d00c6004c008800f08a2114c22f898514b621ac43188650d161a4c34a85bb9f6e025417f83fa8843206440a875f078d033e008800f0026288c0678a530026003c00889db0bb2178451f85bb143d033e067835d005e00c42108a27084a0dd224fc2490e59108624f8a5b019e004c008800f1456264c21091a51485478630c8836a3ab1f2c45c51a5806600c48d28a470daa1bf28d2c393127a20444f48c670066004c008800f006208dc6e88c5a927b00cc018872f0e824692210c3cf2392081c3a68393066220444f18d5b06ae0d4c0b6848d1432008c1658421127a22d43d18a4ea3a711c41c1819910a1471e0568140a33747d451f511388e203f41c14a2ba22628aa8ccc5e513b5444e01980130022003c01880210f42290c3c88c5ba1622772515c0cf0026004400789f1145627140078011002627c42158c5b0bd228fa869c6430b8d316e0078011002627c443d8c5a9ff3108449dc8971275316e41f864d243928ae1c980130022003c0108a2b1b3e2042515c3bf005e00b409789e1183e0efc8898a3f019e10ac1c9833106ba0194031802d0022003c01880f907060e14228822d07ea0fcc14281a505e6056415980950d1214f430686432455033e0678a2b0026004400789e713e2004c008800f2446276a515c00f0022004c06789f1145628fc62d85dd1445316e00780110026033c4f8887921a528ae8d88011001e004c2dd91e1138916ee1e19112819f28ac24f80cf0b76289c7fc8c5b14a53fe624f85bb144e0d7401780130022003c01883731db20ed48cd8a369dbf20ac2348339197e307c7fc8f8c8b77296c415846906722864509802308163b7c2dd83551236247c65f8c1f125e27e47a48f8d1a6e0e0c7aa83d9081a30d40cc88b90aaa059445645bb881620ac23483391432284c2dd8c351b5e27e44f98e11197e24bc1c18d3707b202ac08781911fc916ee0098011001e18642dd91f2a22700bc0168db09dbf00bc016838b072236c450f40cf893e28ac0098011001e28fc76f89d7019e486452983c11e86466276fc35d005e004c008800f0062316c1b989e7076a17a44e2449fa226474c24f449d86e612741ba449f801e004400991d513e2444c24f835d00c648a44f3921f245a21d48e3802113ae367c40889e319f6486c4c2922f13063edc76f88231be20fd2917c68b222548b624f8862a457176c51b522990e6218a8eac49f222621bc8ea5113893e444a910c791004148762f18a36a227444c43052198026004400791f0a227004400780132432275c43989e70042487c6cf881113c6278467d8d5b1262307c8898868a43728fc0098011001e176c61a8a030c323b32889c0130022003c43789f110ea28fc1988a19005a008c018845108f2129c2548381070628ac116840b104a30d4130828507b218bc30f89930322444a90cc35d005e00c41b98375238e12744335217912e24ec20f51c786ba00bc018837309620dd26cfc72f006600c43a287391b3d469637d8a469adb20946b64c5b86ba00bc018921c893f127c34a847d011e02441ae80130022003c432886f13e200848d287e718b635f452151a58faa1e445254c5b80260044007886f238d127e3d9849f05fe11ec3ee87e1234a485c009800f0022268c0108a4b0d92486c4f38739243e316c0098011001e486290dc0130022003c4398865243347fc51152179496486c90c92170026003c00889a3004200cc01886ff0e5e488439786c9243e489e408922591d22782910ca531a0a484c4c951a5893e1f748d2521986ba004c008800f104220bc4f89225130947fe0098011001e16948ff4d21846e0e746908a96893f004404a858b0fbe1f6c12892190026004400780211346292c3d9921b093d31ae11b922118d5489623c842b07e5488e2ef85e5236228fa90fc35d07160e4c90f522186ba0e2c1c7921f9f0a289a24fc6c9006600b40098011001e00c437f872f0f2227c441e842b0876219451589d708a2127c24e8285132608dc1c7870d18d23f2a90ec3b706e5485e0098011001e0ce490b84791309486e52580130022003c010886f0f2227c290cc0950fb6469652580130022003c8d2521786ba004c008800f06720cc44c28a27242b10941f952138f6a1b24677521185f20ca285ec4572179483e415846d192d483643d883ca4173cdc3fd51efa3de125a904c49902d21252903c86d10c148166f08494a407378424b52018026004400786c30d8227743ea8a46a1f3080c87c51ff8d16260a8fec325060d47ee33d8864a32b00cc0189194841308242088352a3f311bc7aa884ea3ef0ab43c351f58026004400786190c5a47ce7668a02a3e3176c51151ef836603e4017802d022204ac50f51ed88be0e0273cc82b1cf10d760098011001e0d7451151e9903e36ca8f3c5db147d47460d781a907ed04a6017802d038a06ac094519b8bc627121aec0130022003c1ae8a9f93ce177c4ed4a239db2280a1aed1e700260044007835d13ee288c7638a5a9447466c51383411456) (q (ReplayFast.packedGroup 6 0x3b361c983311dde2042756c3b31d5915ae2b58fde9d0b1ecc3dd8a9b1345372e1b883750776089a6cfc6dd0e59295e0078a56991b078411f4c5b846a439c3864c05980a323a612c6dd0fb247da561c7d510c52a7e43b881494b71a342e84a538a2a175a527c67310a1292e20e80d306b5291e43f84be94871f147594a3f88c630ea51bc879102d28ce3068a2f8b161e12513c7db0d1e21a250fc18d031e214250dc2f7065524f64d787fa84970c0c125435d99f62522019c821106d00c60e386b480470bac011402f83c607641a9402385be1252009c33d0b5225da008c0ab1849003e5278033001e00440098023144e0ce44c2802f148e27c2017c35d005e00c4067c43106e900ce0118a27019e28bc1ae8033005e004c008800f0062286c229898514660dd41fe843113e2466c49e88372392208462d8a42927b28cc0118a27001e004c008835d005e00c476c8a37147e0dcc50f89f91a7e24f452983bd0bba2712519c0cf145e286c22f8a5b001e004c0088a3310da27c40108a478026004400787910f4246544ee86d7148528ce50d80cf145e117c52d84511ec9288e41089d89437286c50fc023144e0d741c58f849437008c51380cf145e0d7401780130022003c0188a1f1c2224b44a589ed127a286c5294a1f802600440078a23129634fc51989e7127b008c513835d005e004c008800f00620dcc8fa8a1f0772264c408874d127a290a519c023144e0d7401780130022003c01891e506e528ae3128823106d288e1c18023144e033c517835d005e00c41ba83fd23dd286e1b9837507760ff44c98495062e293a50cd145092d202618b85b78b321fea160c0f9243d0196208835300c70b0424a402d8c5a30d2011c0cf23c6287c0118065020a018c017802d012b04ac8ad85d080cb004c008800f1446033c517806514b6117c011806303aa478c50f8331071a0d74017802d0026004400780950ffa209c4ee85b7101a35f48ec812b0dba290c1e280f91346264c1c18737040e249c6a98c8713b516de0118a3f002600440078a1a812b003c0088013019e28bc0328a5b08be008c51f806303aa478c50f8331071a00bc016812b01f20e0c4938e11140e214442786651436354c067802323c6287c8ec8a5b06620d740098011001e0f1440685cd13261afc2818977012a27746be86dd1486268c10387370b6e323204ac7b7149d01961ae91e3143e033c011806303aa01944068033005e00b409585c501f2172c51b800f00260044032868b1306008c51f861b23fe1afc349809500c63edc0678a2f06ba202450c898508fe31ac1fd8a4b0dce0bfc17d872b2352286e2ed89e694330cc41c684531062447a404c6bf001e004c00880650d16260c19880cf145e0e3450c86d50dae27e44d18a4b105a36cc404897713e224b44f18383004228ac5fc89e694331afc36b8a4b105a243a032c06514362864529886b1d8a219461885cc94333b6451b802323cd284e8b680468fef23bc10640678ae61c2a032c0cf0046018c0ea834d00ca004c008800f13e2113c50c80cf004628fc8f18a1f005e00b40098011001e476409580f900ce47c44f34067819e28bc20a91e3143e0cc41c680130022003c1e28993070638444a5904f0041008e0328063069a033c033844f0046296c34091e3143e284c3fb8a19819e28bc1ae806500260044007845108a626141f9921d10d1284e017802d038a041409547f7801e004c008802314b61a040678a2f00ce27c420a91e3143e0cc41c68a1b1426208c4c18d590b9a03e408283831c2224b44a589ed092a1fdc4308c311ec91fde0098011001e21c44f380210fee2042509c331019e28bc1c6800f0022004c03389f1082a008c52d8ce901f20e0c76089270c32356c7668ac3146d223e4a48cfb1b65008e0678a2f001e0044009806713e210548f18a1f06620e3450c8a13005e00b422f881f00460e0c07c812b0366125c4a58947123e32fc1aa884f1a6e474c356c0ab1fc9008e40f84151432284c01189271c2233ec6ad894b140e47a41a99223092e21444278d37059215540b582e3031e30ea033d1e3143e003c00980110662033c517838d005e00b40338a5b08be28cc3328677130620a452386ad1b1e223c0954a4780ce296c0078013002228cc33b8983105219940678a2f08be478c50f8331071a00bc0168d8f140e283470888a3070603e409581b30d523ff424b4a33819e28bc0338a5b08be478c50f800f00260044198838d005e00b4519887713ce00846cf881113c227b460f88a3070603e409581b30d62480a519c0cf145e019c52d845f23c6287c8d8800f00260044198838d0ba203e41c1892b18ce17342818a3313462a7c1ae80130022003c40c83c5102a20344c9872f0d7e372a519c35d1466177c52988150e2e20322ddc8f5047d04a6182848880cf478c50f800f0026004401791ad06621a04436886110ca16ec182806713ce04a45238123020a469435d4a47943600bc016812b0baa07146184129860a478c50f800f0026004419880cf145e0e34017802d025e04a407c809507061f7c010892d134627b45fc406780260044033800f0062320c1e28993148e1afc90091a08b77033c517835d00c6004c008800f08a2114c4328863130a1a14343867b0b7531ae156847f07f5291e43888150e5e019c43088650f66) (ReplayFast.packedGroup 6 0x26a6053848d108e1ba404b80a501460284042805f010e1dfc4d48aaf154e0f14099926f190a3324441875d0fd61e3c569878710860db421890f305092abe37489a91c162afa500c7c30ff526a63bf80a50142021402f80610b82170c27d801f09a6174c72b8e3b103608ac3ae82510509029e0538aba8eef05ac24b45cf81920d540768aae814f3e345fe877724da2afc6408adf010a020c043926915b62b5c053838b24c22a9c732901510360e8450040a78146173c053926d157e49a456d86b50cca320456f881f13522ff40428083010e170c064884d140e247c92a85cf24da2afc2e185c1012e021c03080e71c76174c6a084d312f613ec10d909a94032aac3af8a00a4d3320456f881f13522ff42e7926d157e029c05180850106021c1cc86b50cca2134503891f0bd62a9c2e180c901da495680a8db7882a2986198835493531ddc4d48ad314c22b6c4388db694c332045fe848d0eee203c934888093531ecc53080970f0a44142e7926d135129869368abf0f66173c043925514c217027c6d26915c52ff63bb85cf24da2afc6408adf012e029c0518ab710ea21f45718adb15ae207c3a886b524aa1994724881113c232fc4268de31f1a1ecc5698ab317fa203293cc62b0c5230e25fec5cf24da2afc04b808700c23d9c1a485c117fa25ea93bc7eb0f0d173e9368abf0c72173a936d26d156e1ddc43e8dfca4eb1064939c635106d49c6451849a9bfb37f456d526da4d22b8c22f80a319022b7c9348ae30efe029c35a8665103e2144502897519f649b2937c0a3014201740998131017603d2936c0a30efe029c35a866524d22b8c6408adf091a207c0428083010e19dc2448ff50c4a28ac6d988fd13160ff45578ab3026a393a644c30f191149ae11691a0a4d3029c051877f24cf1a0435a52658dee1bf413e87669beb37d42fd52638eb2205a930c0a501420e2c1d683a315562abc3d08acb04421d7c147525f8f8611bc7a4525d84360dd292dc7d11e9128065008acaa4a71d546c3c045075a361a752c0970c2220341a08ea49ccf03cc1ba4c81814e028c929877710ee21b456d8c811ccd496629f860c9a5b20ac22c8d2ca4af330475948e191c20702733c87b156e2b8c22f8e66a4ab029c05186770d69494e31e85ce9ccf2b8c43d8ab715ae494c5038d3f0732399a929c097010a020c0438de310a22154569882b10521ecc5598ff50f0e18f442183e91a1d494604b880ca49f136c28a524d8876210a862c2c5092920fe436883ea0c31fc49024eaf8c86173a04bc77f012d39060aa83f8812f2aec04b8adb00c2177c2f58abf154e17042e180e109ae490c36d897a9353170455f409795ae26a43bf8097157e170426b85c3010e1b5436d851512f602ec2e94e1b86ba125a567c6970ba1025e04b8ad6940321dc5004a5f89ae13fa04bc09713532b2c70d877f010a020c04387a10f1e2b7c569887910ee21ac42186dd0dca1b8c55b8ac715c60ff4567897b1d5e26a450a8c67141239e45598a5f0cca19a462f8ff494bf1b94371897b101602140418087109a215441484511fea055475886149353140c2e685d30cca040c553845f072e06f44a88854812f2b5c36b8ad3012e26a250bc1550c29025e70d8e41103621e443b886b156e2b1c5718a171556025c55d4a1787161dfc0428083010e0eec1e29015154e117c1988de12189025e2cc86d5159e1cec36b8ad30f6a1b6c36c897b01521afc52f8097142e0c5c3fd89cf1396381c65f8dd70e1a378c28285070cde4182720c6d5159e1b5c56987b50d7e1cbc3af8abb1556390456f887910ee2adc563924b862e16643fd89cf2493381c6fd4e1b8efe386c36b8ad315ae20ec4d44e1b8eee2b1c3bf80612486170470d52479c12213a922c83b15bd390636b8e40a487135c27d524197fe13ea91fc0ed0b8548f6376880506ad48ee27987850b12137a78dc4311e3544165ff9104a4732d3c7618b46a46f06046d1801d01e545be229833914ee45bc1eb523586820dbc919c42d085e01ba918c47f0fba21a2917c2e1237148b63ae8cc8a43f20dc3d3840f11594876182848b01221fa2901c6db0df9480634681510c2138de2d58e36a3ff0d048aa51f790763bac8fac433107947c61228726a3df11f443251e790de47963f0847b10c5478e4398d06a3b306b408450d7a1ae1a6c41b50d793fe228c86b51c986860d147cf42e3909e34dc50f82e3181146c65b18ee11699004e009833b112146a602d89c30f5d469637590d099ef11a47a583810f6633da7b7cf6f0c2127165538017003200544e251a186620e341c0519b8f6a2cba8cacb03165a2cc45908ff1163d322618a8c3a801f003c644512b801e44aa83bc00f20ed37960078de49a03003c68049ab801e26aa68ec00f1a3943d600790f4a177003c85d4da7801e369a045c00f011502260078088807f003c01f408d801e0232020c00f0081010e00780429537003c54d4fc1801e3f02776c00f1dd93bae0078eea9b3b003c6ce4cd1801e3342627c00f189d31360078c4c80df003c037516d830605e41fb51458ab2150288fc2d506553f7e0bb81569f3f003c7cf4c93801e324c437887913ce21ec4f7843b011202344218fdf0d2e439e007803f0086175a7fec2cf05613a160078e849fbf190c2ed8a029f0b05ec2604eef82fa074a76cc17902b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad61a4834713ad4ace3f08868a243069489052b182f60742957c2a70f0d4ab62f58b22a5572cc4954d29116554a9e2028a2aa54b1b0c91248f391e623aa20bc78f16550c5620b831509294a8e0e786baa5431e4459751c7920a22b286fc9ed1146278460f89e3126233ec4128405067223f43d48fcb07b20f5c2aa81650f2222b401181e121bd065630085fb032a471a94fc10701114a760d580c6a53728147a5529988d20ce41c4529784b22c7a94ac24305154a4e4bb8a0510ad4a463d08b34a51f362c5ea528d8f8a2aca945c24703f94a2619c8b1ea507156c2a1527f871a3732937cb5f24d31e845ac52519686081c582523b96422c7c2029194a42706ac241519b8c2e18340bc8156a2ef01a4331516b9692455e3d08b42a24303040ab4ef780ba219477b8860a1e70e5c22990988e6b1cd43988b72a1771e845984de580ba00546f25065840e01826c2c6c11b093a0e7418b9ea0572cc48cd8b2c9b0b361438550159ea62df43128b8ca023112430b860d02f215843315009820a1742801c17f089d3ff617e87869fd31a4c7e6c7db10c13eae3ee88629ecf017400b8019002a27c277bc1ab18613abe18180a580ba02924bdc97b17653a0e2ee8af699ef0ce467b47e58e7a484a03ec25300f9079e42381e684af0d3412b452d8dc614b23f1c05d02ea01ba32ec7e301261f9232cc65900d61972009c805002501f6423807c9a431d0469041e7869a079a206c825081939ee412915684af211c12b452d8a5a48ea732c09b22ed395e4058f66918329144604e39879e3f325eac82b17a9098641282609c4b20c48b54e1f905a4192705c58b1f49375e3648dd68ad7027c2b54d8d905236326e4c03b2005367e3708faa9ac320ac77b4c818dca3892613c7d51b3d2ff615f912095c71b648044adf85f643ca56dc58119012b5e0f68ffc95a703048154acb8dba4042563cbb7157f1e445dc4abb8f422ee255bc05d002e005400c89a29557309c5984aa78f422c5a4d4c05d002e005400c89f692f73fa45e2484180ba005400c801715351dfe07080c6814f01746b040a5802e42ea02ec05d1575028e11286fc814310ac420409786720e12043c4691f95020e20a8061871a38e202fc45f046e468202ec061014e028c0418abf1d5e20ec442884301422b2c93f84f50146029c563809700be01742f385c3154e0384732897b088a02161a3880c810702845658abf00c22b8c0538ac701462adc56b80850106021c56f8883103e1e4456985e50bce2b6c553877f12ce3994937845f1c164054555922b10a101860538ac717fa0284565927f09ea39ec56d89a915a602940438d41012e20343bf808700c2170c2e985cd017e395c345897b103221647b340a5a4fe025c042805f0faa2ffc3c380a518ad26a60538ac715ae1e4456f8e830efe371a051d283014e2b1c56b80a315a61e4456f88791fd6387a051d2891352025c042805f010e028c3f592510f0e02960fc897b06920ac2051d289135202845659283012e1d6437c92510efe45fc05280a3010a020c02f805d1b9207bc112897b07820d242269268a513029c56380a1159649fc27a8bfc93534a0c81c89a9154d4a1e4398d5ca50b032c1ab4a01a45e2802705c097010a021c57187eb0f0e382c3c2426f808a0eb413752839cf62b6a940c01b01e12afe9408abe9a33011468c8e0ca503029c2ec8ac6a4ff029c563877f0b822ff273dc0a71cf534ae3368d2aa4fb03541c88354a4f710148e2526f81422b2c936c75f1c5d491622f8c7b1b1d44ce3368d38a13703b4730c3b906e5393620a8e4c9cb70884725c3b306dd39262e180bb0ba138be1e2881a9c43117c8d04cdd83ea0922557c22d19b902863bf80a11cb64912050caaf01422b8c4358e609bfb0d748e2493b83da089a211c93b084537562298dd485c3125c24d82e10635376623c88629a370cc41c249a9814e179c56340a1a1362b6c0538ac7014238ba2e7c7d11e920bac71d40a19bb2278460f89e31ab6021c04280831a36405484d8adb13522adc0538ac70bb61dfc55f8e49066202841df91331555028605280a3014204c409980f90b9e392c1c14dd9a1362b6c0538ac70bd22a9c6ec85db1022392455f4dd99a36426c56d89a9156e1ba402f872f0e9a2aac1df8e211bb1346e84d8adb13522adc6fe8abf014e2b1c05180a10bd2346a6fed09b1bf949a624584baa4c30e146a8826aa4ab007407850c99c12215284dc9a9156e396c56f887921913e36722884e9eb7356c1ad4e0b814e2b1c0428083010e19943348ff51c161842752cc3911520122710ce210455382e29f8e0a9c771b043864e038f4622e49048c4095670e5422f86c10e6e08dc38689b918ce24b45048e0323d926a64d48aab15661d2456b4ab395ae2acc4d48aab014e2b1c18b8e3b129a3a243fd8599157538ee4d48aab062e39843bf839508be4812559ce6113522aac1ca8ab3141a228c3bf845f20c22b5a559c7b30efe025c56b87b715a63a9471d882b1cd22aca752ce610efe26a404288470106025c043901503ce2acc3c38f5b108538ee0418085010e029c5638d971fea363c3328ea4935326a456b4e21814a028414781eb0519382e041805d1c16006c15781569c17021402f897b02aa0ac26cbc6691b2d320626c851497fb176455f49a993522abe56d80a71c41) (ReplayFast.packedGroup 6 0xfea9e2cbbd0c4a2e429e1c1331e86013a9e0c207074209aa9dfc7331c764ef665e8810a777176c5d453b98bb619dc5d4446588ca119c60453b784420ecc1bb53b58daa4ece2e985d10b0e493a9d8c7c90e194d4e00b9352a75f15742b086bc819f0d0406753ad9ede3b3c30a53aba6560dd26d4cdc50c862f441c983fd0b8213dc6688b79110a1d4440889e31ab636a41aa53a9a20a1e129d3c06f08724c9a9d2c2a50f154e8e6a085cca7431f54434539f901a0d0c1a28042a73b202c1b9535f8daa090c9af539b8daa1c94396875b04913b6e36a875b1db54e661a2834326d94e5e110875b0df14e565f280ed0b861584776912b272708741bb53918b9a1744289938f820a3792509c1bb037a284a9c6cffb07b14e2e396872b0daa1da29c4c6d50eb61c9a7fdc1391ff5413e1d7904ea70f0c0412453838d2a4e0a9c2c103018d4e0e34980a486bb0d748035381968e4dfe3c88b48a6fb1e9c460537b89ea4de636c86f6a6ef1e445de53758b8a3d3407853738d4e1702903c685240d4dc63c88b34a6df006428692b88b5f16bc5c9536d8a22010a9b5c9a126d3468c4ee5367a66e4d5c01f53658bc6177c5765363882a125a9b0ceaf0e514d7e3ad8728a6bb1e445e9535b976a4d663d08bd2a6af14443964fa189be3e842a2535599a220f29a8d35117994d4e00a801913bd4d465e3934f8f1e2ed29a6c7d90fae37929a5c8ef11614d263c88b14a68f345c13653458a7e4b32910d22113b94d0e2888513002a010a9a0d2fd10821c5c2eb533f8ea62c4a874c8fd07b218648745317880a426498b8948a67b1e845de428d851a0a2c169832aa67701bc27b85c0a67301ac0bd859f0d694cde37086df007d4cd696c85c2a6671f7c3f08de4a663088c37e52b99f86175a479c04f025d0b9633e92b88577076417282bb11e54cbe1df81cf0259358e6b186a4a65b07d40f78288a6570d141a189dea6530bd419451d58f9a4752993c0e906e14c963128600887310e421b806ea6471844306814d0a6e01ba911c415004612541a9806504aa23ce11f88f30419004640f845f0e0e1b2c008515f882a207c4a589f9140e488c24b8db3058a0b8c0b5915e9abf12546af83528be310cc2f8483f8c9a20fa990c86d1ec94c7e1cf839915d542d635e90b50d654c76417882d167d3a7e41e883b0caa44aa008c415071a0cc44278a07140a283448f8e1119f6228c1c083831b6601941aa802f02de15540084dd18f8a3a7c6e8531b90f2340298cccfb11f94c5e67d8cb4a4f30c5c8bd49c984260dba4c6c83113c6278467d8cbf237649e44e487c11319272623687a91062272445c921ea4f3278465f91bb13c633ec3d4883110a234dc33988b9181249e490f52e388a64b8a98ac2ab002d4c4e7768842a623210c251883aa44b1b24912530f8fc2218a986c3f9034e0562985c429084e01ba984c843260f10d4982c43300dd431641e84331dd938a61b78e2906e914a64278d370a510b1e16590c480c70b1c0315303872a0cec11791eca603056403781a708664bfe15183f2996b17bc7858cb4a46b48d45888741175548d6399874d1625017602e9234a3ef01748fb400f80ba003a895c05d225541de02e90769a03017468051a780ba469a6d2c05d1b4926ae02e89aa9a3b017468e4da780ba369a00bc05d002d005602e80148033017400c4fc380ba3f0a776c05d1dd93bae02e8eea9b3b01746ce4a5780ba295a668c05d19a1313e02e8c4e98f3017463c404b80ba012a026c05d009930c602e8c3080df01740374ed98596485a2d4c3f907e6069c76c45a78b4e16a460752fd80ba029400a8019002e010c39552fb80ba1914320806ea5f303b497bc17d0b854bd61d28bf8a5e70ccc1d29225a44a2fe209bc8b1026e22f2978c2d704554bbe36c86db13cd450e02e801922854bb65e6845f16bd4bae6458c1f257e4ba64028384a5cf08dc5cf52e588be0e0a971c39925c5157e35b86bb0abe167a971d0df10214b867198c69070548ce02e9232a5bf0b5c0c1844aa293017400c914899ab1e445db4c5b8b0a26b630b8cb70c1a26960bc9120926f1744457c0bb0211123e0d788ae85870e3c11b87370d82081c37689a5135a322c60f837b19aa38ec3878381070a316c133835306ae15d40cb82c3091e05b445c8936a5bb202c3948f7925b70c0c12452d980ba192c327806e8027200400952d790aa382471d50c98f7643246b452d58c821852969c45f10a94b469678bd310462e6a967c81f10522e62965cbcb103e2f324c1c05d130620ec41e844108623bb47758b3d25962d02966c78b0f0a0bfc15852cb8bb617745a58c8515d1458e02e8017002a00644c2498380ba20ec9628831107a11047768eeb16f62e344c191629feb1e14965878894372324469498380ba20ec96283cf1fce20c441e8441087644ac2ad92c713062194431858b0fba1a547fa498396aa0ff450d89830f0a1f545c88ff1161a4b261dd8818930701741fe83cf10161b9437186dd13062e449648789060a1f6c00a81ab034e09440638ff106da0da406f8b0d009a0a12965c6e525930bf415852c7969220c45ca52c580ba191c895883ca587017443c8d9ca5830f0459888191e8621e495452bf846e1d0c38752bd8b0213642a052bb803e14ec15952b980ba14dc037863f028e184295bc75d0e4d)) (q (ReplayFast.packedGroup 6 0x5364a6a949f011a276ca6487590fd61e1c1f58d7ca9b3535442f878707d62032a6ac61107da35f2a0fc843086610d41f0806f0ab21e2a70cd4d5035e297c25994d70dde508ca4f94d907c652aca0f858b0032276c70c94c8a9bb48cc1ba54d794be5354a6b84b307c65104a4f9171283e162ca6dc0191f3d536634594d4a9af297c259830522e2507aa6aca5f09660f8ca69d25929a3317c87354cf80861752a0fc78907de185252fca5f288212cc3779423283e122aa64c0152991507ea0f94410d163fd2a0fc4b314be1bbca1183e3283e06bca29541f8966297c37783e324b22a8ea5594cd09f1297e2598a5f28823fd455183e32882514a882c019002a010c6f28cb69feb51a43084aa389660c148828e9094bf1124a0f8e9115461834705858b14be01b47fa4aa388922a8c30a54cd80da4b32748c3051f923fd2259c4b31d221bbc9d694cb87da2032a64c08d13ce179433b9050a98f277c4ee80211326268ca62d41d2987382452154bb803248847b3547d98be51f4306549f802a160c50b5311805e488a748d49f26223a42a52cbd128ee2042a47c7b72949520621c8e2b868a38aa748d481293e12cc37a8e910eb21d7ca5d948f0cee31caa47d48f0916024c76783b72962128c6ae54c1a95e21445038a051c0e33eca5194bd297f2f145de8ec3163552f641b862d1a6552eea47848b01264e8aa5cd029294d3ab6a2489e1197e2144a574e91a90212cc1f184511d22199475694b7a8921cbca5ad3d9295e21445038d3f288e52ce1c98810a95f52145e94ead87c612cca4f94811d22523c24580931d9e0c0418294af05ee0c0437a876707663ab4a58804d087213cc045834501be1272a58c37728321852a57c6f50dde1cb42e5936d1ab20d1424e80df1ef53a46a47848b01263b3c18083050c263a449d15239968a48e45824e918dde1cb4748936ca95b1fa44205497a92e2d3287fd0ff166d52ae2ac84d509f152a65a287bb1691529e5a58bd103ce2ccaa52c9e1197e213ca4254a397462e7c5d0941d161d528621c8374a93f5204242549d9faa2042a4dcb4b16660ccc1ec5499969a2f4ca4bc1e7166952063459480a92b2d74a49c79116bd524691089f0a91f0244767941ea91b0ccc1ff83d8a917134c2e64c7398e6521ca44d2a103ce4e02a43c259169d52165e38791179932966528a28a907024c241548189661bbc1f1947f901a184430680c528f912ce25983e3275a05541f6880d09ae3e7aa3ececf09aa0232a3dd4191de149469288b1ea8f351a4309547787262cdaa3acb6d0bca2e72a39c5c328324eb2a38d4191b7951be5b88ba128db179c57c546b87720dc2259c4b3275a069ca34d4190b85519e30a946582aa3e7aa31c75d093d518600a8020a8bf13ac4f844b389661124a0f945ea347468c4d0545fa8be1a2400c84fca8bf1124306541d846e30ca259c4b308920f8c30a815507da5074045545d97ba0e345b0541d89ae2032259d41d0965516e12c9459968e2d0ca2bc78f169112ce224941f28ae12cc551545788921852551c019002a2a8c27f54558d120062a29c68928a3006400a8f9ea89f3f7c421544d82ee4482a25d44b1056209c5a3544b969e20bc5e3541d8892507430a5419817a5062a24cfa3169a20bc5e2544791362f3aa0ec08f283950e65c485db174d507627e8501003a2a8aa0bc55d0a01183e035806d08950f8e3079441002e505ca1c941d07c550e636d86f528710f8ea0b93ad07c6210c9e9544596b210545955443868e4f92a0bc60f2882505c00b5441835e069c308543f862e2d62a1ecb77287740345d35433a7f63deaa0bd417283b1b94a115417811e507400d941727595076307801f283a50cc36d86f52872005c0a981af0c263b3c29b84f8a8730d1c1809437855207f2a1ac47f0902005aa19c01f09f950c698f8810a85f2c445d58bad148650b67048ec2a8574fa45dc53fd91021aca9f3d3e727f950a612c90291695509e7bf882b169950965a58b3d0bc62ba2a11c3051ff9508683c8bd2a7fb4ff45e953b9a7722e2aa0ec01f09f201ac2ac941d283f06bc0d38612a83b006c0ab8614a83731cc12c916aa83305d40ab4c7384b22d32307c60f18e6024400d8f6f282f055c0ba85c29a970ccc6a5460f8c1e1604a0ac5830b99504e3c88b5ca8232f0ca07c791179d5036364870ca8172e7c5a28b5b165a463457b540996922d7c5988ba31f6a2beaa03cb830d922e02a02c7b50d923482a01c79117414b9e9738b0e9ba32e0c6e88b808c1f31cc344860ea8033344421460f8122007c00d860f27ff055c03584f8a7f32f4c5e28dd117794f869f08b7e98e70d1c639868927f14ff640f882717894fee1da9154a7f31834297801f09f54fde9dd8b8a9f233e445e953f5877627229f9c3bb06dd4fc62c085cc85870cc416153ef979a2ee46e88bc09f3b3e7457c53ed849e07f29f5c8271ba14fa63c78bb69da33b445d686c917554f9e40f8821178d226e44d8bc8a7cb1b8440653e3908620ec2158884a7c318b45ce53df985e2e729eecb7f17061e3c5c253db87c6210a9eccb3525434a8459853d78db602129eacb530bc62baa9e9cf7112f54f465e2878f17654f3e5988417882e2cba9e6cbb117921e845e753cb886a01ba742ce850f761edc56589a2a7931e447b344eb89d626829e3c1ab034a) (q (ReplayFast.packedGroup 6 0x1dc498a92ccaaab184c35a819d02ad554e10e836eaaa319dc2e64c07980e2e723b1c763275a53842e1554f8b0a3b3aaa6c45f1671552e20583daaa93174caa3c0bb1f3d551637293150f0d4e9637293a4aa8754f42e15539828e0544a9c806eaa83382473c553f80de0ac4072808aaa7b1834a708614aa7718447fa87e3017a54e67fb8088aa6f50641ba528986624a22a9ac3b5026154ce9d68ef129c306a4a0c51d7a3ae53848b884fb09fa18540358f93017a3bc2a92cb3b0bca2d02a7cc469169953965a68bbd178a1f147a554e18c1a1d8c22454d5849a0ad418354cba2e213ec2b0860ca98f2d3422c8b62a82f081c59a51d78c863682788c01502ad3bbe78884c08ec718347fa80911d9d12a65c185db174112762298b5887c753c441b87971dcd00f639783e30ac2127401e84a909aa135ca6594e123ae1bd427a87590ebe546ca0b80690ec600642448d0d0cc619e477754b5a96a1eec3db8bb6a96b2ee43e28bc0a82f18642288c4f00de4f9c0a681810c7e185ca6e94af0cca21445038a051c0e33eca5194bf254236cca7c8f60a3af127425494cb29a919861db8370895300f424e83e30ac212a4a7286ef0dea1d643af900f25f61634a6244a987c6158401e849d08a21cbc25486ef0dea1d643af900f25f616344068349068e531a2c6c47f08f20cb433044a987c61584a7484fe807b12741f18561007a135426994cb29c2505c37a94b5189e18f4219883d2a6200642d1858d110a12a416c83ef0d12185a2c6d1d710b61632a5ac03d282e13d437a849d2996538426b84d507c615843979525296954c617e82f705b1549633b8eeeaa37475c77754b588a2198c0a681810c2e537433291d727ce52d2a7cc47528a9505e24e803d29960f8ca749416a997135c26a878b28462ffc1f78617035e53e2a0bc3e3282e00f426b84d309aa1274a7093d3189e10cca65951b0cba549423a80190d121632a92cc4f0866540631e9500aa3711fc00c868f0b1a216c41e5501910a20f2a65cead0b99475e23f868f00313bbea6586168eff0e4c59544eb854e1e2a01ec49d07c6540431c864325f6546c275887f29ca1bd43ad952523ae11dc213832705b20f7c1f782a304a200f41df8f7a807b13141428eef02421dfc01e55258dea1bbc24e876385ee19861ef880c89d71274a97849d2a4a0f8ca8092fb08ee11d4321876327a63d1433084eaaa4b1274a92952f8dde54aaa96c48929c306bca70552b901a54a61a49527868e3e7aa92c3e3093a5404a8d86430ec64f4c36e8c25091220341a4834701115486377880ca3af54848eb8488aa472b4c2ea55218912547e0d581af0ba954762e6868928a7005ca29551b87c654043218639093a11e424088872a071a2ca758c3110c153ae34585cca9bb0d04a6e54c5a8460a9c3c3878b0a7a1faa8fac1ab1bc93a465e88bc316322eeca628bc890bf47d462743df87d60f7c16c449d9d221bbc24e942310be3bd4245521d8c0a1e142c587ea90bf127474886ef07c6217c90e523ba4762cd242fc60510be1e12a6fcb4b186a2cca611c39d184552de4068f83068a022290ec49d1d221bbca1183e3101a12cc6d192fb0ba206ac0618661007d12ce00e853f0965127674886f50dde0f8c2b0921d093a134c27a9503296e06bc33b94df29d554662f38aeeaa2f0964a8acb412a27176459d55119752543e81d8b8aa9d71d7c3318181030631cc1bb83b7090952dea818e91243a06bc1f186f50ac253ac90e95030cca1144a5b83e31d22127427a8561243a19dc33181830302543ca8186f506ee12141d98766aa1f3a4424e84d3243a1bbc756550d8c7e01ba756c1af0d12029c00c83050e59127690e83e31d221bbca8085bf2a0612743ac81af0d12203428a85d31b5a12141e18feb09564f0a24ed503093a0f8ca8086390c86512497d85bf1d2248740d786650dea158430c84510e5e1d9c242848b2a0e0c9c17e94471d5a0b64a5283fd10a2281467d88372a172ddc2f28ba6893b3a44a8183e3093a5402a81c68b243953ae62784850916367466884a905fa0b62a71c689002d4876a45921ca85306040c18374a43b3a441f1950129c650a43ac921ca91f1d7c639537f968e4dfc5a65429893a487690e85150b99487604894ea893b190c31c94490b7e1bd4377856108a21cbc3ad8485243a127412c9429168e2d345a4948f169d1276a40849d06862a6aa71c3e32a02191474886ef29c2538ca8155098f222d1aa83c439276d538ea7083e325f6190c31c8e910dea1bbc3ac880d2a0e11eca718d650952128c16c81f9056d541e44384832a0b0c1443055038b9a2b6c4068ea30c2d54066d183e2a9ff07f404554fd967a2e2c0f38b24a54721d495154fb86721f92a7cc58b003153de8b58b4c8cc30a9400b86e50cc153d600b84eaa9cf0ffca7354f38816101459044eb9ece005427554f1968623f45ac4e91a9aa0f8c2b0908129e206bc30286891d2237942e954f187c61584a77d0810b9953b688d8ba6a9d7024c24554d587c65354a74c64327a5539e5a68b63177a2f2c7f88b1aa9cb0f8c2b084faa9c753847678015096712cc30b54e18122069c7678616a9bf174c4068dad090a536643c8feaa9af44ac6f354d587c638662b0850094bf50ac5d544b382f2069c0ab43e387c612cc52f94d70dde508c70c84f52882) (ReplayFast.packedGroup 6 0x210c377944d09ee28cc6688515088d31ce4158bd521ba2132223c4471109184ea5f8e0929c912b659d845916a112a60b5849a889b12a43e28b810bb62e7a158ccf7056251c4224803d0e5e113427b84ad0c2621fc9ff8c730eb6511ca57947910220e2c7bd85c301d601bc19384c3023653262e9947f8ba2161c28a5479a96a51244f08cbf29ca213c2349380a7ff51fc309c67728f24fc476744ad8e5e2204309875b1ede12b49ff9567288d51fe91f8f7aa7ff52d4a2495aa9edf3dbc5e8461391021cbcad48f6f2b4e12b691f95a4889b1bd439794ab09f21134256875b2ab252bca2394b50c264f6430686650726558a309d4ab28920eccabb94b10cca0ff44bc8a0519f650e482194bd0f222e8a256c72f095a52bcabb866512f2281c69f94471022175e1ce8fb8895b1d9c27c806d00d652ac33b8613283244849ff8ea30bae006c38e871926860ad418394c906e612b41ba444d8aba52aca2486f50dde1cbc307844d21ae52bc3ad94b5288e51fc5ee88112b57278465f95379e96553442750d7a9565124ad494af28fe526412c93d921ae2c149158b38a8ff52c41c5881113c232fc7c786650c2654dc1a1947e92f345e44bc8b46ab532d2c5e18b19179e2f445e48b610f6e39e4816927a9edf2b8452c8b4f179a3dbc5e955a7a9125262748cb4b08d23a42a9ac1cf2a6956967bd8dbd0cee4ac695886b6ab3b52d474555979692079c5985565968e079c597553f818200faa64d499291252baa5cc2591681420e8418b4ea96f2d1422c8b5aa65706b49954cf7856233daa39c1a50ba14ff60d285d6a65706943094cf781223b3c3b84c7faad621324bccde316912516a6489da856351c422486f50dde0ac44a28f452aca13dc9fe880d0e5e1d6c7a2859f18fe4caca5c94a713c23f4c65f8c1f19ee25e44204cf78fb21c648b18cf726a54caea408f8326564e7c6cf898513ce264c3d9839d1d323d2a9fec72f08921bbc37a9471056225143ad8f452aca13dc2cf8c7f27fa52dcacd546984b254929fecf450b3e51ca63fcc7f29725264a5389e11efe32fc86b93fd0cca567286bcf7f1faa09645588b41163e2d3c59c9597082a117c86b4c7f98fe38a24a2d4710562112437a86ef007a1cbc3b3944d09ee28cc4a295932a7e21fc14094690c22170c0bd806f1f5e0c9c1df84bc8503291c14084c0aa7f564ca348d0e928b564c28a953f18fe251406185d2928b0d2c4a281f903ea551417c82d92b1601bcacac0eb0b8554feaca80150b8655bc072953f00de1e0417c82d8ab2b567caca4a338a7a28caad1c2a12b430c8c16c559fa62a53faacecf8f15c2565a517c53d145d54ee59b83a516c9437686e8b5eaa7354e4a0c444d910219dc35942b1a8e21124377872f056254ec3ad8f45089a559427b84392b370964a9294a6aacb52ac3b8957a889b3d14acd84f70872167ca5c94a713c232fc22686110cca55942e1444d9e8a05dc22682d10f0e1f64a398f10ab3713e4abd855d28e554ee158947108921bbc01e8767289a13dc21c959b10fe54ec7bd85c30d120efc0bf8515089a0b542e9811b0985559694483fd019205fc22682d10f0e1eccace956528ed5676ab186b9166d566eabc8515088d55c61c986b8a89b52ac27c8aa30f0a1e2cab7806b003655c404887ea888f19dca2642b188921bbc397844705623d1463f880cab330c5c8b755979efe3e3c52c8b4f1ede2f3263fc343068a52dcaca42b1888e183ca3884490dea1bbc39784f905620d0c1a294b7011a5652158c4470c1e564c63f82b09edf4b8c5b242b19fbe3dbc158559581162512a26c611289a1752ac9c0912a721a34308558f8bb62d02abcc53d0cf21832158d4ff262a0b4415854ff8f0e3abca7f87eaa8e719f4018547188921bbca3888432af251ccac7959182ee3a8c406558f8c2218543478eceaaf31a2cabc558d87ae064c0a15579983651c4421803d0c224e840bb91212af1562e02683cb050956263f28ae4858b0b143fd5271862e49c44f6558587b60f641738298aa972094aa55471a8e21a44308803d28e606949d080912af3145465b54738d220244767860ca8e355e4a39867b28e218424d4c415167125e6a9f85c2928b450c00b91631ece26a4010894512f24b8aa39d57928e6112427b86ef007a2034ac188870d165612ac3cca31449561660d861110d24e84a0c80c50fba1d9c00b95070695560e3458864a8e751ccabc50df957a28d459e8b8516a6475c86f5581974230cc5cf4f8582fe3e12158c08b056155fe0e4812aaafb2d2c58c8bbb179243f45b0557ba9562a8cab78016aaf31a2cabbd4ab0c19082e9a5820aaaeb114c5af543fa87e2c426cfc8411b3e2a6a35cc6b9102155ce3729546aab319dc306444988921d828ebc45316a5112622491d69e1f3c3c5bf51d7a3ae5562aaac67d2aa955c60ab93150b16184aa9fd56f0a6e55143c382a12a7d55be3c282ff0f1555b67a58b42aad755a43dd9179169155a68bc8b44aacf2f744085565a84e2132ab1d4271d1555863ee8fc8aabf09040fe555d9662556e1c98354aab34f4c2248760aaaf2d347a58bd2aa73023c3f59538aa77183429e85c31fea54ec6d0c08f0fd513fe41b882522d505460a8808888933d1436e844922e213eca65878525aa01ac3ec81a91e21112636e8f451b4213fc224806d0f16)))) (q (q (ReplayFast.packedGroup 6 0x51f433290a3142e279c4eb89a313ba0e4c34589df2b931f14ae2c8271d154dae0e9803d26d63d1461295c5068e0abc00b95c782a60feaae2d36b0dba074cadb8f9eab87074c60e9322ab6f0d244064e859d0a53aa9b5d5b703a64eb40aa944326d557062c3858b0e5956fe3c78b58ab7b1b84a1b95bb848e005aadbc1d30dde56dc9d655b9854607f2adbc155101a0f9c1a38843292156d61a394caab672f3458e95b186621f92ad7c41529254dde9bb8bb884e709cc1835417a82e2c6aad6c78f13b9532e045808d011252b2a12c45f16b547ee8fd8b849e530abc1fd44fd83a600f41a084fd284a15842df92fb24663ca4a6e542583a613f4a128c9f0682170c07394cb27ca517aa65c4fd247e074ca12917109f6532c96a86890a2a2b4c2e9542f96b2117ca1751a3a3462b2aad5c341084a4feaad2c4f729b952265ac878f16b913f6a4484fcaa7318b45c1528d97022c2c5a9928d170550dea1b8016a9d7207c7454e67868210944618e66a913074ca12c6ef1cd148ae640808d232b1e14ab787eaa3232e248bfc5df16ed12e612c95652b2e1e3c5a141d38972074ca7550fd8f762aca7fbd0fd17a5264e5f58a0491e7022ca7a44b989fa074e47981d30dd21bbc3ac875f009e12e4a1286431b8a210c27b880d22fe204c43b83fd22560cbc2e1955702fe02fc519806f23223e7c078953902623fdc30880f9232a264c3d9866524562c145a28b39046e4b4c22f8e13234148ae7a58a071c224a6493f9089046e49fc5834993969e2efc5e68b1d1fe22d9225cc1d30ebe013c3ac86f50dde23cca1289930b7e4bec31c944d2456521cad495a507863fac099812f096a12e408182d91f3e0a94a4455a9a5122d345de8bcb16362cd4a7c82370f763d2c1c78e14ab4b4a24a999593967656465a0958f8bce2ba2a99c1e716622cb45818ae7046e1eec1cd84691c2a3d2a91dc7bb0e2148ae31c875f0eb248eca43942703ce2c145a68b4516922ce43dd922b12c1264ea1284f703a61d7c3ac86ef11e600f44c995330ec6170c51995390c22199406492890a2a564caa885d32a92547407c88af0236551417c83c30f6612ec1fe958f177a2c6c5e994f9046e509c4268e130711563e9448f7f290e2134503891f04b22c1458f838f06a955de6fd8b02aa67264ca1284f703a61d7c3ac86ef11e61cbca9995772af7184c5e95577a1fa4e040f394f31662559e5968b031fe22c82aabd53d275a3b3caaac091283154ce51985150b86564caa885d3101a220c6d694ed823e20624c9d42509ee074c37a8993076e10e46f84993a84a074c4c987590b8648fc306868d0d1222bca73c5150ba550565ae8bb71fe22c52729d56f1466394a4c9c1d30dde1d643af8adb1326505476750fd969e2efc5e68b1d21fa2d924c9ce7d1f06264a479c1d311e61d648b884fb29ce13f2a75d17109f6539e2b09542a9cb2eac5898b5b14fe2cb2a40d049177151ee88788fca8f32dc4a0e8b08a8e3114c5ad49939326261401089f7134643f44f85469a9da2e8aa12c6ef1b4652ac37a900f00d627bc406528fa9ce2d8a8fdcbcb0c5a2e8a8ccc37506de0ef407949ef8c2a1dc475142b190e247ea0e9c2b103a6190c6d14449a9fa0964ac7435da8961994ace93b883a70ac42b084490dea1bbc0e9875b1b4616fc31c942513de2d2c1ae928f04b10d765e48bd116962c645e7861916c21164a2694df06ba2cca6d4c8a3200d27bea12844903a60ac46d186390b7e1d6c2b086f50dde36a4a34948129420d0c8cc89ee9b531d6c30c872f1b5251368e4880ca84b00f40e994eb0e323c4a995c8fd13f238444d4528fa90252841a189e685034a3c47e41d391e60ac422486ef007a0a046d1864525f618e443f876717762f445e487bb179e2d2c30c8d4d16c20c9c0e9944705a21e2c7d7c6051edf2b6c2e64df1a3920dba6a6c8fd1b1639e2140c8f30562158430c84490dea1bbc01e872f1b461d9c32285bf25f618e443f8df1064e541c0e983fd2a161d9c193872f1efe20dc4fc89f31c2234fc65f88111ef60e2c26194a52a4a0a043328c7e8503174407c8121050a08b494c41d3850212f41df81d31f5e02446a68a529be337c4ab389e313c233ec65f8aa3169a2f4c5de8bcb16c63b963dd8e789be33dbca1391c906ea398416894311a7e51e44fc8a070f0e37c43d995569b533f5440889e319f65264551cf7f106e53cc5a78b1f23d22ce2479c03d11e526a611b8ee491e753ac78985890a2912c6a7989a9163d111e41b8ee70f222d2447e8b5e887f40b473c42b1a8e21124158883b108610fc22384f719a22212223c6ef295618543b89590887f10fc1588447275a54cc3068ecf012251ea223d4ab2ab110fe22494710562210c37784470eb610fc5a58b19179212c452b843b04b112c65e88b4b1056210c1fe8b61062e513221fc4471e8a11243ad9471056220ec42186ef0e5e2a8c4429401087610f421f84b10ab213dc966957b04b2006c99580f511e65092551c84307fa20ec43d8aa309ee44ac67b8da8a89b47148b78947052232fc3c387b31e9533de7ea9597102227b4451944d19ee2c12a26c1e716422c0c22c904e9b532d3c5e68b37066636a2551cf45295613e4551957b00d6157400d9554a7ff27844f68cbf11463d2c5828b4919ef2ce422f904e888f1124a3882b11076) (ReplayFast.packedGroup 6 0x60c747948f06ee0edc3094e8f830605f49f394af0c321cbc8b682f3235e57445038a051c0e33eca5f94a31d1e36cc7b054b1a6160fda908d51729f946be26088130975300e59d8b0916de26a45a8427782e609dc31e9455180530be5ce8c2f17453f7e17f82fb0e5930fe8d78b72856b10cc61f4277a8aa48447ef81730c0e19942b08619007a19dc3318069030205f40c1868b289e4f4c43f93e70e5e135c269801f0dea52bca5882b504ee1d6cad3837712f20e2c5038d3f1022511a13bd4af27ce1974a2387672ba209dc5028cfb088e50e2a58c3f71c9e0bec17982ff27b21cb4260945d2b3a511aa49cb6f0bbe2e02a2ad2111fbe05cc27a94e8a4233f7c26b81730c0a55bca274fdf82e600f40e9856109f2181c97d82a91d62441a154c34705460fea0b9c2a9003a135426984d707e205cc2e643f1908618543b8880d07ce3f7a0b9c68b07e2199415484d509ae1df40b9944f011e484433b93d309aa1cbc37a87590ebe13cca4794550c2752bca24861312f2281c703923908d253047738405292551561db84392961513e344868d00314ca62c587e89f2719e433e801887e31a2c1f84e8f9cd24a821f8cf930cee0aa426a86150cca135c3be8173007a4ca490893d327ce007c39787590ebe548432e94af049a0d041f8830711e60c245038a051d1e381c67d94bf29464a84ad794bca65313543b894549f270aa426a8615029a1dc426b877d1f26515297fd5391741484627a93d29f273e4c9e950d787e60bcc25e4f938dea13cc7abd30b2b3e01ba226cb6d16fe178457a41738552522c15484d5003a11340b986150ee2513a600cb5916ba1e3c5af476398023d5a0b9c68b02e5127624e8b4282e700f4154844d09aa135c3be8615003a3e4c0b9806b0ec614020b9c01f003a135430a8f9300d20ad40b987711fbe135c269872f0dea13d497f875b2422556486b52118c2a05cc034955910fe130490893290e594bfe332872f0cba1d9c344801904ee52bca2394b52ac60e2ca588bdc84ef0c9425d8277060d113615484d50c2a113426b92ff10854c1659282071615399e42184f12609113634582a909aa135c3be8615029a1dc42268e6727a556f691983f29ccf4f9c332801d0e5e1bd427a875b09e601bcade834124660dbc733838b295e511c74c88f2ab7b52bca2393e70cca40a44f08cbf11e65154213959e91e721444798de325d9567e14f95a0889b0aa426a84d70efa4f4c15484d509ae1df432e93e70c2a05343b88665007a1cbc27a84f30ece1a240378019064209cc919930b288e2f74aac844d295d4fe622f8b609803176c6004273853e09cc16c53ed87320e7458352ff87ce203262cc2492b8123ce6c78b5c8efb1dc451984fdaade00621f4c32529c50aa647981d30efa0aa427e860d0c2251f4ae78c591d9e0fa49f2843305ae024c9e986ef0ebe4fb227ec2a907fa1df447981d309fa00f439786652146285c30a877107ce0fa497f8d0d107621ac43b880d2a423e7c9f281f70cba1a2400b830706124fe45f1959f1893209c624559f978e40fc5e08b5d296a1feca68ce5125a54fe67478c491d1e52d44268a09141a3a2445193f90ff61e3c5b6859917394fe659892ed16be0e3424a4e8f978e2e8481f8bc1296a3a3c4264c4998922ed297fc1d305521df4851861507ce54849e95231a7ce4fe2154c77d03a600f442182a928fa573c1a392fe8553428c3b882a92146285ca4842a9868e0aa23bec8f303a600f491894d118be183430893232b8631640a983e905ae567c434877d1019567e29e81d32ba61b94ade959eaba714f404595cb0f0e1bbca2f54d1a462074c01e94ff29a210d4219806f0ab2519aa68d2310d1600f40e994ff29a2576c8b894d1807a074ca7f88f30dde1d6451992771af948c60e9803d1e3a210c91894d0ab971fac3ac9170a4631a2c91852b587e21e2a918c03d03a63c7491892b52bb54dae3c583f110194ad630595d6a46300f40e98f1d11e61bbc3ac8e530c160fd4758c3491f3d23ceae5936b03a613f401e872f11e64ad4a7f95d924623ac450b86150ee2022c04683e90f121fac42c883b29e948c6ae98559260e53fca75923128bd576695a803d03a6572c47994ff2bb23ac442195db942e517aaecd36b256a00f40e995cb11e653fc51995d9142e46543c28859108a517aaecd5cb256a00f40e988f329fe182c42195d787ea0d24a2f54ff9902182c7944eb19016182c7584f1d868e3c7295ac8f32b964dac27e81d3007a1cbc37786f514664ad4ae98559260e1a2ca75d5d30c163ca4519866524ee0fec15382ad00de05fca7594ff293d53ae4f389d7134600844ef89f107261eeca75527786920f940459276a56b210caeb868b1d0b19948ca860b07ea0d2495a89e70042277c4f883931d09575e1a382af1e5a07f2ae9c61507d21e2a794c3471e5153fe0d680c6a4631a441a4815518d6527a479d5cb26d6074c01e8c5f0c1a184499195c30a7a054c15395d324620fcc1a388f2a4630a9c0a98c5f18b20b5c91894ff2bab1b94a2f523182a648c4a7a55d383a6572c99182a718be00f4ae983f3068e439aae9d5cb03a631646be54e384820c1a154c3f30552538aae8d4b51099572eae5936b0ec111362268e8aab9f18343088559029a01baae6c45f16b9572e0e986ef010a4dac0e984fd0e5e)) (q (ReplayFast.packedGroup 6 0x16cc5e982a9169e00f43978767295e1b5c75a8bd1166e51dca52907313c54e9e31a8633115916ce2d98bbb17921eec1548b4b284e00f439784691e96281c5028e0719f624c479193a729be08848589410a9bf2d2c5e78bc915b22944a238b3329be1ea43b586d71a96574c2aa816505221e1c3c588b50a7a24343f582db05314e9e2d98bbb17921eec39782a916963d2c5038e1108d22f3c7488b1903ce55f411b8b331f960e2c1cd8afd007a1b5c37e93a70446086c29e92ccac0b03a41bb53a78dae583c37e91952392088c29b93a6ac074d2458b45b38b660aa401e872f0ece0884858960326fd22fe00688beac071bf436d86d9296a3d2c5038d3f10220e2cb03939cabc7583c7cf5265842a1bf2839cd5b2bc516ceb0282a9007a1cbc93292890dae509cb01846913c232fc427910120e634fc20585b2a4cb0aa4944872f05522c7c1c9881113c6356c3b396050dae00f49328b3d0dfa07fc10f835725f644fa932c2a9163e581439783931022278c6ad87670dae0aa401e960f24ca1bf40ff821504fe0d5c706898501922ba4081812eac0b0aa4397803d26fe580ca5a89e1197e3d2ab01c8112be217942ef95ef0b8218e41c98b28abe30e4c59155ef87262c92af1cbf3191d16ce4998a0707ae16cc42755d388160ccc1eb55c98bd62ba2896c235225953ae745949f8a063c529fcc40b1b5d3afe74292cb103e2ef45b187bb25a53a16428884d25da1eeca124c19a96a213a4f3d3f917a1268e97d8610928b578c60c46ab87da14e430b42a9807a251435586d70dfa583c1548c4f108610d40378537142e48aa154c6d705ae5314154884290bf217c41d46ab928a268c35586d90db6277c4f38e8527c5279e5bc8bd10c86275e2ef8b8a9347251435589a325de275c9f186430da5275e31e8e84934725144d18a4727c5268e35589450c7a327c3978e850db61b644eb839313461994af846ab928a00f437e8ebf0ece085410f8c4f10764f8c421843500de1aac74289e69d7f251401e86fd13e207fc3978767042a087c627883b27c6210c1fe843500de1aacb018e858cee317a355d6050a661aac75f49a393ba57244d14e41846e3b0c1988c6923d9291e3218762945f0d2472049f1993e088c6274945807a1cbcae986d71d0a27c44a2960f13be0d240aa95ef145e465429b8a47284606bc9a949f193e228bc8ca85370c1614fc4f38349293e291e523923307e9527ea1181af22853a1636b834719020abcb0485370a7a1e1c10c806f0fd60534a118f2893e3583caf789e6928b574c73895d30dae1cbc4f88a2f232a181429f8a47284606bca4f80171289291e51791950a7e182c30285371e5253ac74249f1aba600f4397961313d2291c63387fd2596207c5de87bb0e1a08b436b960f2bde48ac4f885370a7a0d1c157961103f9584e39795d30dae00f4b0795ef2162439c10a9028948f574c36b803d13c232fc858960f2bde291c4f8922b177a2f2c15782190a6e1eec991806f109e11448b64a47807a574c85889e1197e278c67d86d72c1e57bc9158a470a6e14f4157961184321e1c991806f0fd6508c8b655ef86920554afc8c5f0c2e5314a1185370a7a01bcaf78014948f00f4b0789d7011a022c91589a300421fac29b87bb0f0e213c1538a6b08a24c8c037950d04fa18640c1817d1b66291c4fb560f8a7e137c3c2960d8b124652b04cc81055e07f429e878706061faab03d5472769576e1a081552bb6317aae9c03d2ba61b6436d9609288e581cb05d3b52a8e1712b04d5f102aa3dbc30b55f18db61b64a67d5c1299d574e3b3803d2c12511caff86fd042a57c462f86110c1a0534ae95609a88e581c2e086fd043e4beab03c6770ec55816308860d029a14cc03756039d9a275ab00cbc51c662f2aaffc21f0df957f697695fb8f225732afcc15518be441c1fa861725f654340c1855b0cc557de01e86fc9e5b109c79695b8abeb1acc25a86b4abe71bf4ae1ca6b2b860892af7c1ab2bdd450e00a9142abe34beca868762abdf06040634f35a8463cd2a86c63b2a19294e00c8de514a557b620d8836abd7088ca6e55e9a20e4bea18ec8b912220c72af3c03d2bcb18e42e055e38a720232af0c539003145de0369176abbf2e2caeec94f1751576e30b855b2466576672783f905fa0acaaebcad1152229248af8bc4aba701bc29990e6aab33dbcaac55cf8c2e0554151829f008614340e955c385ae0fdaae0c6d90db600faadecbbb1bae2f0aad7c75927a5074e00c81530c2d05ce3c88c3e807b05cc2b081d3007a53baad3cb61082a2ccaacfc469210537065a38b4f168a370459c559d97a22d2c6a68b60a9172df42cc8b6683a71bd437781d3007a05cc2b0948b201d558e41b92a12b5e545aa9cc2371615545e5e38b2f23d22d72a60c2a718515156a6e8341059e56f293bc45316990aa627582a70c1214f4154910724ee0fda0e9c173007a15840e994ee9ba32dc42f28ba083a713d4a9781d28c2710145a7427785a21e2a01ed4550d1a1a24345867704ee05cc30386050cca158401e872f0a0213e437786f50eb21d7c00c91950c26313c96182b51ba1523e7838b7c9ba3512c7478dd127df2efc58e8bc716ca2d3ca0e8c6913513746a2588f3140e38447038c03294617645858b81046e3742747cb17177208dc9f746138ebe1d6439786630302) (q (ReplayFast.packedGroup 6 0x5a2ab5cc38f16655ade6ac89a58c1a269430b56b5843e0b62b59c2190df95ac69988c4ead5f2d4c5908e0d15d55ab62c28542ad572ee4b54cb5f13522c5ab53cbb716ba26a458a54d5803e5354af056a5803e1b646f356a38c8659b2a41c0912905055e048801d0a72055c30b56a196565a7e3c78b30a3b72d145a48b0516720c5c8ed4c918c7a344a16ec495092e0b740c48c90ad3b2d7c1ff8b309dcf3b9ca0a569b8b12161426f808cad33024404787e6ad2f238c0e0569590ea47bab49c6cb09dd3ae60608eb90c2e156c30851dba3b62c12b48c2cf18515a3e10f90b0ad1b202c378836eac5f1b5cb17568b8dae3c62b44c6c111d1316e62d88649daf0ffc35c4c5b860a3b5c2e88c3118b63792b43c78705a2112ab42ca4115922ebc5a192e316b15a0e0d081ab026153c6a789681906e45ac3d0840516bd4e3e9c785d0acff0c9c25d567d807a1712b3dc9a918d24afab3cc48129be0222b3bc55b0c2d59d659e95391f9559ce58182371659574e41295d2a83318442e381a7283159c636b94232c5f1e1c56b86fcabd3101441295db926244daa24c82f2c5d268600b801913414f8630395e8a5ff45dcaed4f119ede18326eecf110032377276bc68b1dad0f8ea2483e327c21e5c97f566f9f4e022ab36c6112832171a3bec6e30a7e1df2746c1551d1a28bab35c3611ef959a63458860accf09fc0995665820600fab31cb5711fa2d02b30d0e702061742b2fc2a72cae30a44ef565d831607027edcfdb0a1525464a88a42acb7170c2e09173275959662f18b80acaf0a9c517565585f607cc128501390563fb4809565382aa02327f6c82b1fd959463c78b46ac9f0b5c16a8284ac9b176c5c2564b94220c843c3878b0b0a1faab24c88510754b16962883aac8b59145c2538582aa0d249c256478726370ab22c5e315f5590e15781fc826f04dc3b0533da67a2ee2b20c5db16fd3b965e58b631dca2d32b1fcae915d63b9457d563d8162036ab1dd63717a156e61a395b8ac73291c5e856378bbe2de2b1ac2ad145d58ce1a383f8998f1bb46638060a06f0cc441386c1040e0e3c7619037136158c617e83f4ac5f0ccc474562d853e0fca7adcf5b13c5414600c9050a06f354c6ad903712ed58ae00d80f2ac5337dcadb56278bbe2af278fc8271e3d589662786050c0e588e21982a709d6202c1fc50f99aa625dc87c86ecac430ffc1d28494ac3f2d041998b2885c305ac170508da61642329c2c0e12709587671d82eb109d07160e29418ac3710b410e834106dd4d1600f86e3268958662ef8b248423084415282d8ac2f0efc0e784c4ac2b037c73056138b66177c47e8b50ac2314dc64055f98a6e0604037529d869257e494e8014ac131b8c7074c3d987a1e22b03c155069257e468883fb0d1a0ab400a4fa78dca3e9aadecc811e3a540629b930aa9bf0d24afc4a3f88c228faa08d1210ba14c8e97d9322a7974f2c5ab53ff8bd22ba29e5c5e915d54d9604d809d0931452600a9148a5df42342f893caa4e744ac421508d87ea0fcc0a68d9c9d2320ac8464a738dc629ca6e0cabd0bb62b1211ac2350fa238ea6d4c8a3058d3676153806e8eef27b445189e319f610643bb88368e1f00ec01c870e9adf178c5734cf7883a49ca49dc2cf127528fe93a8a3e98df15cc267850a958f0cc44bb49c1a6ca270457749f7958e2ef22d9cb3b0bbe2cf21aecb530bbe2d42154c537280104de09b85b30552367443d905e855304dc5e88bbf0b6600f45b28bcd06ba1b5c15486fd169e07fc2248b3725ea31bc6dc435d826e16cc01e876713ee08845e8835d0dfa44ac36c86db0c8e277c5238c9381ce171a523c9d716f127de09b8b79177e2f1c3648bcd16ca2f445508a5915c21cbc59b953b25ea278c4f489e113da356c4988c67183e228c7198c330a0a141c1548b4f289636e4979833307fe076435c8023016222346048467096d112652389f6826f16cc01e82a9026e1b5c37e844917762f243dd8c9316962c646b78a5719ee09626b7cb4b17922d841ae8e7908b2291c5068da91665112601e85b3026e1b5c37e82a90892324e10a821f259a313c29b884310765004442853700de05dc6278d0e889300f42d981370dae1bf4154872f1926112467bc43b13ed112652b86d714d61e2c29b94010c861122649c35d07fa33dc523c2d70dae086c8958537259927de1118c4f10850ade321813b807a170209bd4b50552512c2d9803d0e5e0adc5dd8bc916963a445e1833908d2094c3648f4b16ea281c5028a091c22381c4988e892b7a1c3479187930a0a141c11e813b04422f2456c8a9914a21bf440592ef015222443ca813707b20ff4725835c827708f45a58ad91532294459984b716c2367443d8ba50b321fec16283191222244c45c888b187204ec204949a896f0ce4a46927f032202cc60742b7855216cc01e872f148e0adc11086fd101612dc1d98d6e896f088437e86db0db2202ca5a8dc1140e34fca188e611ce6037c4fb435daa02210a15bca47055216cc01e872f296a0adc42183fd08764ffc9f68810856f191c627863d0c8644ac111883d0dfa221440586d90db652841b78c93071612dc05e82d9056e024c2a1835d0c2d3ad67a58b48948f16cc15494b50e5e291c41d8eb510f600f42e087629d6b2f7474c8dc19e963702523c63d148d26f64de8a088b67) (ReplayFast.packedGroup 6 0x313c64f54918db61b64a4857af8dae0d0410d9642af5b088c37c552d942e277a915c3bd258914b636b85372ade4654729921d0a5a185c0aa922aa58b0d04919805d06e2088c074806e93e30d0496284312f325eb464f86470c92313c4f8919900ba055451788131a4e0a7ca9686feaf5b1b5c4f897ab8dfa00f437c54c5989e0a9c27594c52f5318241fb45b78e7616dabd3c7b32f325ea45e697a729695ea6bcc87b32a965e9e36b87850f0e52ac15382af18995e9688382b2af47116c1878498af43166464487faae2f20148f6401186620e340089716af3f1a44bcec48110c95e6e58583a12a720cc48f6579990d6217abcbc4812f2959beb37834902aa31aabcac1531e5259e604786912cf2074e29f81d2acdf1f74156966f0dc65e4e29f878c987b1a3c513853d0fb630f2bc8c349091e441c80180c6af1f21343d98fa6ae2f207c198845f071a5c5abc6c08f02a6184430b855b19e245dc33183f903023e8cbc68543003e0acabc6c53f055e0222bc5c75f19bd5e26412882b17a53f8e41583391fc55e1e493838488930884b9f828a851f1124afb975c85170a3c14582f504a15e168ac8d60af070eec7a157818f422d32bbfd41d160d5df6b989194aef75bbc5d74011802247b2bbcc87710755dde5ac833f15e93eae23d8faaaee7005400c9772ae235c4463957758b6a0d524edc0150032005c4ed4f0d878a3c32bb9c01714053ffe1c6806106aa080c7ff577187fe0ccc19f8a7f15c95dbe00e801f06955db62bf8860aed722b4458888b11de03441aa835907420832b8ac45729195b9620a97148973211c25c521f8f52487a98bc3cf262d056e00d815a9aab21dc6aa55b5869256d2012c09b00493ab62888eaca83b1cf4a0e539587724e52992c5a52649369e6e28da6a9af1f5436e8ac31ace218434a94d69aff35fc775883aabb31f54438951b90c21b743428863035e535ea118840947f207c51f529da60e535a90fc825243d23ce42388f29f47055494e401180720042171c09d05c5298e1c68a62888f3e8c22353018902546a0add30102b534661d38d18a12b20ac84a431d813a0c72720c3a11c8147ae01491eaab6b202cada55cb8b0a572a86bc47521ad53d61a095d89e5b0d1c7964a13803253d2012c02514254d066f29340a673060499c52eb846e4baa2e7c7330b9d01f61a6807c84731b3411c42358e6e08d2a2ac06d28a9555e2df95569d5b1b7c7565437868e50da676c82919d94c964119324a5bb007c96e49ad8d1626b293fc33124fd40ce6d39032ab2b1914aca566f8fba59bab4ac6872d29552e38096e4a4b30cccaa544b3896649626a5c8251a954fd61a193f49b4b21d46d2559f879e567ab9ac48d2e695da633b9728ad671b6cb59545d869a517295dc093257548de2df9236a84f211ca13514589aa4512bb3c3330c5a20948c98c34aecb026c04e849a84731efc11c870caec71efc011870caec31ef460447c98f9208f4a06575f815a56128c7cb6b16a22c8c8c78aecaebb1b5c22486f8aeb71e3c5b6509588b239e484a948ca7df2efc9f7873d16395d664218177088959d65a98b25071a59d2babcb01166e3ed45b2542d979a50b45dc575586aa512448d575390d62052ba8cbad16e2381458a574f9c26405a4a8c1bd12a15d36ba687430e762c5aba6cb730e7a2c22ba5c9a916355d264d48b0eae8f500c5d15745a0762ea2ba1c5dd15f55d0643e881cae7f086c6c9573d8ac21bda511c7c514462814759573b9d9e1bda73ac73d046e0e5473a8dfaae731b5c37b86f929564292b9bca6b18515cd6b91839715cd5cce06f8370ae6352ac37b572f8dae1be437b972da9562b5eab78ad70f155c162298aeaad4b184430b855b0a865c14b52554196c62f4c5e596eb2a822852b95c87110295ca62e885cd10e23bdab93c3bd1035407e43e901e8d771aec359817d2e4b067c0e85723871a0e445755721ad9249e2b8fcaf50bba2e72b8ec5dd15e95c6e19c911513515c661db83c128355c5e487915eae2b0e8c06a9125a24a457ab89c38d21c55c467f68a04ae1f02f40ba80f2ae1b405c58e570b96a2178457557098e862c42b83c2071abd5c1600e96ad0c2d5ac696296b110725a32b81cb3d164a2d4c8eb8aef1e965c061ff8c7aa8132e149769408adff2d645a18b2b176a2dfc5ce8af508b23ed2b7ed02d231d5bee12c8b44a85b52d4a1656f9aca22d0ab7bcb9d17522c3c87e8b56adeb0c5c6af528f8ebe079a8e6c0d12399298e53191a0896f114c25b4483a51e2d320d0c4830342157ab79d6ef22d15bc6acb8bccaddf1e840f38b2aaddb0c0412856eb97961eec5e956e9975e1eec5da4da181223682aeac6e32ba93e0636d8f80ac9f0e5c97041f786863dd440681f72c9d5b9eab68bb4adcb52d43da8bc6adc705e475152038436480ab70d68d2661518600b9460adbf178457f4ee79dce2d1aa16cbc1162e50b475a56dd970a2dccb6dc5d917455b6635996d78af2155c2cf56d58f222dc2b69c3bd01d2072c9e1562f8dae1bf4b07822304364b3429e962f1cfa022ab17c7eb2c5d5b46aa38a86ad9f0b4c16a8374ad9b14dc31d860c934300544d056cb8f2e2f02b64cd4313515b1e7098386ad7b5af42e856c5aa2a2cf2b61c5d9174d5b0600e8108ad7f11a459e56bd8b9a2b6c4d256bb97061f145c5568b8fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x3a445d18b6b165238e422c86c121923a845038a050d4214147088931096d133e7b090f9170228d453e96bf16fe2e145928b3d0d8243243dd882b2e2208ec84a8ea1099e02dc45f50f9a1f2500e2ec8b6ea1f34a240318b49175e55d4b4e8ad5152a29345b98b31105638e4360838d09d21a845038a05141a43e470888a3234242f40118c0880c74a24a898e39140e2814506891f1c22381c49888a32082116441587bb07fe42541eb8dbb24fe0184791838d037602cc03182dca7e709649f5cb3b10122c12492c92517054bfe12c8b38a5cb14fc8ca529dab1e2cea7dad4b715ee2cb47da8b44a5075d345dc8b130eaa2dba790d3e72fa23a3a746d2ff1e21370ea018ba292a30acc1fb41f183e23a344a893d29433185c941861092a33a340f893e71106205440c872f0ebe0e2ca5789510cca5e9c5038a05141a381c67d88a3297e528c9f5845f1b860d047c08c85101a3e7436c86f1276a06f4aa38a189b874a8420a94bc92a3205401e85cd0ba23c4456d91770c2e055456995c1190a20341a38c4c83e33a344a8962903e10a0ea5a8bab16b22ebc5b6845f0e760a0a0f8ce8d12a207c46e186650d1a04242e985031d074d44bd38a071c0e3a0c5c08b7f142a2e12741d71f1d062854ba18ba29d733b44397870b14bd370e2e894c515a6042430b861101224a0a6c2cd9b173a2ebc5d68b6d1622378c72888089a331a24346945293e3530c6eb49259742182e2ec8b7085072eac5d68dd71c123aca0f8ce8d12a207c414144dd976e2acc58a4321871a0e545814283a85e3b446cd876526a2206ca5a838b077a300422f82830cca5e9c5038e111c0e50acabb870b124a0f7a141c45f0b9a174428180f905060f7cb398386850752d44958e1118ce281c6c282739d662eda0f8d3f31d1a25441e2881b23be1974139880b03e2137426b84db0b9a513c7cd81fb189e181c41c829f07f107ee4218563260d07c640593511802197437381f103f60c84344868d002e493c2e980f90c160a0c6278607107254c488342838c2a3c840a681d502660a0c9ed94e28c171994bd38a071c22182c1fd93cf08a20f7e1c68dc2864317342e88f110a2a041441c809309120fca139c3c5103620341a38f9f04e61a34a2783c507e21924627860701ea075415a83212cce0f7a139c3471f3e17342e88f1109b214340828de50c8e313c94e861706420fb413949519d1a27c468c86d90db63e7cbe1895102aa2e045be8b53164a2e2c5c196bb1d72209c332884d140e283470888a32f36055475c86890d1a5dcc5928aef0ebe2054972845f1bc2353abe4c21f0dfd254668c86db0db227c47468f9f02aa3ae433286890d1a00544a897c3078e108440d92e5276a1cbc07c884307fa5774bd38a07141a384470388a329464fac22f8f73092e0e0c0de833115cd5f0e36c86db2f673e7c08193b492a33a3468c86d90db63e7c0aa8eb90d121a3400a8665101627c43af8f43102a0e2c1e2895125cb313c41c829f145d25460aa8a1710863b3c1fe84350dfe03dc0ff80c701f25d14bd38a0725ca0cc45968b2916422cbc573845f12a15e9ebd997a728494b9648f8e1125ca5ababd3d7b31e3e573275cc5cd0ba23ae48adc5810c2d34664f88e8d101a0cbc1a383491a322e045a98b251716280c5c196bb08be0e344138e152a721d7cbe44d19af8620341a48347065e27c47468f9f2f961994a2797cf189e181c15a915b08a20bdc1ef83c703fe206c39797a7166e2efc58e8b79160208dc68c57a7af66281c70394a327d65e9cbe8c5d928f22dba8add15b2f9f20341a4834707e23e7a4d7c9af28395e9e5dc8b31162e39045e053eb96b62c1c5ae823727d5456ebe1804f101a0d241a38f9f13e25f2ca278665065e3a343238649189e4a7430380f522b60a7c1fb93c3025611441c580f92f4e2f8c5d18ba918ee4b9c70a57a793e22674bd98bbf16ca2f3458e8b792f4e5d341c188092f9b3a2449543f187e2210c2999306af973e7c2e685d1298a134c26c81050dee183430b86470c924a7479081d5107a204c9e157c9af8a1bdc42184f3260d5f164e88c4eaf871d7c4068349068e3d0c7cf83c5298a1a3408485d32c6b134c37b54c58b9a174426c90fb95a6185a746ce8d06823e0c6be880d1efa595ca2f960702aa5ed4688868d002a04a41568a2f246614dc3c44e8da98a3a34be18f049d1b531487d883328d218b4be286e30dca517c83c96351d1a33c462f563582aa3444332868d2f8e00541fe9634af8f20cc40f8e451d7d5f1687d94c510665f1404295b728bd5f16419921caf830b5c79a50fba98a5f04be190fb28d15f0e42f97c310161b8c3728f9f02aa5f145178e8d07ea0ab43468488af8b20e49838537142d5f0eb12880caf835f045bb85d928d15f06b12880d1efa1b947cf810302aa174c6888514ac4b0d1c1a48f9f0efa589473754c5a98a220c6be8349068e1b5c40a97bf9f3e00f4b0757bd8b9604aaa62c52d0dae4c1ca628842af535ea42754e159c2a213a866d0cd106d5eeea9c93eaaf7314f430a5403a8062e9abdbcb9f2dee2e8aa17cbab175e2ed4588873d285d5ecea5a8854a7e710c41a097b327e55ed60aa8e8d2f6a185abd8d66f002e50d4bca5657868210c4bd896570be2022c0448488af6b14dc919521d8a7e394cb07956f243a4042bd9c21d2f63) (ReplayFast.packedGroup 6 0x486031868b2d7a5e649eb8f1122ee04840fa852d094659e4529452d80c61a2cb5e97991e2245dc0fa82b329aa52447468cf1145d128e6be8a2707da34420fad7990d1611fcb3794df29225352090c0630d161d7c71784ce80c7048403181f507d34b0c9e941f58a5a0484b5e866500c64b0cab58f208243018c96192e528d2197409092e500c64b0c29696bd0d1253fc405921d239104869728063258651a432e80630a5a5af4346868925864b94509941b064a5c64a348f050cca3faca7f880b29ce0d2c00f81f903ea07bc28a82850ba60484505862d07d2508c25d43e99efe0ff425183e90f6613fc4f98cbf18fe3ea4b7354e7803a030ca7354ff9efa203428a86e523d54b9629696292422563c29696bd0dae2034b149211068a3e0c34494ff25ca022aa7fc6d70d1253faac7c03d2c5d55de06a8358a9ff1fac48e958ea4632ef458d8237246114b6abb96310a5a53fc3328f21a7ce4a0ca5795d1140e381ca518f2117025eec5c1563f94922a445688c3aaa3329045448ac9187553feb188f1122ee14b4abb806327a64f5ca6a86d921ce0554a6f861708ea156c159930b145d53569eb880d0682089437c803d189914b6b18852d00c653fca6a452dac624f5c2968d7d0692546436b97bf0d121b5cbbe5519aa323c42b18cd0d00c553fe3468689142658c423a94feaaef018c96183c12aee58fc7a193d29c1b0e44706563f80c61a3434492c31f6a58a4b18ca1308ea0ab4b03945f9852517ab14d56b00c5563ea2784f90ded55de03192c329aa4f4cab5c3c11e85535603192c31f6a55ac808806329aa517cb03815508ee11d46888a52aad73ed403192c31afa0d24788852d2a33198c0a686170ba214fc01f54d5a812583aa67c237160d53165a0974916ad530e5a6974b16c552e65d085dd15f152de1a0880d1f6a010c0aa97b50d1a172c00a80c706d250b6b1883f880bf2ef459a8b6300be2c6aa04c4db0b993a3636d86d91d1a533a9f9d3f30cba178457953f38cba2daa97fc0df1f3d47ae7cf91838206174a87dc45f06620e3489d50c98662105422f838d21c633ec6ad89772eea20da7dac34723053e6e4fc8db29d072bbc5c48b2514bf105463d465d8cba2d9c2ee8aec8cbb1764a8c44cf8b9a174456d90fa851f0cc4b7241f1ac6a010a031c1f1099e018c14797b70cba2d3c8418bbf16ca2f3458e972116011976267828f2f6e018c0f896bd0cca297c5038a0d1c22228c75c91eb0cba300e2ec8c02851f133c0f88e831fee521c5e6828f27dd3a0e26781f12d7a199452f8a071c223ae40f896bd0cca297c5038e11099e018c5048e891d0628344518e0723d643241c58fb50f76300c941881511065d74a5192392d4e16dc6eb977f062e140c7cd51eb973e2d6ca5b8b1324f22bda864c06303e2133cb5e866514be281c7088a091d123a0c703881b1f6b00f43dd8c03250658bca5192392d4e16dc6eb977f062e140c7b98f9b9c6a5c32741d6f125fe52e47418fb52e9a1eec9f94eb9ad562d2232ed6bf16fe54e4864448596722c145598b4280c7133c0f880631fee521c5e693ef077a206c3b2828f8dae0a3a031c4cf03e25af433285ef090a1d94b9397b714be281c708928328b65bc497f8e830ed6018cb7d448583e2133cb5e866514be281c7088c0314123a247039283009e3e6c242868d1d7232141de8883103600f47c0962f2d6250b432e94b5294616643fd8309108649cc22184410ac60754a6a81332a8e04c275cc1f1099e5af43328a5f140e384460194b90bb23a0e5c096bf2ce938e61c190172a9937de5a7908317165d5c5d44a5faad638e4aa6885494071d7c40a48bf96a60e5c57745a78ebe0eec22444cf899e07c4b5e868d0cca169c45f8e830a06174c0848dad1bee203245fc6e91e860e2c1dd88bf16822d5c5d48af3165245e422c9700917f5024a258eb912f2283445188bf16a62bbc5928b3d037a36ea45fc979141a228c5038a5f0bba247c9448ae915d62b9c50e8aa514ca2be4b828e1707fe019480e87930476431cbb545a7899e07c4b5e8665140622fc5a08b9f16fa28f45628b57173a2e8c5d48af316d620ac71c84590e6a1b041cb833921c61a844bb8a072192169c7089112917f07c4501876b099e5af412986650bde22fc664950f1e0e500ca29872f069a17743dd8ae92c7e299457a8aed2e0a531245fc8bf1d732d3c8419757171522fea0488bf17021eecb8148bfadfe297c39a88be94bf3ed45ad4a038ebe5cba267c1f12d7a094c33285ef078a206c7a1872f14064d44bd394b5140e297c7038eb90a06174c07c84cf069a4f7461794b52f4e281c7038f231da21c3c4948a052896182c5a48baf16e62f0419c8c8712ee1e6c8f5460b8c161e3c7b044cfaf4e281c70894c3099d538e5a983df1649530e600845f07be5a82501c72f04a617bc3b588bf069a3e0caef872f14062d045cf8b7d150a2d5c5ce8ba316d638e422c86c1219213a4a614a038e5e280c59c8b5316b629d45af8b5121ba2d6471c8469298b13a496b86c12987281c11d87a51fc624a48f586ec9407280c87cd4031701280e87c96bf16fe2e1459e882b1d4200f428185d314e6040c50150f9a1f2514e2ec8b72a1f3544c41584591ec23a8428185d3020600fc01e8a729ec317645b648bfabbe133e2678b41173e28f45628b57173a)) (q (ReplayFast.packedGroup 6 0x4bf40aa85cb285a031c40d83fd01920da40bf838b01ee0f149a894ff11e6281c9e7891f14c11caeb1883f10dba1b8436f880b03ea1cac049808d02aa39162448f928e57391405397570e55391672292fd0e56022c17d89029c8b4ca417f89030115284e047808906923e4a1f8c1f50d1a0fc242fc81f1c8a21321f8d63103ea02141f892c310be1d646128f451425217e0f88c312dca1444b0393611f3d181e3ec8fa687e3021468696312b5e58c4a21963103ea07c461894ad28c6240cb7f42b588be2d8a0f8c5870b161c92042c08503e2217c0fa868d101a5894b1881f52b6e532ca56936d1d5a3f7c1f882b507ee313cb50930687e356dc30383f0ad4314cc30a41f1ac62510cb188e6910be07d40f887592e02309450981532d42022429f8785007a1c64539570183e256bcb1856ffa6da5b920f8c1f11f455a860d681af2f2156d641b87a128893e4ebd283fa83e358c442f81f50cfa5b946188f932b6a518c9e9890303e156d63ec82ad0f1a240c29f80429f2719f47c9801500810bd617c82f50e4d518e17d82ff0e4d3c9635388149c1f518c9e9485f8d1207d6b1881f50dba1b5470741f5ac6207d442f81211e4a56bcada963103ea217c79281212d4207acb58c6f927a559de57d85e116e559d6b7f8b84ab6b58c442f8f252cea56d4b18567583ea58c442f80932d425aac30686170c7654340aa808d0a1e137c12489d10a0156d60fa81212b5d217eada81f5024258c442f95af10be58c4b8283ef0086134c37b8e0facea07d26cfcb730f6e2dc2517d0cb1769217eada9631145e1d640fa812110be367c61280149b3f367c3ec8a129b3f383c54d4a2f83ea0484b188a2f10bf217cadb8088945f30c46cf43ef82aa0fbc62f49e599e21842355c06b13c907d6b1881f501261aac36f86e10dba02340aa8c5f0c2e156cb3b8663a2ee198c1598183145d59de0fa809301225ac46868488a8c714f4a3155b5868e4f94b1854638fae389a355c0850d55229615183f88d575ac40fa95b7101a1aac04641f5ac6207d436e974b2e0205541f7d677114907d6b5881f507de11dc23a801687df518cb1895b50eb24f4c0fa9463068e58c41f79360ab6b5ac4a319631186211dc7d1c88310290fbe734978c83eb5ac4b1881f508ee11d41f794ac83eb518cb1881f50eb24f4c1f7d6b11f4605541f78c2921cd3e8ea3196b10c2e18442ad853f0cc6508c0c08fa321cd07d6a3196b12c6230c4b81970502a658c473481f50c2e1364ada570382a65c0a618d6e5014e30c43935703ac6239a4308861719e2156c29f8663008206041a4942d1f45518eb1894630daa5c0aa31d6b12c620214a315757860a1fa2a31d5b72eae20341f686172ee6532c26c9463060a0c04396577387d64b0c7378787011204a2babc041101a0fb430b8e6f09b25c12020c04100861ca2ba8c60d0c22054cb7284d9008530462878c10ae9758c4ba4c6d523455c7e43c8d06ae0358c436a9700ad7721e405056b1ac625aecb8f96b129be4044b8c97491e8a5d2aba4d6312d62537cb8c96bb20225c7cba4974b810a45dca65936d09be156c331916d1fbe0acaba4d4df14163094ba1c019002e439ab58d6312e3e5ac4b7dc5130b995ac632396b10dba2294b8c56b18c8e5bec45296b0ae3f317cb5897198dbe1b8487356b1901a0d1cb58571186622caab86cb8b16f25c262f08b00a9ff1ff4a7f4d9fa9be282c6128019002e010c6cf57058e521c9418187e8a6c33e9c3ec80169b3f4d846cf57038dba5c0432388a523455c06b188c5f2345518e3f49462adff1edc5c14d2f9a5e2ea2ae3c45f1c294616393824703e6571c97e503ba07646145d4503ba0761edcba156fb8c8e4c1c62782a72f51468e37086df23455b963948eaf0e495aeeb1886d527ae20341a496b1a6da1732b55c5850b021c92b50c7270b121ca2b18d45f2ed2018aae7c3bd1905558e30b815507da58c4406545f80c619dca2f887d1fd6133aa2fc0630cee5af42e6945f0682203426d80630cee5af41a085cd1e222b6c31d863f2a1a185c91981552332085c021545f80c619dcb5e81212ac64f4c03186772d7a173456d861702aa3c44a8695cf0242558c7da945eaac74f5c33b81210b9a17447888adb0c325434ac7861727ce055487395c109a61bdc3af8e09295e57f4ab14e8da8362bfa704d3e7177a2f4c5e58b6316362f147468e0928395a6608d86b4aceb04849e95673977e2f345b28b37163a105418b823714c5017e5de8bd317962d8c59a805f16365bac190833112561cf411b8c670e1a1ff470a55639832281467d9562accf50b451783470115488600a92209fc30cc47f056318db21b6c04649038692240ab17c2370f7638526c4cd8916da5c245d5503796b62c1c590903716b958a65c496df16ed3e3640f8f8cab675e045a441cd839a0612ac7c6d709d5545e8ef8765102953fe400882717065d4459754e7a3be1d92a6acbc72b662cdaa48c06d189949f6198927ca83742ac57d52e589d6543290ec7912a2d3c8650f84969d1b52d44b04a2786620e348664a0b90be054ca6f8f290111217e047809103a5048643b885e80c7018c34596bd233e0482251c47910c9048609080630d165af4bcc84a300c61a2cb5e97990a5a0484529966f27a514b60488c6109025e54b4c44a3987a4f4a0fac0912f19) (q (ReplayFast.packedGroup 6 0x439c27a8d7b0eb63d9a1b4c0430daa203463c868b00423c4cb34836907de19143208643093e40ec443875b2712090c23e93430e490fbe78986d5101a1a2c3068611224250640d380c5268200f44a2436998f21a2c0108eb31d96190c38a4043a9d24f4c345861106d218348b8966d034a4804672851100865c6440683431bcd0da663c8ff50d163acc3ef83ef2e3253a4308975102a60da2759c68b07e200846308ecb25fa190c7594c798d16356466b955101820694289851118f2010c54d94351e253fd6a74868b0c1a18448b8871520221c649fe8ff4a0231a2c80847158d161844306802107e2317c0a995e121ce1c5400b87df1d9521063ea886127421b7401086431e3240ec443847d1081456e36a96ab2e7545263a88b6ca1a71d1c5d84fd597961d145d940898dbe1b840444de78c1a45c43088dc510de434cb519759017a02440368543003e1b7c6f34ddd9faa1ae224fc021207621a424f8cdd1bba3a8c8ad938aa2431834049808f1d9e59b224fc091034e286430b801f0dbe136424f503b8fc24acc430847b110d4046a0c88689fdf374c8e24f8596a247145844ee39dc62d5a7b3c80d06824f5c27a80190902054caf94715aa4e203438a93db10d13aee21383230975010636a84f527ae01044064eb38c1a317c4a24041869201024a2d6ab0dc225124d0d36913413ab63a5874d1611383e20a86b89b0b09149c44cf1a6160fca0e9d3ad0b810086010868b0ba21734289851103a62a6c3ea8c572742030c7cf8ef52a892a6e4d28543143201ac89041d380421a2c2e685110a26510c0e983ef1f3d074e01080a598ae1f5436e8fb52cde0d240ea8a9b014a074a348c80d0eb2510c1a48690995706ec24b4c5b8682537421682cf07f1304626c8f7895971b7c4064ab78daa4272348ccab00811a3e1d08ae4814b1a3c3488018804300844358871014a27945658b63174e2adc34585cd0a062f2c5de8bc50f6a2ddc267873b1c66381c4e7880927a649b458d4ab7acde3ed455b81d51ecd2b2e4f2868b0ba20084435852d1822173428180a5099e3c4456d89c5270a18649e993d724da57047cf880d09ea4c0419785c51e2603243d9949525062b2c66a92a1082a0e341aa90cd12421ff475d4acb97822b2c5984c11acde3ed40ea8de495972084513c415144d075634787db0a7a3c6430b86e32ca505ee0ea817b25ed2ade048967894271f74aa249e58d165af21a5c01d003e0d2c7be49dd81c217124e2c3bd17ca26f601e881a930b2d7c373d26916c5008637380212cde5e7c34588610fb6294a373c68b18b62182010c0210d1e21944308dc50b0a1b9cab193d28fcf0eecb0d46e780421a3cb5e40218dce1f9c43086910032005400b89dd004237149e446e7acd20c14ac14539878e2062052c873137a14e48f289850032005405280170dce010c61349858d1e3592373c8730a7247944c289bd002a005ca5d45398a721a3c8cf96bc8a7314e44de887313ca005229cc9bd10e614e4347919f156d14e65098539130a26f481c86e7138a022c36d93d2938b14e450989850db24f4a373c0170dcd26164398dc48dcf21cc00c87e70dce218c6828479138a0ce44c24a138a7221cc68086d72ba914e64de8873101a14e400d83471426005c3478ab790c216148cd4a1390e626f429c8a13101a37140f78343003640e423d886305f22adcb3e96b0956f3e140784a139f56005c3478fcc8a7321cc29c880d017e59f440a4539937a284c347808d0a72467c8cd4a13937a21cc5098fab29b5284e50983c11d8d284e406832f137a40e443989c513cb11ecac149c5a29200644e28ab70fce00844ee941d10c608dc1cd89b908a23fba4dec8730d2247ba4a8c7d923e11cae37c86f7044a01b427c471f96762d243aa8b048cc75aac26c96e485631f643c64121ac6207d4090869109025e7c8cf93a1056221aca21815309021a440478f93068218444f2917712a104860fa868b024114be43593d287d31b549e943698dc20d1c00b94350fc24612090c12103ea58c41f8852f06d21d6433183e9002d198eb188759024214bc0fa83f10cc61b7c38a8acb0042023476293c88cc70484297963103ea0fc433180191082268401087d52b59198e0fa96310fbe02346088ec5202114beb1881f507e2006c0aa8c5f002a185c3ef853d0a5e3b1433143f188fe4aca1b4d63106d21b840fa80170fbe5aac434956306d2005cb1881f507d31f7c7628e0e86d307d4b1883690dbe1b545658021011602343c789a086d301041b48c31256600621b4c7df0a1e1c92090c1f52c625764438867b05623594090847f286a3d9c00c922083eb58c40fa83f10dbe1b8436e836902a606bc5094369ac620da41f886d50dba0fa21b4d63106d20fc436a871f2346055436e86e110163914a16963107e21b548d187170eba1b740fa866527a610c4395845127ba174c07c81032e8a4f746c28cf118022154a378a072d3e240e70883de8e5758c41f886d52346240c14881551016441c38b86dd0d7e1cac50b85250ba6040ca8889bd2cea361681d946e937b3004a37845f104e3acc4de877a99e32d645178d848e57313c678471f83ea19e4b1883f110165d240aa8015285a58c41f886d50dba4f4c43b863d260e31f450b4369ac620fc436a86dd0dc21b7c40581f50cca1cac38f85870086) (ReplayFast.packedGroup 6 0x23a26fbcb3706622d945808b8b03ea2d3c1ff833f1236307c93f80f91ab237da7feccc9078a0f041c588150ffa2cdc1988b8b160203545b2950f175221dc5e984150c4a43327e6cb8b137b26f42e04f6d8dae5cbc7b685890e321fac56d956e9edb1b5c3c2878709b22b6ca55875b0dfa4e7c5354d4783f2351a6c5cf8f1b162a8a77bc6812e513b866748ef70b99223e20a8317111e125272bc41508be47a48af922913fd3796708915e9b9b17048b895429a53216442d81b0807f17342e986930d2a030c01f8de50fba395a670c7db0faa145265ec6d70dfa088c10d92cd0ab601ba65bc6430c9a2cfc3348b4099235a449a24a9b802a04dc01e85c12c61276e22f92571ce511266708448831706340c583828cf717945b944b3a47e2c02010d3b9002b0054bb48015196e00842598c91179e2f24b458f6c89672a6c010801510da2f3c4ed8b4b104a21d45b08453067219ec8a184b3268203e408289271b9a30f61cb8afc8cf7005443689db0cf65af400a8cb70fba19ec7fe49db804232dcb3789da804332dc00a867b00423f340108a9b802a19ec7b2950529fe06ac6ac4021996e008429e8c3d002a19ecb5b401980325182010ccb70042005433d886d220a5af2259cd590029008665b801510ea21b4882802116922f2c4128cbc804332dc00a887510da441454d867b274212ccb66802109f21f5469487a12ce22d62694c6dd1a520e6454d80150cf64e8422886dd0faa4c04af4892713c63b84739822d0e5e1c9a980c0210b654416b3797b12f2e441265bccb7179232dc9808bc2aab32744a865341802a19ec9a055038f3a1e7c4584cb7996e00848214cb7996e00840b9540f8382126265bc0150cf62a6c7b28cb72a052a6e00a886d153512464bb849107014c06980940eaa0b54147b253019922005265ec01516922d7c19c8399197a249c6e6919181f2356265ecb492aea33ec4988cbca1d328d455e8b3d17be4b8a65ec0150cf62d248748b5e953700848c8468b8daa4e7a0eac70b197a39ca00ad3010d160084b1880150faa218443993a102422a6c90985d0802b1a2c98080212c6204840ea87590daa456c406860d0c2e5b8c01093012c6200540ea875922b61b54345860d0c2e45dc0a3973d00dd55463ae8ddea33350a48cc51f188a60e341bf41d5a7a6005601093012c621a2c4358ec510ca1f5465b955100424c04b18868b1d8a1f544358d65153600548f881d4aaa3008498096310d163b144358719102944de4979136a033406406c4a1982a62862aa7cb5b16de20245895527a8e2502aa62d4c5173d32de0d581a7199e32daa88d323070553fe00a9742a74f1ea49d3921ea9d3221c4324e3b8f7e38eaa6dc1f3049152ee11b826ca3b749448ed54ad978a2f2c39c940ca9170e4c598543582860f6a543c6e1150d506611083b906dd38ee11e8e3aa7fb1b549cb53dba00e0aec1eb53c988a62d1a9b4c14311ba1e3c3fb53618ea21d4c58453298f1e2dc297bd0d317922ebc3a58b72a1a74bdc8698b74a3372dd42748bb098272df46098b9c83ab00640ea4a9b8d160084980963125664ca4980868b004258c404787e102424acc180919b01262a6a980c02126021b4a874c33921d14d0667d893121d14ca636e9422a1d310148744ffda5661b747fe53239682114c5ab530180421d8a54dca9b0ba14bde3a29148a4d30e645ac522198d25072900c7932f4110062008c38a337007436f872d09b2466a8f8c7590daa5b926fec4051bf947be36e875d12a146de14883dca347518c3c3519fabee35da8c2cb9f0e7e2daa890cee31681439e1fe8060a0a3522c5c2503b91da2dbc3a88bb8a0230cc435c4ff5811e024c9d086dd18613d9e0bd812a9eaf48d44084ccf999e185a789caad236e2aa2765c0a721021cb2553caa7163529be5d78b9d15ea2c44a1f8a6f16b131565a08ae918aa2ce2759c7dd0f0d3a5e5d98d6b1779379ea2e8bdd1665364e1c9839f15cd35ee05f8f9e99cb555c7784cd7843e0a1a667c58109b2286263cc6f70dfa1cbc0ff8c1d999e204260dcecd1669282e5e58b3108162d224f2c6e10e4d26865e286c3176514b6774884283ab005c4d0408b8dbe1b84045404388f61f744334021808627940ea868b0a5a0084991966f187a30744edd7972285075634580432d7a1a2c0ea852d0c72306c66b966f02a6379467449a5844642c20eac68b00865af463c868b0a5a4c8c60e89a508f2109c5058f1d03aa41442f289da983b190c60e4c7980861a2c296966f2d792f664378d0094a7201c1ec49ad82fe1c52296c68b008614b431c955891db1ce439f8b72917723b4604452d8d16010c29696bc90830c9c45d452d935a008442086430c824bec322868b008611e478994df0a5a4f4c9eb90e70db213d4b4d86f714a61d9c10f8f56935b1a2c02196bd134b2104321868b00860084443852d2a0621924a2c73317b12106021868b1e210da639c83688e2b01bc42182d70df1127e076837687df0e9470743698ea22dba052c2191b25010e02180a50d160da431c884086d34e8436e8c1b0c2250640d3803d1861010e021868b06d21f7c3f083ef093e456c4d285d0893f010c1b487df0fc20fbc345849f25f61b5401e8719135a182499896a4893f1b54406860d0c22553c74b80c52cda4db49fe43ef8daa203434593d70692)))) (q (q (ReplayFast.packedGroup 6 0x42b68568ba6a36346c419c8b4c8b97172c0d696e4985b0e8418b820708be363c1988e17140e357c117891f121e104420987a306ae1b1461641f7868636b49b681f6a3970ef492b80ed2cda04bc099887923955a8e3d08b98ad431b5480592dba5b61ca267fccff102109de0c186e304ed5a7e0c186e30dfa09de2b084d504ee01baa96c77d2a595a6e560801515c15a464118009015a4c944c585718ae214aab45c5c30b8a13dc32f567d9cfa3e047348f9f09ea32f488c566da4ae27145f2923f2ca7158432f564f8ac2170ab25d00b0a221b543ac8e3d03d609c4395562580d2197ab0dc3fd10bd581e36e8e68ab3f179c5b8504599f6411286dd0db13e510062018400a5fb2f4c3348b98811b4af43c240898dc20224045808d25f9554e65f8d96aa9b170c9bac0e727ca3e7a309c61316c9463e0598fe4a2fb4fcc5be508387f20fcc0d38128a0bb420cacf954ca007117c5aa4fc796c618945a94e499936350404888ae996f0cc465b4e45a5a22f4cb75884c9c4708dc28387bd0e2137a6883900307e91c8640f88370a9e058c76c44db9b1e117c4818a068457170c2e2856109f600742698fc7021207de0d685cc820f2d9459b8db717a502feb29886b10f221dc0fb881b1c5e33241c5810709b608ac32a8643107202fc40586dd0dbe1b8492185c50192551caa485d10a26199434b848f25123e2ca25872111e6281c48f8de915ce2bac82e8ae89bd359a48c785e7165259b45ab40bf901a37a40f88697035a174c28884fb0b8a02fc9ba4de98b9a174428880c309f64dd2390cfcf0657251c65f894b1c223e3c7538e388457136c0fb8e2f2ca621ac40d8877020e013466488790b82170c8b8917d0456274c269851309f601ac03680f11c9202fc34b808f06560a24390880c93a7174c2e681ad2c0d08ae138822b09f6490c4e9422b80d601b4078801b0455136e0fb81071bd21b5427b84f509b6170c711821f042a01bc3f3c0e51f3d136e4e88eec820f07dc40d838b199238bcb29887710f221ac3f38de909ea326c08385c3274622ba083cad301f23bb441c821f014a1be46bb8f9f1016041c26d942d1c89136ea2584db16ca2ea45808b37169e06f47dbcdbb1a8649fa26dd4b52a6e281c70884da9bd307dc2e097c91dd932de1ff90c31b751f9e0fb8e2f1992589226dd2891c710a0ea16848884e706b445741f7aca61d7c3ae81f7272a1cbc43c886b05063bb42e085c3193603ac07080f900de13c47cf84db04e64d4226dcfb50a5909ce76887e7296a24ac7088c67140e5e9c33285cd0a061c2ca128272850721ac43b88790506174c2e680f90206041433284db26a25e9c5038e110fcf37a43f38b59196e2caa750cb29196e2d5a6f4d2ed16be0f7c5984cb788be0f7a3f3d3cf0f1e57341ef8b5c89b70adc0348fb70d2e160cb118ea0850701b4435810b0e5e21dc43c850315b642044ee85c522ca03243f384db05064d4226dd3a509d6136c7cf42839da252d41418cb71bd250ae4138829172537a6426884f08be2d5c3348b54996f281c703870b285522961a388a48fcf01b484085c122ca2b6c281886b0e5e21dc43c87e71f9e3a84a5a8de9003e14542c385d101f2554c7688cb6aaa72ce45ae968b16b532de65b8a071c22381c385942507be2cb265bc84d1cf232da6f4cde91f3d3a861a593a51f3d1f9e9448aa115c22f345b28ba9176a2efc59b8b4f1736420c36083ff10620e341aa89211236356c6338c1f11d22524385927f016a42f43de8fe483ef1d74b2988130ebe1cbc43b887910d6586c2e095f322ca3bb441c87e72aa6202c0fb85d10ba619947c3850315b61e14768944b1d424d44a5a967c9d432c0457b8af515f62ba4acf8ea083ef586c2e08eed0eba57ccb2988131072554c197880b043a01340fb87e722ca1d7c397887710f221ac07c8dad011e06b412885cd050a140cb258ed12c9e2c0457b8ae915f25a2eacf89f0ac9f512cb2794b52cfa32dc7a58a071c0e1c2c5c88669173d59f67c78a071c0e1c2cb3ccb9f0bce2dbab27cbcd16ca2efc5e390832c9d586e3ae875f2c3559c6aa9806eacdf179c594566d87464172b34cb410bce2cea8becef10c8645f2b29c8151032477c3af875d07765896af9961b9936581c9d1c091035a4e8ab03c8af0212170c00e95f78caa13eaaf9c5c526ea02ec00e94c8a37f04cc09785c902fa46fa832cb8b20ca177c5e84c418f463102832d4211716178458085d917522ed448f887720ca3facaf98b64a0cb21dc7f591df16ca419458e55f39716177c5e8841507fe2f4c5a785d92b5a2ea24efc6190b86170407080eb09ee13d44ef80a500dd57865df82371a3557562828507181912ce5d485e90965405680a8b99174e186c5c455ad90ee47daac1c6d112ed449620a9124aac71d7440b4543ad56150aa87c80b09bd53fe5c787a11729518634985cc826f005409b53b9887259fc03744ffa02a13fa9b3c439272601ba942c3ab066e4a129a2c0ef00d22de497c8b010b864b649a0c5e717514c060c185c2a5f349b4027925781de0ef497c813298e30e5411b8c70a45316945cd4cd9887633626bfc8771afd450e328912aa20b040c9b34ffd9bee3cc4b184df787823ff41dd83c51bed3ff61dd8b3717160cc41e28b0107822d945cd85a52a1e2ea454f8bd325a2105419f891b1ffa) (ReplayFast.packedGroup 6 0x1694487832f12521cc46588e070e1e13a464387a50f460774a2f8fdb0bb22ca20eec1dd0c36189c5628ba9041622c450a83370a0a22426dacf310b4a1d1c27482530dd221f4438887716c64b445e98a5515ba2a7457f8bbd0f761b044b08a071252381c48786ed1d2e07743d287a30a0a5f443138c411b6a082abe8c90f065e13a43748fdb2556517e494897f0dda16f40ff80c91cc1425e84b83c11e861964b5d90a18bb2391284bc847208202ec441945e9c8b2dcc8268b76929f5a8c5c746598242196405d90a12fa2253c30c81210cb23914784886b171a42bc2d2909717522e8c5ab83c510362dac7a18f310e5e2e746098b9f0f761b047ed8a0712c13f6e494897f121e321c1a785bc929f1974be881210cb23c244358e450c320f147a18f311fb6253c33490849fb704844a7908510523a14a2985a5105228144ba85fb140e381c2ec8a7914622db45b786c1142a0cd4487856f099a0cdc7ed57d182421964784886b1c8a186453e8abd146a2d4c5be8b7b170a2e2c4148669291e0f1440d8b6720a23d0c798872f16fe2e0436087bb0d42358c42681b70376282474487a32f415f3e3c78b8eaf970fe41f981a709115f261e28f30af87156c95e4f09a8be3c22bdfce331725359e6b3930f2f77120423f8016a61f359c432930f0d2a005ab8bc7dd2d113c2678491df15dd4d069a08b00a8bf477c9f94e458242343432c4e0da676170c88c87e691774c2c1fa44ab86623832189cf7d1f3d0c367228bbc84d31d64bdd8ba921265c5c5cf8ba90eaa381c118834d0dd2094c0278e111a622b1454282371c4637ec3888803100a09a4186831309562bcc022839b04d6444c45d820e89570edc6668d5d175238444bf91cb28be40545be84ab0192145c2de44ab9aba0edc9e1812f0392070c25580f90206056494c8c17168109a65cf8ba91c0e08dc38885031bf620147088d312f7e0e6c57997c303fe147c13457c391862d0471a9298af7f08dc7088d3104da3114133804508d207fc57988c316815c5ebdd8ba921261d645cf875504a6381c7088b5725ce0e54b8b8dfaaf771d643aa928704a6381c70894c51ce2528ab19c2af2c655ede3e8846b109d418e3659062af6b11f423d8016ab3b56745e74307802e091c98a87d9060d00c63418030af631b7c28897a98b9a19fc2e54bed89f62fb47cf45cb8ba6172c2e6533ba5b24ceabd2c19f0d695e7e37c86f7044613dc037579981de193c2e141f78daa37cc73e81f6aefb2c043db8af898b3316400b56e5a69a1e146128531002d33f60f896e483ef07dcbbe49c193822bf467e8b869d6b3ad45e65671ace22e3abcbc66916f95e565b5866916f15e4623b83f2af1b1f5cbc3c7d9002d5dfe23b8016ac2f01bc32d83272c2d5df61a1936d0ba55dde7e7884cace31d145ca54cb90160d0c1a294caab831edc5e44fbd87663ef421c9670828f051c30a54cd970e18945cb4fc18db657047e051e5979e217c5e8432990ea4792166c2cd0651135e26b801f29995dd61168e14aee717945ab5771a2f23a9c80b51b5a36a42d2bb4c1eb04915d6607c9786aeaf17945a8574b81da46b2ba1c5610306197a383c339183e4a64383823b1c6e23a2b44c6950d26005ab2bc0370072346aa82c84d05de2142a41c75d03cd06868fb93210d02541452b9483034153d636b940990761bdc9bcc561135547fe3f8849aa333295c43b883d07fa47dc198927d12360d342f08b3b153e042c2d885e110320f1c3ae963116d22dbc2d288312d11349e1a683ff06a6349cbb893049c57178459d4d27aeee2dfa649cd130f0e1e2432886e30a812b3ea4188630b162192060d3ef179902ee0608acf017516a60498488817703046938ce30b5221ac43c91ff068210c4649970f017650b4244848f0ba1317e42a919910a103061a08c5f142e16a400d8ce310ee20346be8e2b01824ed2715c43129ea01a4036865b193d324e50b85a90036338c43b83410862372c03680690cb649ca567cd270b52285c671886b10f221dc1a084311c5602fc77a893b09120fe404980c1159d317e2d4843101ce38ac1118eed0b85285e2d4801d0036338c435887903ea5d4462f8a171926595c8514d278b52006c1a084311a4e02f4a2a8dca8b5316a464f519990521eec5ca47358e6a1c322d4cce310d621e48ff834108625d442d491991dda195c1518f9f2e8620342479408a33346640f682cf1f3e4de4ba586d910194de67cf80f300de0dc46e5856110264de2ba8c64303e95d2e03481811b9547fe218883d068210c41de837101d247fc09080df1e360dbc0f682cf10f221acba1808f05663e7c371806f012214d43c287eb2e8b3cc47f9893aae870d040ac942d0912393a986c341101a3f04371810502b253d278dc34108624c3478d573d92760dba76ac8731f563fa400b847d1da95cee3348bd4ae531a04a825329a6522db27fcc35706a605b41658ff8ae330e7411b80868ae734e43e785730e21450e4368d13228620f24ecc82d13b1439636b90e4ae0721b48fb57018eb61b5439456ff840638dc4bb56e38a9e1802a28c3a522bd492611b884f1c2a281c4029248a24b117c1c683312249005e00b9450ad9b170430284dead6f4d34bc956b19106206273fc45f1cfe213c42a80f90ffa199479d81d4ad4b326c2e244cf8b0e133ab27d64f0b89)) (q (ReplayFast.packedGroup 6 0x2f045d68b15040e1d2437683a10f61609e27b9308ab972d744138b64ab632cbc4138b36a97337140905153878a558a410d31d22a639046b388209f2f120400b4e419f2e56c45e24821a63a1ffc05d8d0d10422edc5ae982729724fcc72054b99042454c5db931d10d634345ae80bb165e572c5d689af162a56b4410915310d6609c5c191df2971609e98e91532f9f21ac86249af862e08dc39e838d10025f3a410d31d22a634344168b5510d62e44ae589af10415f3e1038c7504ce1ecc47c8863183e1144622542b87f250b415950c5a18a20ea4d7d3f32f9d20864168821173247dc4d78be2a2a750ac5e3882d1735390638092832c624c74a1595cb0ffa39045b88b15165e2f1c18b823710d647dcc13982b249539063809631135e454a718cb5f16622e5458b8bc106420cc44ec82371c821b2449389b1179a3114386886b1c6160ae3d98863107a11441fe8a62a2a756b4c134f6196420cc4c1549af905a1ed45b48b0d135e2022616cb7110122c523ccd05522a6514c7b0879920821a642ec8a7914622ae45b49795105230b2c16c791172560ae58387e516b960a6ae381e7046e2c12c13c701171a2ca45ab92e7215e0cc41c69589304a21acae38ba8b04b20547588764ab8f1eecae352498e022c845818b372202117c924582388be27cc4ff8cbf1146363c69b884f0932482433987c31a69395e19883a11cad608643594d6b03f0cc422f8d5e9beb25d46fa4e7b88d239eac0ec5e115f1606e04881c70d06157a772cee51779606643b93d2b02f252481158158bc23912c09cb2530231784591468fb0222bac3478ae6b02360441d383a3160d604659083ad16055f760f38ae8ab972e544168bc0ab6320b45cc50cf96a6433c5ab5589961e2e84ad88ba2a91f1f6c3ee8016a3b350ac5ca86691d1d45f657c958915ed3db632e917c997b4fcc36b835f0eb232f4b188f6d1d6221ac43b8a9395263e92296cda30a592a4e36b8adb21ca2a4c3c24fa58b9a174c0d68f871f4a1a5a7b6ccbd0176003c4358f6d1afa17342e9834523b132f61af87591b4e35f4435948f0b8257cc7a680bb1979523e3ac86d709ea326c0618f9f03f204243c58787011e572a1afd3f3153e35dca4790a5103635f41af81ef1af654a477897daa14b1b5c37b8d772e5e52ac05d90a4a91f1b5c37b8d7709ea13cc26a972f01765f729f9c0bf0ebe38bc54f948f017e1d7c54f8e2f27e55cd63af8d94ae475cd4b918b20b01f1d7c717804d0b4d60362ee907e9acf21ac6b3580b868a4db496d5809907a3ba481858078b624fcabcbd79716f560165c885a51701600e5b485a516cd60065c785a516fd5ffe58685a516155ff657785a515e15fee2f38af693a717342e989d3035a22bc2e256bfad7e2e2a28cc92b18ce345c4938d530d8208dc95f8207278214648a057f99b8a58c2bfbcb6915e217845bd57f5964e169459257f396aa116459f40c7818e3e7abf8c863035e2182bf7cb4f06662cda98ed31d168e20c45c95229a4522e2a9bccb5d1742365c5c94dd9a6f220ea0bac8731bb1033e1a08431019e0fe405e81751e3511f6432847d002d5b9636e96e4895b2dcc5b884ad24354b6e96d8724a05b1164b9d902d22f55f7e1a197deac0b0ee4b0241a190d60682bf6c2710df13ac6758900e8d17144434557eb8eaa599abf4c6f709e601bab55cad72d5645126efc75f1bbd40c641d9031107931a6634940cafcf31a462257e59dd6344a671c6691bc5003e671883b107a003c0c18cbc81c7038c7cf46878d0a1a1a404c75510115f8e1de8ff2afc321e468248ff8eaa0eb418b840508b223fc6c357df86820d1496684d51f3d4c9e1de9326a01f1b5c41e883b030601bc16b969f201d5f7636b878b15ae29ac98386591085599e4048e511cf13ac641d8c7d0ac24392343c687002d277eb33942d03f23ac24d6c5eb16f1039607286d7069a1bdc27b89df17a65f6c3218ef1135a210a4efc6d70df207fc0728b1d169e5f745808e5316ca0e844ef8c04afbb2d3c20586d70df207fc0728b1d102a2de4199834d074e0d4c4908d1704b205f643e8bcd24a62d92072cb4f0dae16c437b86f909ee13d40ff821f042a01bc7cf80e50b86186432b8bd32f1230140be839116015f6e36b86f70df22b5c53597d9a28a16143c357d7976a5f5636b8fb51afa1bdc1a484f51f3d0b961728770afa71b04363823ea96f3e3431294fe8b5302442d4511586820fe2605c339222a3f2a267c7870b0a1e2a113c7d71815069e0d38341055a50b41f9830515a6133c1ba837101260d047da880d0ba6089c37194b700da15047e444cf868250b405e8f7d090f3ed47cf41a7899e0d040d3893b055e0dd440686e31f3e551c05e83f52fa6121c00b57d381225f4424441a787e60fe4be581a715a6005cbe8c6930ba1133e1a08f2f084a0edc49d837107e65e441fc8475002e02f40ba8ad302b2174c7a284cea8bf17845be53019fc2363a7edc5610b893f3607593009f670c5c3a482669e63144c0f885cc82fb2e2c0be8e538786206a0bed345166e3d34198817d03021ba45b28415071a36cc4fc89ff123e3844451806124da2c740278201025603e4af0870100822d3c82e922323e1139630c8fcd1f65082e72985590e2a45c20f1c1e30e621b0431186270f4a139437681e30662082a0eec2530d82) (q (ReplayFast.packedGroup 6 0x29fc5c291cb1661139e00a8b9510462034734832f1662081c5f344e383ae2f2c70c8759175e0214a6b96ca83af38643ae8b170eb22ebc673872f010a00545ca8b7315aa2a54526886b1ace3214a6b880d261e2d2494492c7103240e45988bc12ede1144b4e838b16be081c3618a7f198e381448d84e109ce138c5c2879b125e27747cf948d03ae3fea70cc0852ea6021470c896729ae4f4a70cce2f2e4e2cc41988bcb010a00545ca882310e62d7c1c688711746187c20a8d7303fe386458b82070df22eba70cd72716620cc40428015172a1b7436a97c9103640e440a972b0f622ebc58b838b16be21ac5d182071796187c5f341f582064cda042cb7303ea3214916804f09722e140428db190ee5b6a25cc3bd247e472c3588e46810b07d4b93875925962f2c9168b1719ce32145e68b8509722d7c9768883072a36c43128b950cee02142e68b490e320ce487195e91ee136c69168b1716be0e545e58e69175e2d24822968089732dcc5c281f523865b6a0facb3109725f2458b838f078633345e695971c3211440fa830b1b6239361e1881b19ce4e14a21952b26da3a4c01e96cc9b63206c6738ff3175e2f2c3cb8bc12a5614447d24d739ae60d4a0facbcb162e0e3c02792cb07860cc45b98b8503ea2e5431285d9174621f40e78db1097e03241fe90cc9c3312e41e18ff3175e33349658bcb16620cc45b98bcd21c6356c70c841d14163934be4881b162e013c67382070f2e0d5c5e080c92a561714099812f17fe067c9a64e4d8f5a25f456a8a95149a2e140fa84e9172a18942d285bd12ee1eac8e64e1999f61eb46ad8ad5152a29341a9883706aa080c2aa91a50c3205bc06488ad12ee170c8438b8489732cc41988bcd15aa2a545268b5f25da0e3425c8ff3175e38645e592cb22be1054871891f19f633945c291a5219138665e697c91036206443b95972886339cadb952b26da17342e98665035a03e462c817701263f7c3d896b70d2d339eba48717230512e65988b5f071a4bb41988bcd15aa2a5452683c5162e339c40586dd0daa1b84ba48baf0206081c2e885d313ea144c38b8bcb153e022425c8697011e06a40d78f9299cf0f146738a4d152a2b545e68b3106622d7c976838d078a2c5c4b38baf040e27d45e58bcd2b2e54aca5c8511172a17342e988290cca03e40bb49f5a2be10544fa4ce79026339a6ebc35f0111370e798952b0a22172a673cbcd2b2e2034a95851125b933966d9901b2249304600f85112d412f9e7268db2959706bc61842d3817e285a078c089002a52bcb18881b0112005440c95e711063d0c56580891b8652d4b18803d0b824bec15c85c5019218642468f4d01121ec40788bc115a229245e28bb7162a40fc597838f046e0cc48668e152be61074238846f0f4e042cb1f88970cda23940df8d6281e352d4b1892fb0e5e02243d8937717ce304463382d705a62824ae8884f0cca1144b5e94df235e03c408d85d0982352d401e872f01121ec45f38c6714125744427866508a25af4a6f93d719ce3e7a5f3c01501121ec4a5f8dd70a063c543c88e8e959758c440d803d0b824bec044801510322b2c44184372dc12b2eaf39630950f03b48e04a5b9e3e527c6eb4a17902a206c1e088828cc7202c75e97488a872c8422f8b3682af041452d415581124f4a079c80b018b0d0cc05408982aa022406286630c7a03ca062c0890c8e192462781552c6200540fa87590daa1bdc052880d018a07c4b8284d31b45031600a80c509a6055cb8240c58a863e7c0628616924b58c43ae87e9802a3ff2331d2c30fd2022462781552c62198c220892510165cccba449258112313c331844102aa58c43f48f75002a203473e94cb124a38649b685cd0c0a543a492c7592f59208602791c08cc7022431e81552c6200540fa97c90cc51fa6044863d002a05540fa83c3078a0ef4331d05d04b2110ca434177979a136c5984089aef202240aa9631002a07d4be481770eb21b546f997272ede1be40f7872a82ef00540aa81f501125364b1897c90cc65b74b7c934f291230bc6cd93290f6e1e3c0bb466382aa2492221cb4716822d2459c8b0516761edc90d8e51101105deb338b108113022441d887702aa03ce32e8c2e811302240aa96310daa203406286150c22428c84e4089811203cc42181770c2903ce04481552c6200540fa89ef01e62b2c7cf40f381120554b18801503ea27bc9f2408b87762f9a044c01502aa58c404580890a663e7c370884303ea4b0c77494cb1019022e00a977902aa58c40fa875d0eb2516c41d881302aa58c43ac875d1086005493984430a6603cca658a87101902260458c110112150a1b6c5111ef1022e2c287e92d5a023c0458662858705fc16b836d088905560aa8ce522c905568b286432d7605545ae8b5f304e56fa0aac6432d76285c00a87b102aa2cbc5e385c11de20324c138bad017e2c541d082072b9a0cc486a4155942e20840aa95b1175e00545e68a171662190c41987b10b823bc407080bf162e0b0c7cf947d09a619942e980f909b50b0e2e084e115aa2a541e7944305862ee2ad8c6431893609c2e048218c86596a0aac6432d7600542e0982702aa02fc3c7942e82ab190c2e093ad029a0554a218e671f3d1ec6410801527ce512cba896bb2b9602ec09085c11de213840649827017e56c440087fd1892) (ReplayFast.packedGroup 6 0x2ee45a28b9116262bdc5ad8b9f062e40b2383c669172116369e28b8089cf2ef4a618e131dc90b96a8682e48297052c7cf44878ad21c421a2d7891efe2d32105c2152abd046ebee8ae681cb039459b410383023bb432180e7059e3c6a019d35f2735006627b86550ac5004e0098019170a2dcc6d88103179a004c00c8b85010a58c45ca85a5177200cc40e838b078a0ef41e18b1716be08dc27340338e5e004c00c8b85010a58c45ca85a5177220648ef8c850065040e0098019170a0214b188b950b4a2ee443588151032477c642872f00670f0cc128e308027004c00c8b8516e617645d1901f2e4e2cc4b958032802700645c28b7300263bdcb6d40df8d023b82009c01300322e145b9830b2db5004e5e6872f010a0064b188b95170a2f2c3128bed0b4a2dcc5af803316620ef4976801302063a14be38281140a0ff45a489750682262c1b89327026a037c88a9633054e4c347cf4103810a2dcc00c8b852c622e542d28bcb17da18943978b5f25da004c5dc8bcd00662cc456a8a95149a199433886730ba203e40818f631cd22d246a6811b0fa222f208dc8fd1a9a1c1c4f94013979a2ee456a8a95149a2f04a5a8c1913e2288c7c68a050a0a1064009950280672d7c5e68085003258c45ca8b85179618942d28bb915aa2a5452691e913f2384400840198fc600645ca803d010a2ee41a28b3102362d7c00c8b95006600549768bcd071a2b5454a8a4d04162f2c4418be7103a08dc1e28b16841700645ca9595002a1f8c0428ef10112190c0708f63041505de2ac8714806700545e68ad5152a29346de80c9224a2f2c43b8dc4803300641a28b3102362d7c1c687e3066202145dc8c9b103638bc40a811f162e1e6c2e1823717962fb430c8ab31f3500660bb8bcd00660f143af91df19062ebc4358bcb17da1e5c00c8bc0806705dc5e6872f0bde046c3f18345166202143b284f709ea1bd43778487174600cc5e089ef1f3e203401f81f919c21e1a243c871090d00ce58b8b5f00662f2c435858c80672ee411b838d082a187c01989f91567326c70889dd81f2346a2c6cbb90d9220b458b823716be0e341988b7315aa2a545268c47218a20f4493892b1c222d241fe893118ce252caba90bd2cf652341eb940d0f9214142ba813f052e3032243c7e309ee477c08d8085090e4b642c68d410d0b1a042e6458d8d0a2b3c2c68864890f20643f18085090e048c64d44878d6e1af4342859e82ef046c3f18345010a2d7c414845f108e2cc41c6833115aa2a545268c9b21c603e467d817719ca19943348bcb0b9a2e8c6a0857b10ee38fa08dc7e3068a02141e19039179a206c185872f1746046c3af84f5007a565c8ec89ef090d1f8e3f18bcb29b21f8c5e59165172a0d145988ab3162e0e3c198808513ba20643cdc87710d62e8c5e688290cd21e6a4eec7e317962acc1a28b31010a311c4938d5b13b9311e5af8b17177208dc75c91a12f9e4bb24eec7e317960d145988ab3162e0e3c19885c501920d541ab969d03fe081c5a48baf218a204c37f47e3988e17143f1834516622acc58b838f010a2ee411b974d0662277481c881916be047c20a83551242246c6338c1f2342114443187b319421c424eec7e3152a0d145988a4d15aa2f348928feb16bd1f8e5598c51068a2cc4419808517725d344ee8ad5152a29346e688130fc62f342e280c901d6331c892830b16bd331e5e695971746170466380f123b1331e7e08fb52bc60d223f1cdcd102620cc5f6834516622acc0278c832072331c8df87e316bd37364198bed068a2cc46e69039198e2d7c6238a269b9b2acc58b834516622b5454a8a4d179a373430c8e571ca62d7a6e6c34516622b5454a8a4d0b92032440d912507862d7a628c83317da0d14598808517722c5c11b974d16e62ebc3b2881502362d7c28c81d72342331c9764ab38b8249b42e280c90c322acc05f8bca956720cc5598bed9796208c965801517292ace1a28b310236289c5af434581da1714505834501da0ef45598343103248fc6648f9f0ac22fb41bb883904ee2f2c5e087971e862eba5f6c21d04fe495c0374ab381da0ef484d9155011608747cf84f11f9a01ba1a2c01b003a0d144ee9615247e08842b08bec9417013c25cc4b9190900665e5811b16be00645f285c10b8a2cc430c87e38192289a00cc08513de3d8c5d78c9b020a4ea43d987e30fb61f7400c47e396be02145dc8bcd11062acc8ef8b1682372ebc042903929b22f2c729811b00d203ac2e1864525b21e5c5e089ef0b8a3d8c3f1411b810a1d941e1811b01da4d9c7ed923e82374f4c08d808513de3d8c40649ef8206326c4ee411b810a40e4185880b02360d242e087e3a2e21e147c38c508693197c2ad87852c1a3e9208dc08520722f2c5e6811b1692282c4f78dcd08d21ecc30c8f8c8237202c1e18fb506923e7c29f8e191e22170c2e08615289e326c27887e307da046c75d4e198a7e2a2e27592fa93df202cb5e8a83151627ba6f2c3310d820e3c39b9070998f00544388b950c3e2e8a0ebc39503ad2f9e6f291a08f372f345dc92ed1d0a384c62244e796620cc441491ed124e25dc4ec86c117823ac45d744e390524c020ebc41506623952042c085002a2e5470c87590eba339c5d78b17009e075c5e5882309c621cc4388b5f17460e5430f84e716925a044fc891f28a6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fe59d81a1167a06fc5a0887d03bb3fac8b241bf8342176459e41a1a1ce06848b18b4921ce2c140df8b39072a06845a2873d046e077459d8a0b15d201146f588f919165e64a0e8b4714271b5cb3e41bf8342470c0df41a194262d148738b0516922c7c0d08b4f05822ce40dfc1bf2b25284e5a290e7160a2d2458f81a1169e0b0459c81bf15d21eec1c792890e7a08dc0ee8a29156229c4284887d1676011440a95f33036579c27a8c9b02122cfc07c80a91a364984493892b1c2208048318d1718ce281c4468e1504da1c4463f922f1b9106fe0ee81bf06162d02160c7bb0e7a347a0d0d0e7160a2c7c1c78b49168a08dc00a8b3f034221ac4398871169a31d459c8b4109620c5c30f8cb5144e27e44ff80c91c22228c68d8c550936013c16041a1a35e40e459d90e703423fa41a585150b9a174c61d8695142659920d0cb39168a2c145a4873d168e1b243da924b26fe06845a051af83ba439c5828b1f071e2d245a282372be6108464d8ed501f22d1c9108d1aa2c7282cac950e79692439c1dd8b1f017e2d341e084b103ba1d7c40a8c75078a2ba45a2916310e259a28b1cb39169e41743dd8c7b109d439e7a181dc890b1b6407341dd83ba458c5a180bf2b6507760ee84851dee2d02242c48516722d145a18b050e6e4a7457491af103232141c58b1f24a2476cad988fb107a356c87351af96922d0c8d781dca53b2d245a181dd235e12148b18b491032042c5a183c71d3e5e02242c1dd20724a720eed16b169a458c98d8b4f168a45ac5a692b116921eecac981dd09094ac66aa9163a2c62ba4715ce2b1679458e9588b4f167a2d0c8b1951516722d149038b0521fa2d22958cb3d167617642f08b4115d25cac43894e6a2cb178457441bf837e217ea898b3c837f2d241e1810b168a12345148ab1207245945a78b051676013c3dd859929b2206c25c8b4d18ea2c7c9588b3f0cd2187c4268d6310be1e9c3d48a0702d230e470888e3251206fc1c7818aa56303c4b5e922595361b5c3028ad72f5545961e18f4322c745aca6c8b4c83bb4fcc5a28b4f22ca2cfc9038b4122c6281c5a48fcf168602fc59d81dd1679481e9038b4d242721dc8ef5165878a28a45588a71002a58c48f88b4f163e484c59c9165169a5ac46de80c9224945960448d790c8645947789543058600f46bb9170a4274b0c5a69207a4da45aa8f8c9c52c6147564028709070915f62cf80910afa4ac268fc3a10662117c11b8c451c2a24ac3fe8d1ea39b21acc0451639f9e19a463950d5a5124892807c86d2e524c849098ce88a1331d42848c93a1aa4c7263acb4d068a0054785450994ae2ce48e68b4f10da260c5a48b1f0a122d2c41d95d9192619443268b450f66403c59e8b43233231d457491df160914268e68b4f10da00548f88eeb0ca214245a186d7107a324c16882d70fb61e2cb4f85408a1347c43268b3d239a2d3c4368a5716922ce44c18b1f071a20043fe8a29156229c48ea8bef13c627a44f68d5b18ce228c80e883d19260ff43d987d50fba1f6c76686b9168a458c10180d10e165d8c0c38c411172142444551f1a3e247367e7863d2ef22d2c8cf91cc992700547858b4d107a0054bf282d1240e324a8f8cd13169d47563a58b3aa39b20ac7e794270c7a5de42d98b4a9cff1eec73f519f90562d24423944b1f9e509c4008643239a2d0452b884323aa1b5c8cf82c323594756321884307fa295c59c8b430e8a3bc4a9e91f10a6e0e948ea51f1819254f435c853723ab49cc58f51cd9f9e509c42391cd289546fe32191bea39b190c34c880f2a8614dc8dfd4012c9146be435978098771a4c34a9162947f49d43ce88ad147e475442745cf8f56173c61d51838f86118442750d5802a512a864c33701a20d5a701c8f7047d36fe18b8dbf1c05427645c8c40a12f1c5c92750719202574a822c4ef0b7940fe8d6864d01d64464816d33b014a03827fec1ad26993f0e2e1911901c13f062cf857b0cfe17327cfc86b10c53e6e5d3859917953dfe34c90969b173dfc6c54be7871a2f9a01fc015007d349e2468d269f27549c5a243e390660f8a742c8471d093e1e1c6981e9ef30054a964ddd869a37727bac0152cbd3dce00a960e8a331d3c28c44b389662f42447c3a1111d32de1c68cb68e6b1b0439a4f63a3925b42793c01523293c7e0aa81369e3720acbdb4e6f866647c271dce6f2a5107f61a181fc81170d0c0454e018e6238ea0a7c7d51c01039e0738f9e829305247cf40f5829e3e7a06ec0dd1f3d03860708f9e8187030c7cf40bd817a3e7a054c0a91f3d007600e80f482b300740ac401b80360562084c01b0211361e5e58b1b16c6361c5bb4f15961a18945854ee19f8e2d5275ecbf910221d0458b4eb98dae508c4344e8fadd61ecc79388630d02221a73ecb8910462dea186d2fd06193956a948d7c9c7f5f5c0724c73909a31cca544e3180262bea70ccb0d2c5e2e4215ac2b517a5384e0558d1a851f293454a8ad517962f340098b3115f64bb45af828f170937365898b5b238a2d126e2cb550b4a2d4a6d8cfc30b99331eb44979d002d32860d9849a990727e46988dea988f03ac0954acf8c9e3832559c453262d288e7b98aeb07362c1a4f7cbcb17462d2457d8b5f2aea4c5c5ca481d9f0a2cea0fec21b03f91f8e5c48b7b167a2bbc5a9931716f90c4e73e83128f37) (ReplayFast.packedGroup 6 0x215e2758e09295e5e9c5028cfb2439048ea48859e820f206409181070cca4382083c819023e048c07c838b1fd61d64397926d00263bdc42b95ad020e2cb459a8b37103e4922083cef71fd6004c936872f0eb203e440c8123023e215cad6838b0d32042c198919d17a62d945df8aa115c22de458e95e1082a59cc18b89271256384422e845b1ab6319c4a581071c46126c45c816711c1467675f8a071c220e141c1845f299e509242bcef710320e2c0bb905d261a46748d68fe7304a4fbca5a974f10ad4c361a28ff703ce492459653018c5622c2965c68121c343842e652c78f7e5d82958c7a1002547d618291f4a4a32e445c092a716b5481e431886108fe1a1a8f9c78f17253ac67b88bb29b5736ac2cf400f801e3ac28b3c22d1d39458e57880d516f54276acb8177108e5bbca4c507183ce2c82807d07118693e1e8b985c4812b599404a4c9788c6325a7acc56124853c862318f209c37386c41b42738b8617047248c9b04e61732753c62b1eb138ae8f98dd49b171a1c4304d398636126267ed6fb002d30ee33f8683002d2ba632585c2920709640bb48718676560a0fac5d30b9a04140fa8cfc90cf1a1c433485f90be069400d485faa7e06940ac47cf8162459a033cd390f9e019a38fc75b026d1ab658f817716964a24ab8452787260cc48e944e986620e4c20e852719fd110e22f945083bb19cc2318850837f105451541a183fe35ca0bbc177167a2cec61d8b49034206fc3ae8b0503ba2ce418b839502ee2cf459d8759168613a4397844320ba217c5a68877107a0ff424a894b12521ab43768d7f24a11ab62848443169e077482e8b39034206fc3ae8b05072a2d2418b8177167a2cec3ac8b4309d2217c5a68877107a0ff424a8947197e34dca9b894b1c2225fc38f8ab114e2200c40285bd23a638e42f086ac90bf2d240d08903037d110e0d081bf0eb22d0c84e8b4883bb06fc2218b3b02ee077459e444383421d645a18b4910f25e020dfc1bf15d205dc71541bf837e110c5a68a9f168205dc42f4443a2d605dc59e8443203e5452221c1a10daa20cc63a8331069a1c7c59c84b1071a409c6b941d7ac963a720bbc1d7088606844388177240e332e1e38ff283af21c49f981d7240e2c7c5a68c75034221c43ac844316721c7cb958b4f1b163a9c5fd4871a9ee02fc5a18177240e110c1e395b31996564a221d31b034253dc3ac8cf903af564c0bbc1a102ee3fac1e188791fe653da0bbc1a12f922c149038b1f071e4a2438f8b3902ee2d3463a81d7096235cc4c48b4282ef06845a48177169e21ac4b38b430f1e535c5a34177969221c45a08b3903425f24903916308be110c36e8f870eb235dcbed8ad70dee190caca81769f0f117c0d097c9160a2d2418b9207163e0e3c9448a29156229c45a192511f0e0ff46bc8b3f1f9e365c3348a0d1c2e228c1198dbe90e32ce40d097c9160a481c58f8b49062e21c45a6887712ce49448078b4f1b063e1a438c5090e3e06845148ab114e2075c72b8b43169e21c44b352078342481c94ed7c91415481e9038d552b25481e0d09593169a45ac3ac91578daa372637c979f0446086c5674dc788ba06d424c49038eb2455a38fc71f12062cf430c8a29156229c46e3887710e221f45a68b4f1672372458f8f772249372638f81a112062cf4bcc8dc90eb21b54bcf4dc98e3e37246e351db9f06039a6e3c1a112062cf438f8619102a1d746e38a0b235f470c2e09799216a46862ae8fc09b8f068438f896716862d246e38b4f213b5764b284dc78e3e06844b38b1f102a1d749289289160a20641c58b49108e371c5a68a57107a2ce482e83fd2de9371e0d0896722d51c7e38f8b48937b13542e0471f968226f45a78dc70aaa1c7a6e3c619034218c4310816b02e205bc5a68b3f2586022459c86dd101a1df419791c920ba2c7c1c690c3092d26f65a08619002a2cfc30f8dc716991c7e38f8b39137a2d3443c8feb2b2526f638f8b391682240c59e86190c3e2cfcac983c313791c7e59d848d1682240c59e86190342458c8ed95912f92013c38f93eb0f661edc5a386dd213a118c8d7894b0b8212e47088b1f25120c8419591a11f9e08b401e8726a13b068438f93eb0f6e2d1c36e87c30f6628a45588a71213a30245a18c390eb23fcc74e86f905720ef40f5c1eb0449476e4ea88a3235f12345a0884712062cf40d095930d465f24582804f09720c5c82e83210931458e5a0866d0f82458c38f94d127d5459665f92d2a2c70684be495929207544c481509d8e8e5e843e1909ca1cf37847c349039676068448190e716865f8c8b250e78342240c5a0861921ce5de45a68625167e19dcb7d85cd0a22425ca2650e78342240c5a08b492f6247243c78c57168d372643b94f692070684481875916862d245a086190f425de45a64903963e2d045148ab114e25cac54f8b4f169a189459f8d5901f233e459c905d071a240c8af4d1f8e7a315662288051bf522762818710837f5c9c58f41a198aa06fc59c8d1f240e2c141ca8509168a2d240d08b1f251260a477b8b4e834306fc59c8d1f240e2c145a48317072a2d1411b8b3b0e86042c2848699034258c459f8b3d14522ac45388c852b9e21dc5a7905d169a1eecae398230f52227419e833b24ea1e9c45685051115347e5748b3b0342178459e4c5583425b1261dc5d91681)) (q (ReplayFast.packedGroup 6 0x57cc7a687170a224a042c6cd7b1019048e0838123102a20648d783bb0c961d9427381cb8e2e072a273c5cd0ba61a0c225c8af2d8213ec2e24123820e048c2e685d30d061a9c45785c2824721dc8e181071dee048c40d8cc90716112c656858d0c32192c27398192466069a273c17720ba3fdc2738339130a4c64871458d8b8239242e1444b82465ec48e4954d2f62472432584fb26ea1712091c10702464dcc2e285c12bca192c95e92d910ee3bdc40991c3009a24dc048808f212e072c3b28515043a007c128828527a61fac508878883971444a264123820e4204269864b0aba4724091867f212e2032091d79923861744b9286b4820f048c64283bd020e48fc5f280ed0d621a9c32593c329dd041e09197270e5e321443b83bd0616004c77b81cb0dd249b4bf196d3009e32b4b1886e702ee41747fb84e70d8e1b5c083844b0436088c37a966500de14d426f85030b1a1ecc3dd907d0f122c4c20282912b3116362739537140e28145068e0719f6228c92887110b1a1014a67458d9f1a3c5493d8ee08897004c1858123190a21dc0e5926d2fc65b4cb188cad0dce05dc77b905d1fee139c363844b077a1b5c1b786fd239252ac5ff84d32ade173433f87ea88970ff4225822321620b44a5587890f663e3478a8ee11fe21632373d7e324da321443b80131dee39c470486c7a95e100eafd94b51832281c3c88e111c0e2d745db8e751629072e0918c8510ee3bdc0e584032c0e25ec7c8840302465c9c3ae8c8510ee3bdc0e5812125a20c2c00987a102420d041de810b1dee1a645648a8916b250fc5888b7f171e0e54c118a2b1ee20ff4612836f2e8a5f2a201c1cb0242048c1a09727190a21dc1de830b0026042c77b87651e0a4d6c4c28e4508be1b1c9588bab2dd252dc1fe8f7127ea51ac7be92fe8397048c642887700263bdc9ad81770396048c6428877077a5c9c3b28f052c620c2c009810b130a391420186c790ee2ecc6da8b98880711642028917296d072e0918c8510ee004c77b935b02465c9c6428877077a0c2c00986e70eba013c43b81cb072a2a9c58841cb8eba05dc43b80131dee072ca1f8bb31f7e252c70886c68397072c18b87a11635072e82e834502161a640e5840508062a7456e86c71c22252c50384991a6e46ec50f8d348d8f405c07c8106839712544a58949128e38444988cbf0f422a7456e8339202e35848e98ee51e95048e185801302163bdc00e81cb024621dc40c951723be0e2c75f86c72b5a05dc944905d105624cc5908b0314da2ab418b90e3126220f41fe8a7707b2252c4a38e11197e38e48e98e791dcb34dc8c74933a90605da363c87710320e2c8ef830b1dee2ed45bc8b37163a2e2c83289331dee0cc45708a5915422d9443b87a50f4656b40bb905d07fe20ec702863d0ffa1b1c362938d17353afe43b91ad0c9a049c35e91a10b81048e00e80131dee048c9ad4cad9dee4b440d0c6770341048e00e8ef706164aac1988985071a117c091892721c60e0c8c892d082470c2c00e81cb02461d744c28cad08be4aac1c680131d7e17342e88adb01f204141ef8e11140e486caeb8fb52cca1b8c286956f002d3afe4c28ef7071a356c1988ca319f6117c00986650cee3afc9688a07141a385c7088ee5114600e43d093651756207c6d9801119ca44942da8f049dcb381c708898517662ef450a85030ba603e415a83de995b007477b81cb0616048c3ae92ab002605dc1a28cad17a62ecc5b18a5515ba2ddc5de8ee52a82281c50285070a0a38447038931096e35a2656c01d1dee072c18581230eba4aac258817706660d14009905d22d226141c690e30f4233ec5648a8914822eac67296e92c6252dc5bf4123803a004c77b8cad024540b60f392aa995b00740e5876519ce4f4ca958fb50a2217343418c59984a31620e5cef7003a33e454f80131c5e072c9e988572556017c3d0907916b22c441608baa90af5ec4395c6dd2a55072e009812382ee5bcca4c401d802649b400e881502465ec40e5872b0d4e4b642e880a52cc91caebd885c301d640b20e5c01d002649b409186d52f621cac37c81ef1019048e40d838b153e33e477b9283024623820d0cf110c7258c2091c1232e72072a091d7d503950076936804f0026007443b887d1026041c07c87590e5e3bdc02f88572bce4b448708123195a52bc5b286d71caa10541c68331223213d40d04cad9dee1cbc3ac95e725a24384374910f21ba42245838237071e0cc465641a18c32068437e510f80be048c9688bfb0396186488c8e54a1c32c8459683212491215e77b875900be1ba4b1892d1039635f419788571d822cda42bcef72c624b4442b8b65163a2e6c5c58415071a189441b910f2bc1017e15a805e9d832c845968b03064208dcae348579dee58c4968872f10ae43748448b07046e0e3c656c385233a24ac3328c67113b22742e6485788be3b0478a82c10b19072e70494af25421e4458a8bb705822d72091c1771fee52640f394f32acd041e65685d0803b1d64397926d009e004c77b88191fd60e2c0838d590ba233d42e993b50cca19fc56d8d410a2a007c091801d03961aa40ac86fd189a29ac16b884511c213ac1fb8e09295e5e9c95084510f22281c1988b15176e3844622401d8eb21cbc0098ef702561af430c8181003a193496c88e10eb2215a470d30d02ed) (ReplayFast.packedGroup 6 0x48a069c2711c620e8c20a848d17821f344238ad5149a2a54a5a87010fde094c976912522be2f9c069891f005e08fc47a95028fdf1234138841710360d3400983c684e3211c20b87b713262f14138881b102a0f0c44187a1219609c420b901f21b21edc4c98bc515a2292454894b5108e1ecc36a97e31d3a43fc11695cd17cd1fb66a88dea8ef31b7c37080e684e3105c3db8e351742206c67c90d9108e5df43db8993178a52d420b87b31ee21fbc3f6900b0daa2adc2818e9d0df2367c270827103fe2c5492980450ef138d6423930f2ef936fe1db881a9327105c54f8993108e5df49878d2e932702249868847296a105c54f8d2f0cd2264c86c87c10f861edc3d987b110365f241c583bd162a43fc6df83312196385c36a91669327105c3ccc8791029105e97c8417108e38d486c88791fd61e64bbe8e308f33105ca5a8d9f108e1d644c993370f3138d64c98799082e52d43ac8123082e38d43db8e311b3e211c98c4e35882e52d44c987990eb238d40918ba09c6b105ca5a875d091a264c3cc92f901124c34423804f0d3219a4a378a8721fe38d4ab24dbf87421a645688a49152212349bc95cd141a228c6df4e358f62339ca9584db0a2238d24c9d2f90112105c9868847296a1d64517875d009e1cbc40188070b4a59d49af8b1502464dcc86c946f150e43fc9bc838d040e264a9b9c7590eba536466c89d32aca144438bc7172a554d7e20b92f901124c342d29675296a367c42387590f6e38c499bc1232633179c697530f8bce367a986cb950f6e2e4a765c5e116e11e6620b9675108e1e6487f930d1d9660745b84ecb882e59d43db8ecaa61b4be420b884700261edc5b88c8510ee17646974799882e59d41a68ecb0f32105c3db94b50eba55923ccd2f91a1a105ca5a875d0eb259d476587b7108e2dc42f08af9069a4be404481070f3234ba765c0132ced105e20b92f90f664c347cf84511d8a21ac77b8a112d1205dc23d936d261e4fcc7659319266e4bac7185337a6be1ed499b8c8507fe2cba98cc417261e3b2c97c93f3261a1ecc7cf8ec52d1211ec9b6886b142205dc77b87b117722edc5cf8b13263240ac64297faa6330c5c1ff876f22dd4c3e20b930d25f21ecc7cf8ec52d1211ec9b6886b142205dc98c930f0026477c642902b07fe1e3ca0a536d96be2d743da8b5aa6bf31dc3da8b152e422be299bc7b528294c3e97c930d082e3bdc3b290c3817e3db2765d30f16e5348e2f38af08a731e3ca374417a5f24c34435841703961d646428ef713a63db220bd2f90f664c347cf8ec52d12479c4358a110d261d743ac97f1251220ec29c93370caa20641c583c719ce3b2c2e280c9082e4be40bb87b31f3e1144a4483ff2186348a99bc86b1dee0224c044539802614e2999d32916e54c9e070812aa6332eac5d687b5175d4c5e1ff8d5ea61b2f345e3931d0eb21e3c51752f9ab5e4be292bcb550c3e2d8a543c3bd24ae2a1a97cd4b524a24c3498793d30ebe4c7400a8ef7262e31dc66a804f0f621ed45ae8f950bce2be42738b2f25f24c62273cb15062e36cc20a83a113f627fc74488a3093606ec0db84e6a5f30ef497c8a86a63b552c5df5317a61a494498b8cd4a63317645c15317aa963bdc63b87b5261e40e4a36530f96de1ed45b8530d9c622dcca5a8bcd1dee4bae2f38ba2a5631214956c6ef0b8949465de8bcb0f6a2f12924c0150f424786b758bbc9d6b2f5c40889e1197e53dcb738eb51022278465f8f4b26b146862e685d30d065b02608c75918214646205927ca31f2ea46978f4aa21f1b7440691c9018a14fc288803d2a1d318e631942d0c2218542c1801698c7054c631424181260904a1b50e1807a205284eccfb23c1425e56a8a4d152a4bb48af508b9dee30845d1507d8eb257ca832c79128dd40b636d86d92c153e467b382231a3a17141b884f523913d9e6da83729e77036c003975e9e2b14ac2fd4ee590521f043388e8a9d7f48fc5ee4e759f060c4a724d5291be52fc636c8bf09a6b3924220ceed088234d2724cdc70b81121636d84849b8f13dc9394d359dda088c69a83751b6b202c5f891c89a6b3bb411185bf0dfa5acc2424c2d8c3e57b2051c06d01452ba62f28b28954f1a54082966526663a7480582470a26005a34ac01d12ce3fcc36a85d10d2a5a2442c8e9d1be6592c1238d7b1ecd2846430886308fe5a22499cf3b0e21245e19d8b33108b4ab4573433b878e0cec5738b2330263fcc091966e8f7f1784592433b86762c94c088ae686772c0c590832106750cf6b638d9686772cb411b8ae7155a28945368b230e860114af98c9b01f22cc418b8deb11f2345c60f92eb129a0e1c1c28dc708b60cf419d95d48dcf2cb4581884716621cf487046c78bba38c2273cc2d0f7a1efc3d387a92c7d12bec168b948247041c09184af09ce1a9c325864f0ba217344b990810b89139e09184af10ee041c2e085c309ce134c27d806b2502551c64d8cf526861b1c8f793d28d8f170427384d30b86041c09184fb00d64a04aa38c9b095e21dc77b942110fa17042698877078e206c38b952b2139139e08385c30b9a174c34188ae895f041c25785cd0ba61a0c27388af15d11ac692a92812a9112be8458819102a048c0838ef70d62134c91b90811c9201ac9d7855d0eba1c5c85a84af108a54ac0bb902d28411ac640a8123020e))) (q (q (ReplayFast.packedGroup 6 0x27e448f95772f922c02884c0e5163a0ea45e850ffaa1a417a848c5bf1f21018e00a863d0c862ea45c590ff0daa018c84850ff807a313c05280150c7a5eacbe297ad05ae0b3c0728b1d166e2f44a43833121fe0fe41fb84512a52308c26992dd177d43fea3284f5002a0484b1c4c5d82a63172204c4092b09423623a956f0a6e4232870c2191ee9436e30c85c8a197132427747b98b86171413b84fa88ab23c410642f1907a42c441d969f1b450a564f688a31a7e0c3c01184550f720a541784bf590160cbc5fa4147830605fc0a3853f018d42b65868b2700fa2cfa852c0e10b8924864908b4ea13b007c3728ee6a1170b5c0bf806e99231b5cbd58c911de3005440681ef1af63bc42e2888321c141be86d94f0846b08d43e88461248d40be9688121068940965ca866917453efe3638ba29f2b4a24a994f8b972618945c14f89960e2d6c86e90249ccf1b5c6bb8a6b0dee3166bec878a9857170c2e080eb1ccd2a4e5458f7889cb1d6485242b781da3e42072c04f1f123e2c5c584b9166e2de40728b1d09ca2f4ca6c8bcd01822d943aa831718562efc62c8bb506be0adc5494c59846e0e3c1038de520dd30ae58e94d916ca2f3418b80c109722cdc198838f1856081c628817720ba4c5a628c6dd2a563ed428885cd0ba606b462c44e5809e3e247c58b8b09720394a4384e520f214be36a8c112a5513967c48f8b171613948b48c5089cb0394419804f1f123e2c5c584b9290e2c745df8237166e0e3c7ca8fbf16ca14bc30c84e50b82170c7fbc11f19353efe4198b8b1ca6030436b8e5509ea44647a68f7306913e563d892d10dae3954b9b97aa8a5f0cc45138db3019227e42e28e110a5d3e2e5bc80e5229d2a4e1af87590dae2a4a7c4cb7901ca4d02490cc35166d23861db8882889717342e981ad08950fa66f289b081cb2f347c480c112422ed47b08f8b10fa0fa407286d7185623845358ff703de32043c385850fd60c1479a91091e5130ae5da87591c7d2386072801f018224845da86d72f561bf427b88e1055e3b9a470c921176a030436b8f8b0df21d6443e8f611fed0fa6072801f1f1621f40608921176a3d8436b821b0df21d6472a8ff681cb3e2c0608921176a1b5c0728f89268a372499d881304463e4437e84f501cd05f607085c281cb041c0608921176a3d845e98f8b10fa2d9459b8415163a0e8418b86d716f22c040728c4d0dfa0b5c16781ff02fa23ec68b8d5b20e625341a98177092a0cbc61540e5960203044908bb516f203941f484f51ca903965bc83e9163a2de47c5887d16ca2cdc1d080c112422ed47b0875501ca1d644704f8b92422ed47c48967177e03047b08bd3163a041c656881907163e2c11b91c330362cdcaf9833109ea326c72a80f9115e05dc1c285c3081642744934f8b92ce03042108e711fed3e265bc8b8b020e5c227b0c8771b4e003a490cb79163a1e845e995ad14ae35fc0bb8b65166e081c53f89211a2e494c0838b009eb32ed443b93589e8f21f412c4ee78f0e1e2c2c285409b3f2d6c6e28f608f3356245cf44e790fa3412060c0c11716139c6aa94ae8a5f3d1c64d44e781822f1c5e6935d1716139c7c5852f017e2c72297cbc701a62efc3648bcd29b22d945df873d1752492c5bc44e797162f1c5e684e70eb24d3a273c089178e1e641698ba9179a139cb93914689cf206c1e3878f176a013c36a8c110dee3cc42739665023e170c0528eec89cf13dc2e88697034604ac62385bf0e290306aee85b1290a139c5e992290a5e2a7c9a895ad0eb21d7c060452f99f22f1c5e6934f0eb21d7c5df87b123865352273c01501122f4a20bc0e706e10fa62f08b8a81a7105c1f4879901a6205443994ae87d3139c1f48ff30a5d31de39285130ba221a40d58c308a5f105c1f488170a5e034c9a849938b863d642e247ef8bce2c3a1bfc31708a60ce41bf8e1112963efc93c8ba687d3367c63b8ef713260fa43f78ee70f222bfa773c7912159367e0698c770fde4d741f44c779326034c20b8a9f2ea62c047c48d2e93270fa427384170f660db43f780d3078a264c0448a9f2ea61e3c5da86d520161c9c2898c77011e40ba63bc697002e1744123966493270ef427380d31326508400e888312cd264e3d984e7078a013c1de83e9082e0db43f789930f1e2ecc36a900b0e4e144c34a81052b7659924c9cd9f07d3139c3f780d3082e1ec45e38b5d002a3bdc4c983c5077a2c545979753178a3e541f493c9111d264e57c80d3178e3bdcacf8ba089cf034c3f7931d09ce494420b975289cf432c27387ef0f6a105c069931d22ae206c81c83c51dcd139e3f787b501a64c7477b8c77002a422c20b87b30f6205d49b690ff2056264c57c881b078a139a87fc7ef0f6a105c87f972715f143fe06987ef263a1ed487f51578fde1ed457c80d3263a43fe77b959f18ed432e66a87eea11731dc7ca861f0f6a2e4271acdb30f223e521f4c3e9082e1ecc1b6952a93272cbc5ae8db3074627f44ff899b1146264a6cfc7910fdd264e3d98415037a4d8c24d84510fe621a433286a48fdf034c5e6908b1c611f3646f81410c0109c61a08df281a709c40698bcb1c62211c20b8a9f184234ba11fd6fd2e75034e069967504e238c42f08d9e81a7211c20b80d321b233e46978271261e38c2069c833296a211c20b848d01a643fc40a888322ae) (ReplayFast.packedGroup 6 0x1bac40d838b106e323c1aa861903fe032437c86d50dae170cb188f8b202a1e4477b8bcc8dd71bac2f98d5b19f62094205883306661d7c3ac80e521c220dc77b8c2106aa0e3492b8b569843209441b883320364052375cd5b08160ccc2f9956b01ca3b1c1c5835501923bdc00a8cfb104a20cc41b86190b8640522f9c6eb0be621f440c83c103cd2a3e1488c588be717cc6ad8b5f0f221e845ae8b590dae2a3c1c58f4303cd2a3e1a68c8f03fe1be43af90708dd702144988d5b19f6209420583cf106e155437587a10f5a1e5c5d18e31149a32d431888b5112e243446f8d6108d20e44ae98c8f1ed6235440bc07b02851bae67d8825081620dc30c86eb1ab60ccc40b8b9d17461e4412b8ba10ebe1b5c37c81ff225d205e40b8a8f1066211c12b875f142d2bd66108e30951f33ec412840b108e20dc31883cf196a02144988bab14822ebcb7487910f5235b446c890508160f3cab68d6108d2281c8ac95d31c224a6411d823d0531205e41988472906285c12b46eb99f60f3c3759631102e2a3c57a802d173a1b545d18791174230d655b972d2f552bd640b8cfb0f4220cc8fd8c34951f205c3758b7d1df233ec412840b2c620f3c5bf8ab70eb21b5437c972d2979205e80286eb2c62205c547919716fd2a3e77c8817a00a1bacb188af50f42356c547887d0666102c40b875d1c6243b458b4af5a00a21f437596311ab62a3c931834d2e821d74bbd4a8f88160ccc1c583c10786323c1aa8a8f03fe035471e8af4a00b1bac2f990050f422d7a802d6310e020f3c5ac90890daa2d7c3c88b5d156e5cb437c46eb8be633ec41986eb1dc230d2375ccfb22ce442c6ad840b22c60c2c375838b0782323c0ff8a8f1c7a4642547c40b06660d54647834d151e401498246eba216458c43e840b24c646443d08b8522a2293454a86eaa32333ec5158b7ea2c721f46ad91630786498ca7f516396f6102c1998af122c643b41aa8b0d0716558a885c5f31ab633ec8858b7b16aa459c185919115e1459e4199157a02a30d2885d10b0be633ec412840b069a0f3c8ab8b5316fe211c419883729fa139c80a515799f6102c515510ba2ae29145c08a8d17226014375c7970f561eb404289311ab6209420583331fda0cd436286eb1ff6561488591c6a2af209419987a10d8225dc5ca91518b4a2e12799c81b0b860e2c79945f399f647a449884591a9605942aa95d3066610340428d5b104a102c8a88027015a22d445888ad11e2243446588d922ae459c3d085f31d920e8c06d92a70b6a050c03d8bfd12ed17ce0ed85f30419459e5c2833f1c6117ce8f4816508b20d341e782532b2e1e4480388d5128e01ec3e18cbf028617cc429515799f647a42aa893108b2352c0b28333081a02142058d5b2ba6406c8a8c35506b20e841d1802903b638c445a87a108a9453e0648cb6810b2b540428ad91ab633ec20583cf0f221e845688ac90dae453c64781ff0df25eac3af8ac103ce32d45708ef71589453e1c78391155249b4552514795521e847a18ac8810b356c2058333010a0324aad501f8f422b52042ccfb010a454455e490b81920d640ff97ab0dfe1b5caab408599f630d42d88d5b0c5a18945628ac12d36242c56c9631203e03545528085159249b40f340858f42021280fc5b12c6201d4039807100aa026c028805308160ccc1aa8359071646445528ff32a32081c554875d203e32dc55a490b9ab6102c199890b0b6a556a485c90b0666102c3128d5b228e0344aad5147904a0ccc4bb807300e20144498914711ba24240a18bfd24b1451e412833312ee014c6ad840b11de096c1c98ec884b71bac12d490b8c4a5a6c039807100a224c46ad882508160ccc1d4846906aa574c6a580d10b6a050c4bb88df12162ff286dd0db1b6544463158cfe9d4b21ec68049258f4e3a946f54841802a018c5da8bcd1082005449280e492434bec9f0910715a61742420c64326b1018e00a8841177e43844908bd30c7a190c62780632d66453c8a396310446087c40586d917a22cdc58e83311846521c2289465220d438600a813722ae0392490c01512421b5ca424921802a21048708bd112422cdcbd6950d25f64fda490c015108243844908bd0a1c3005407292292c612486870834d002a24848888b8b2452491ca435111802a4eec490c0151241438600a884116ca10548708b8b2c622f442ed8ba9002a21045df95590df22c740ff87411d99438600a8841177e48a437c8b7901ca2c740ff8bd10e863b32420c01510824384888905ea28f018c37b5111802a2104870892117a1438600a80e50daa1d7cbe28bd321c218649149146a1c3005407286d50ebe5f1487088832aa1210600a884122224ff40725111802a417c870c6d52a1a088cbd549218c7243845c54841802a2484580916722224bec82f80e50ebe0f040268840a22300544908b012222459e00a863922ce2f44072887d1a0d459e00a85e31715438600a9636978f309400b4921802a459c0728bd1163a1b545e68753294a278c67d905f002a1864a86863d17a624843c88427178e4384bd55247a5f61bdc21386f909ea029416794652a520fe28b3c6d50eb6459c914c9d125f5459e8b380150eb61b545e88b8b2ab24eea8b3c75b002a407caef51578ebe04da8a7c0630dfd451e00a8b8b2f5607fc59b9631024205dcbf7840b1242)) (q (ReplayFast.packedGroup 6 0xb47af8897116222d462c88cd121a25dc00587971e765572005c8ef05920834003800b116d0afe05b825f17922a5457d807d022e178c67d8825081620dc2aa80cb059200a40428d5b06660eac4c885e90c6d064e4128333010a032c0148cfb081620dc2aa8c5912ee0b2434c8d5b06aa16d431b811719a629f208bc0cb19f60b24412840b106e155401480850da24c02065cd5b0666102c1ac80271d9202dc042893119f6209441b855502de032c3748117057e225c8d488df119a0cd41d589770ee60f5c1ed8193015a11ac0a14335810a02dc67d8825081620dc2aa8d5b06660d6401380cb0dd205bc15f91a9022e115c12f893117a225dc23487732ba50afe6ad840b1d920e4c12f83331262103422b846917a1045e6ad833308160d6467d8825106e05bc30c80c91d92097c04289310b6a02c419a82bf081a0f6c0c985f5028623744658116866b02c42da816f0c3215540648027112e233408bc0db0756449a065cd5b0666102c1ac8cfb104a20dc0b780271d92032c2da80b1066a045c06d433599f6209420588370aaa115c04289310666231c46688d9112e1eb415f840d176a0f6c23685f50285032e6ad833308160d6467d8825106e05bc2aa80271d92097c0428977066a0eac0658a99239e2ec219ac3331ee21dac6ad840b06b23b2412f834d066a1dfc5d8446b9456036a19accfb104a102c41b816f0aaa009c042893106661eb419a8897116a237c466890d1e7656143128816816f02144988d5b19f620942058333106e1e443d48555016e16c4235862b0f5e3b241ac8027112e22d4466890d022e3cea3d7c46b126233ec20584570f2220943d488370aaa02143158029116a243483885f511e202dc30c8d5b066625dc12d825300fa442483a446b816e16c467d88250816115c41b85550f5202146ad834d08d6270c01487af04a60ea412c91610d3218da3d7c46b138633ec3d08825081620dc3d4879112622b2a38fc6d72f5511ae1e7834d19f6097c22b87a1104a102c41b8619016e16c46ad8333172e2ec4a53871f1216449a05bccfb010a097c6478a5108ae2e1c9d3890511b2209467b8bd10f5e102c41b89311ab60ccc03e80b706b216d4068881712ee11ac1ec4c8f8f5e33ec22b87a1104a1ea42058791106e24c44e18c8f171601f4565c0b702ca496483881db0fee242205bc02919f61e84412840b106e15543d48791010a24c41998897116a316446f88f1121a25dc1069071016e2b2a647c9c3005233ec3d08825081620dc2aa87a90f2202144988d5b066633dc9d388b511b224144789071102e0d541d4820d000e2b2e0ed958c902f33ec4128cf7081620dc49883330b6a03444bb81430326205a4e1ccfb104a102c22b88370aaa1ea43c880851262356c199834d1d920d641d5802702de225c45a88df119a243479d85b501a225dc40b947708d711ac2368bfd2869205eae98d4b102e2ff23d7ccfb104a102c12f8457106e15543d48791010a24c46ad83330bde28ac31594cd171628d453e8897116a22c4466890d00fa1b44764835907563cea368ccfb104a102c41b862b0aaa021449883331ada41a222bc0851262356c67d8825081620cc19983cf002a3e2c41b8555200a3afc6518c8f06aa45841648897116a237c478890d0da23b843d7879120e202b422b8143145617d44bb825b21be2a5a22bc07b08ae2354ae947af972a28ac5c246d19ab60ccc67d80151ed63e2c8028ebf19462094205883722c202142aa8c8f0592016c4e188b10d3216c431b9073152a2d7c3688acb0f5d41ce67d882508163e2c41b8d5b002a3dac8028ebf22c202141998ca30aaa323c16486990b6218dc45a890d11e2225c466835512621e4479d90710bea25dc2f5811504b62d449388a96a0e32094205833307b2496417388d49d7f209420588370c3220cc1d283ab1dc23afc575500584be3e2c5b08453200941a662c8976a00b20cc12f8f8b002a2f243d08bb1288e1b5c49895d305221e1c3c587db228a517483940438d0221d40214f8b84be30845e48f6b10ea1a043c88bc30087010c7c54fab90ea1f546c54c219ed63eac6108f8b90ea3fa4b4a80169843356c2058333104a33ec610839306aa032400a8f8a9f57356c2058333104a33ec610839306aa032400a8fab1f1720dc30c85c31f153eae7b588751f5530861c98791149a2a5400a8b951ab6323c368c08519f6209420588370c56540c2aa80851262209420583330da235b44bb46d1904a1b443cf8c209f8b2dfc3128b8e981b2a645288c0c9b1740d423d8d8a9ed7005467d8825081620dc7b58b8d04be41a47e24f6b802a097c67d8825081620dc7e28833202a0e4c20583cf19f632d451e8a85104a20dc31585b10aaa02144988d5b0666323c1aa82c9116a22c448688cb1ada25dc0ef8b6b184217ac79d4c219262387c3b98c209adb17d471b81db24b130867fd83da9597356c412840b06660e946dc91a52dfd097e56586eb19f61fa477b8c210f422e7412f8b8e98b30b249a5825a95971bac2f9907890831fa42f98cfb081621045cd8a2b171521063f48cfb10663bdc8ab47e98be600540728acb0eba1fa42f9801501ca2b2c3ae88411ab6102c1998f32959717cc4208d5b08160cccb1885c1007a3cca0f8c1f1159530865d1825f17291bae2f98d5b19f6209420588330666) (q (ReplayFast.packedGroup 6 0x1dcc549c45f26c926463a48add00ea01cc038805500a2014c56a8991146f1e84a8c49919322073436e86f8932301d4039807100aa014402989912a32270e56a87490f5d26460ff874915ba2ab404e809b13222ad420a83a10936252c48f808293232ab41298a6b132207344d6c6dd0ded26463a48add0dba094c4d6801501c630a4a958990935b1b743c3878b0fae45124c8c1e71561242e3a989ad152d1d260e68749159235dca7a81ff12162ad443c8ad915aa1d4c4c88aad075220444d6ccaf21d526468d38ac50876210c22085db1579242e3a48ac90dba073437b848d12165eb4bef8df29217094c0e687491592242ca7a86dd0dee35dc5568e6714d617bc00a8f450f0e1e2cb4d87d90ab201f44428017156218f433e8e3b283e4bba485cd770dba3d844858e6714d630a477884e492171b7437b8d7701765d74b554749839a242c56c8d91039a242c56c8991156a2b543a4809d013626b405d8d7f15622b143b984992eca11641fe89c32d351dce0e686dd013a02644a5894d1a623a243b949c381762ac404d809f108620f430c886b018219a422c86a5133e4d924d6c1cd12162b644c88ab515aa1d2437486dd04a62ab478988fb1a2e34c46ad894d139e29fcbb291bd15620ff43d992af10861c943c28c4f2f85264651b931b14ae0f0c55e8ac50bba2a92485c39d15aa1d240e686dd013a026440889e91d12345c3b9d1bd155e09b20e6c773039a2b623b9c39d0ee507360e6877312162ab41ca8cd91569242e1c78772902f448c56241cd95ba014c02a807100e601d402881cd0fd7407ca8c477380a60154038807300ea01440e6951904a61dcc56c8ad51572013c3f588170f5d22de56285d90bce2af4b368aa4902f33646bf8ac50bb2179c55e8a8715491fae129877315b22ae456a805300aa01c4039807500a20734a8c872f0dba2ab478988fb1a62356c4e787a115ba1fac65491bd0f661e1cbbc82d11dd51fae1298ac50bb22af498d8ab518a229fc55847738fd627a468b87728fd7014c02a807100e601d402881cd1d3654623d7c7a115b90bfe36e82fe8ee7027404c872f04da08b40e682531e2611ae36e8c5723920bfe288872d0b9a3ff42e942e5957a177c55c4281957a03b455241cd839a1d6456c872f05022ab41d48ab915b2094c04e80990bca2b142e685d30d064d34408938b13d208b49a34281839a1d6456c8ab90dba07dc2ef85e5157a2b1473480ed247e46b42e68ab11f22186456e86650d020ed45708281156907362818ab90eb21cbc36e8ad9073a2b6404c809f20b227a468b896521d641b4291414bac6a4b72072d22f0631038e0608bd108d61df407186e501ca2c040a585e91752170caa38d5882975c34072c0e30dca11ac3be817d057d038e0e680e5169e03045e880e3166e032c4f1814b05ca0854bd5414b81ca2d3c0718b370196278c0608bd102960b965da81512949052e0a597aa82a31d145e6414b88d603945a780e3166e032c4f181cd0efa030456b8537179a417c0a8806f0296343a0a8c0c117a2087c5da947717dd038e0e6846b0efa03940608bd105ca038c10e8ad70a6e0cd4037814b00421842071c46b05ca28cc0e683b30efa030482f815126a655bc29b843906ee568c071806e85cb073423582130efa4724060905f05ca55e417f42e58efa47243b9843705c91dce1098e4a85ff55147d69352839b11ac0728b4f106603045e88b1d179a417c3a9856d166e1ebc09b81cd0fd61dcc1ce82ff17691fae5e686d722d10bfe9248eb4839b1ebc5df80c117a22c745e687b3039a1afc69041cd81822f440728b4f163a2f343a9856d166e1ebc235905f1b4255e4793853708721fac17f8eaf026e1df440b8fa9176a1b440e6481783fa45a23d7c0c117a203945a78b1d179a1d4c2b68b3708d61eba0a8c1510cfa18423d7c6dd0efa51323b9c7850a6e10e43c3877d0df21b440f681cd80de038c0a581cc8da31b5cbd6456d81960ea42b6446d81ce170a235c2bf0c720d465d480c120b50cd68e48fbc857f2e2c060963a81cb03941a386e52b7a320484684770a7a4d4a072c0e5171603045e893bb066a0afca86952928ca0d44a808c62866b109c7ba42bf8dc614fc972877c81cb039437186e528ca0afc1a892d525f64c2c7ba42bf8dc61b94a32880b0f0614dc98583f881cb039484682bf0a6e14f49858c5d002d0afe6408a9281cb54a41a3853f1525030619a80c101ca1d7c15f4335976a2f34235881901822e2c19a80e507760f1459b8b0123324d62235cf5906690f6e37b86f909ee085410f8acf00dd030619a83db10ee2f4c0608bcd01ca11ac66487a11c7e2ed2235c33507b621dc5e98bcd01ca1d7c8b443db866a039440a875f02450d661ac8bb501ca0cd431c83db0e3e03021edc215043e38321acc3352bca18e4374815522e2550c1a8cc811ef10cd6aef8bcd01ca0b4c05f875f26b50afe6fb881a83270f140769155247e27142e28fcd2ca5045e0208ab68197115c05b800b179900b64d68b008017002c12f80b71791002e67d88250816032c05b8d5b06660d3454a807d022e002c5d1802d19ee064c1a8955c805b02dc1a68cfb104a102c41b855501960b2401480851ab60ccc31b816f2ab9002e05b807d152a045c1a68cfb104a102c41b855501960b2415f810b005202144988d5b0666) (ReplayFast.packedGroup 6 0x266042828100ea01cc038805500a2014c56a809911821ce404f8ad10dae2fe44f48e89237a1eccb2a8786813f2b54038807300a601d402880550132230439c8085045a027404f87b5127a30ca04ccad5010a08b414081cd1552091412186d5272e2ab41988ab90ea220444f08c1f070a03e42f28ac520ee1742042c1cd155201d4039807100aa01440299123158a242c1d782e5010a1d6c56a95191d4a1eba042c2e522462b146698aa51216073455497b11352278c04c8ac90daa40fc66f8add155a0214a958ab0813326a44f489651216448c5628cd3154a07d428197b105ca2ae404c809f0e96148c2708ac10ee61c9a560c6e121491dce55c874b13d23a243b949a995720a04408875115a90ebe55c8ab5075e242c8918ac51572589c4d4845f08a62b84558868107e24e424d4c281039a2aa404e809b0932252c4a38e11197e26a407c964707062ab4197821c935333a42e88ac115c1242e55c807500e601c402a805100a6230439f890b18ba2ae42f58aa500e201cc029807500a201544609123158a073c6878ae113522b524e1c0cb21c5242e55c85eb154a01c4039805300ea014402a88c10e7e448c5628281013a027c56a89c3156a073c687890b15c1343e43a92ca93872b54228807500e601c402a805100a6117c570868119d24c84434810515ba523c4e14ac18cca19dc428882915812a4e1408a9299730a043a28bef197246f2684c4850b8d313e56a8739156a0a0404e809f189e2fe4228845313d227b45588e8911461fecbb287b30f6a0ff45688f39054e32ee9898dc098bb2ad4627c281189d26a6140809d013e26a2627ce731a7a4d92485c7bb121526a63dd8739121732ec5fc48f987ea22de0a4806e902f4cd4210c0eb26750ebe2f58aa485030a0440b421d81da426c10e933485030a041cc8ab485030e2c0e68aa9157217ac2ef8aa5157a0e4c5568281247e5e643259366839b108456c807100e6014c03a805100aa07344608741075e0e7440843af88422b641ce89e91a2e0eba210cab908422af445b890b15c122de45b8add15aa23e455a81cd084258c4560807100e6014c03a805100aa230439e87bb105246f44e58cbf1cf22134558866912c356b456248f992c223e4570496188422af455c890b9dee176456248f9916e2b7443c88f91aba2ab247cc1cd084258c4560882900e201cc029807500a201544608abd0b4a22dc56e8ad50e7a094c198890b0fca23ec5688977001e1b04a8c4421916e2b7447c8ac514ae22dc56e88f9158a21dc77b8ae10c9a25845648107235e108247ccab904a623e45058c4e91f32ab462e807100e6014c03a805100aa073446088b715ba2b5439e94d9156a0b044858ae111f221ac60f90c513522ac20bdc1a302f5317655c8c4f8bce2a92567c6692ba12586038807300a601d40288055039a230456a87bb0e7a46f44e78e070d8237ea45bcacf155a2b54038807300a601d40288055039a230439e88b71dee470c5708ab5103e1eec8de89cb197e258245bcacf155a20cc45b4acf95aa01c4039805300ea014402a81cd11821cf404e809f159e273c4fc87fb01a61eec570969b1dee208c562861f1b663b5455a4acf95aa01c4039805300ea014402a81cd11821cf4698890a93231054bb2490b80e201cc029807500a201540e688c1013a02641c794ba8e933b547b843af80e201cc029807500a201540e688c1013a026455c8743297507360e6890b15b21ec41d78c4f1016014c03a805500e60144038963f04a6026c04f8ad501a61e3c3a48ac903de1d6437b822500da01a45678add0112376438a8991158221dc30c8ae1158a19a46b14acf839a014c03a805500e6014403889c38f2258fa4c8c86b1bb11d26485874915b1242e5678ab5075e2ab44c88c4f1016014c03a805500e6014403881cd2c7e094c04e8099013e2b543a989c3293a242c4f489ed03fe3a2468b88a30ff609b4bb287b3045a0ffc37e872d1562134c7244acf959e2b52628c1ef04512b3e5678ad900a601d402a807300a201c40e6963f0f222b7452b8816959f313c405805300ea0154039805100e20734b1f8c5115a90ebe4c88c4f1016014c03a805500e6014403881cd2c7e0d0455883af15b22ae456a80d30eaa2b3c55a8c5198a23172567c09d0136114c8de8dd309310ebe62783411562264404e809b159e0ebc55a84531a9212621d7cacf189e0d04558805300ea0154039805100e20734b1f83af15ba10ec68784691a122b82687c43b107a21bc5708ad50f6e486c72891bc875f014c03a805500e6014403881cd075d334e2f58ab8991f14448d04c5d8f1e1e445648add0eb250224c8c395156a0e7456c838b15aa0734029807500aa01cc02880712c7e3144931899098a321e43c88adc989f2b54029807500aa01cc0288071039a58fc6f989c380ea01cc038805500a2014c4c8c78f2a311d26029807500aa01cc0288071039a58fc56a878f1c7a2b22140c5df0bd60a021d7d63f0f222b520e6c253039a26441d78dbf15b21d2440b4773813a027c3d987fb15a91d2656c8ab9009e177c2f58abd154a0ed40e78e46875f073436e8ab50e922b641d789c315921dcc56a4acf8eae2ae23b9d02712151d263b98749132222de1298ab9009e22da565c8232d351dce0e68ad51b221dcc3aa8ab88ee72b5477b8ae1156a))))) (q (q (q (ReplayFast.packedGroup 6 0xee0008a8d12ce0004546875900762a7454f8a8500ee2a0401b886b10f22a8453a882904be19a426d8a6c807701dc540803b07160004546875904ca29b4b2b892719f6356c40a837f14ea21f41e1826315090dfe4118db3037e36dc30c912884cb20cc01d838b00022a3401c8037077a0edc1dd8a9514ca29d4534825f15423bdc138837f14e1097e01d83bb14d200045468a95076e29d418b838b007200d401b845f070e24ac68b898904c901de01d8001151a1d6436a80770776052e062880c80ef000454687590daa375c54e8015154200ec1c58a6d2cae249c12f8177101a0484a9487af029500ee0008ff31519000603b800100761cbc40a403b800200e401d84570d7e1b243608a9115121cc438887b300f22a843dd8a9488af1e6422b870e8f3301dc0008a6d259229b438789b914d2000403b8c8514ca24b41bd8039006a00dc1cd87988e6326e4496837b00ee000401c8035006e115c5368ddf14d21cc43ccc26b03fe0e1419c81771e5e29d46f58a948e63000464e807688af26e44968077000220641c5965680ef2a6403b8a7880f3218443194232d1101de54a873900f22fe401c803700ed01e61c58a950e7201e45508001007200ec1c9839914da29d419e8a710672115c719871115221ecc7f497b510c5115e03c8aa1000200e401b89b9125a0e2422885e51eca2a1219ec4250682128c86b968880f300e401b8a951526242c4dc839307320e7c4968a6d14ea299494c8a7114f256ac2ef8a7c800300e401b833d153200045368079152a115c54489a910ea2a845498961137224b41ce8a691e2e4a645384457867a2a644b28a9500f221ec3cc4079867a2a643988a75067a2a641cc833d153200e401b881100ef27a44f08c67183e4ba4387400594f217ac5324001867a2a64398833d1532000453a83a5000720444f08c1f2cad000654d8051146e2a8400a8a8110de2a744118875150a187c54a8079000a000c03b8001141e278c4f48cfb12ea115c6338c2d0f223d7c38787a714ba225c40187cc95370cf4a598a98946f0cf454c8393146d2a4e01c803b152525964b28a8495271ce491d4a3792c22a524d4ca85067a264654c89658bca29e24b0c33d1532242e01c803b0e721eec6ab8bf88e631cfc53c433d807200d419e8a8912162a844b08a950f421cc46b48a9d137221e443b837b14ea2a149e08a69017e42e24b0ca6d152a242c550833d151200e43d087bb1ad22a7463388790176282453a8e7914e1255654e87a1152924f63c382af2d0d242e19e8a89152a21ac3ccc7a115390cf601c80350f3229a419e8a6d12162a8400a886b1dee21cc5408a9d150a2a5453a88230c3e1cf41d08c831b65242e19e879914d21c0401c803b108e24f454e881f121621f47a38a95150a05dc3dd873d0e22319c504884d0cca19a454096310b9a3c4456d92fb0f22563c548490b94da29a453a83a1152a00e401a803b0f761cf4485493d867a29b43cc8a69007200d401d8879152a29d43dd873d0742242e3888c651bd50cf63cc8a69007200ec19e8a9d10d621e405d8a95154229d453887bb0e7a397473c433d867a2a8477b8a851216098e1318a6492171e6477b8a8514f2013c8e585d914f90cf63cc8a69007200d401d833d150a21f454a8a750f761cf438889b906f60e546f5433d8e020cf45409631138a29944858a9b102600f497d89a501e1242e01c80370076206c1c583b714ea117c1c3892b1c22319c4a58d45226a2a443f5ce7102ed0cf640f8039006e19a43f5881b07160edc53a845f06791fae01c803b0e5e2a543dd8e5e8f331e64bc18a6c8f334fcc54e879915421d7c38087af14fa58c454086250fd629d467c90b715091fae9f98a9d103e00dc5fd47afa7e62a7440f875f006e206cab5838b2cae29d41988bfb124e105430c8d5b1e651e663af8e2f14ca5cac1318a848ee721dcbfc43af953a1e8454442e58db61b648524281899225544b5852b0f2e13ba0e6c7991651027e7858831173102765ab8ba3161e4b9c6f5409b855e0a9c07a81450a6a01ba04cc08f2f9502164b7852a80eb56d43d08fc480ab1d748f7805480e711449d040718bf614940a740558dba1f54b448c7680a75a249c84051810a2b640e68aa90136026455a805107760f145568aa500a62b7405f8abd01aa32dc85f89611561014e0e68aa9010a2b6402883bb155a0cc41e28aa50716026455a84151322252c4a4891f19f60d5419f80c9157a170c30c883723d22b2a028c08515b20734554807500e601c402a805100a6027440d80bf0ebe1fac56e409d813a2b1455e85d91571027604e808515b201c4039805300ea014402a81cd155221dc56e8ad51e8628da04ec08510322b6204cc09915ba0734554808515b20f0456a808515b207348a34099839a2aa40428ad907823332042c05300aa01c4039807500a20264a8c80850e962ae2042cad50502014c02a807100e601d402880992a3220444f688a313c2307c4f48c6719721ecc3c787a115a22b7404f8acd013a2b845498ab5050202141168ae1010e2ac421587b30dba1e1c1538a571975027604281cd155209141168281013a026c172845109323f2c55a847915610b96042938310d1027e029805500e201cc03a80510132546465c87b3010a08b43808d6915c259543c386e52dda218c437886d189d) (ReplayFast.packedGroup 6 0x26be6868b9693072e5c4c18ef723ee3f3c0604983972e1ec44c18b2716aa003c4d78b8f107643145bd8659161a360c1c688010ffa38145b449af972e1ec40078b8f171a2d544c18b27172a3f3c0608dad0dba2e444d78b0d23be374e5788dc18bce2da26d6c83b107a060c774844505a20d2c773400f9b4e003a6c8c8111b0f1d445b44d6d8bbe2da26acd50f2a51355e1a0921495bf3adc27b8fbc84972b7c3c4871b0495074685a81d124ce2202470cff311c2259a35dc84701f2467433286ba926f161c49b4d519b0e2bfa52dc9cf1396381c65f8a5a9a8b4e8c64d4d3d8ac242042254ce58026034c9254cd3999e038436c8c4c999f0ef415b4cbb809e2a1a65cc7b30f763e7c0604cb7afce5072657d1d10d2d32aeaf98c552a42326c9d18dac94e306ec0db8a70991703b4776883918b13226036962499071b5cbcf4c779d12202263acb6d16b247146e9880898cb490c32a85c298bb0d0c9f24c5987724e4a25cc4b903ed315640a80bf103621e41e34c4f90860b6477647ed94462e8c5b58ee315e62d5c58780450fd9312e0bf8842988313dc6684c39aa6258b261bc4f52a5130ce3268842985b14445714c0f81da0ee41108f66981b174499c8972981301342d3d22d0b4d2f9e5f38b6a97f72dac587875517452f9e3a18b9e95c32c0c591875516611bfe37e91390dfd2b762f58be515fd2b660778485266201ba56ac6d715ae1bf2161c2c30df92b460d68dac9517034c5684a198db21b6c97f4205840a106c76647719a32333c2e64147828e054c0478d19199e023c68c85cc828f051c29f86e315161dc24d1cbc307262cba0e9c11f0b89051e0a98147134654a477a9106828f074ca9481af035a4f840a3877083a754a40488a19035e4f840a981d295a357045e1414782a60fd488385371e52051c0374acd89ea39549d64acb8fba1f6c7cb46038c0617fc4b0862110bd2b267e996b916312b16b9e87868adf379449344cd92ea33ec80a8791106e17f42fd87a90f4e058c266856f00b60212560c5350f091ebe62287ae957b104c655400fa0661d7c0074ab99e7e2e0255acf9502ed2ac63af8e44955b322c60f8c548e43261c4fc8a070bfa17ec8bc872080230e344f28e1100212aa644587cc954b22643e649b3940e20144d944bd86124c2c25e405180a23032550c05118b12a7602891a8924b0144492444380a23f72000c00100a2110a54dc00100a2486254cc00100a24b1a2e7c0510002173a54ac00100a22f9a4fac051000227d2549c00100a2395a51fc00100a228fa548c00100a23392200c0510801078e000805103c52a360288c4095130144000911c950b000402895d495030144000945094fb000402891248e4301443904a7980a23fe253ac051274d29c60008051240129b600080512ed529a60008ffe94cb014461b4011800201440084a5d800201446444a3780a2485a18ec001063912de02884b6932b014400089948a530144000852888cb01440008464941f00040288ffa93cb0144000915e935300048ee499180a24b8a4c6c051000226324b2c0511db1108e028842292c3000471b495580a2487a171c00105c515ae000856a9283014481e490b8002421a45ec00121dd18de02886369173000473248b5800201447f2489580022252006c0010019224e0008892911b000444648b380020144825489180022242445c001111522c60008051181122b600080511179226602880011171225e00080511131222600080511165020600080510101218e028889690c3014445a405b80a2016a42fc051116120fe0288c388f9b014445647af800222223ccc00100a22502149c00100a20a4a3b6c051181d1d1e21297908e633ab43b68b108e1f32042ad909c8aef0ce45a54457aad22efa1d7cbdb17922eec5d88b1917a21eec11b846925ad0e1e3c38fdf29b50dfe113978685e72cf4bcb9178813f027c63a42cd8e822ee2132c1c3020a04b2131c85f0ba502d697f8077acca04b201dc051000224c419c8f4b22f211a480b91f923a615dc7f28081016a02cc48689771ac20f7415e910c80730bcc1664005972a18945c2400387ae0f740b19158800329e454a8077000a2a741328a85000629b4bcc8001151a1e843c88a8915221b54b3e400380762a643a8800300760e4c54c40358cfe5bea002c00514ea098c5428ea500ed001654a803b153200141cc8a97195e001401d8a99073200e401a87531bd500de218883e800b29a401d8a99000a00ec54c839900ee00e401b837f14da0e1c54e8263150a087491f832f068218641c2947b14e10e1e1bf8a6d272a01da1bfca9500762a641cc9657125a27b4739875114f101de53e803b00ee2a62132c03b0bca2a62131c03b1321097e34085d100a659943f0824513c901de2ef8a78807729e403b8a6504be01dc5328a790076048c131425f8bc229f203bc001151a01dc53c803b151200e401a8037190a29b4198915314d20e3c3a7820724c101de01d8a8900022a3401c8035006e097c43c8a9514ea099454080890dba20341978a790e8e01dcbe48a69072a37ac6a8838480ef29e403b8a850bce2992132ca7904be21e453a886b15422a5403b8a8500762a240008a8d007200d43a3826514ca5f2453483951b2e312c6f5426580ee098e2f38a8484bf2a5401d83ae80ef00ec544887712a9)) (q (ReplayFast.packedGroup 6 0x13ac77392bd0a7632bc2e646ad97b23a9498d88430b864f8c1fe80c914060aa412c86ac8553298c15488430b82170c66884f10ab238b407042a994c60aa477686550e9a299c1a580e0952314347814a67877e09941a596651dce0a8400b8e0b0ba1298e36b86e30dca297e0708c6521490aa632182a92a85280e98d872f25ee2f64752931b0dae35dc37b84f709ea33448df8ee710860b3c776494f9eb6204249ec657214a056e32a8eed0c864c1c0ad88a48e9b19547768643054a4272257c3a9095d1c3e43089188b5f1b9485244af8e9a081c60e419d833a0694098432d882a0d6c868835301921bb440084e121b507c60078d6d172d003e0078b8f172a47cc5ca84af161a16bc5aa8317045207c45cc886b001e2e3c1968e9f218a20f4593817707fa081c1d0833308a6357a196c22903e22e64435883d07fa2e542578b0d0b5e2d5418b82291dee07c45cc886b206231f40a78b91065a2c9c05d8a6702ed0cb60078b8f045207c45cc886b1dee40c463e814f17221b041fe8b950b5e2d5419684af161a081c1d08317066231c46af8451197116be1148ed5001e16bc5c745a78dca24f219ec3b710e60cf2272d6c921e50cb600784af161a2e3c3a78b6884532e541968229171a003c5c787a119522e62196c5a7065a08a452b8b8c865b0ff4196817704522e342578b0d001e2e3c5aa85a7172a47144a5891f14fe35fc593432d801e0cb4a7f8b98865b08a4ad68b8c845303042578b0d001e2e3c8428b7b09ca4b4498d8b9516aa08a487e8b9084533f3c05d87b1218a4c6c257800f129e3bb441c82a7184a1c3c1968229189d13965ca800f171e1394b5149d58f8222c2272d08516f64c6c25780c1161a2d541ca84e5001e2e3c22f878f17261b7418b908516f627547768a0324f2125457883fd141642b495782a7184a420c1968c51189d280e22f84af161a0e544a589471c2232fc42787b32ee24abc0bb49d5895e03045868b55072a13940078b8f08be1e3c5c986dd210a2dec4ea894b128e384465f88510cca17042e197710b9a134c87a817693ab2d542578b0d062e48124a7cb95001e12bc5868b8f1f9e02ec4a78b2716aa081c18b90e6935f3a4ca95494f901e26ba257c94f095e2dea4d9c5c10b86326c9d48bff2ae5253e0f880bf173112be2579085171912be2578af12426169e5ca800f129d07c600794fe80f311bc8dc400f80f2003c0f88b5510fa423c5c6444989b236b21cbc3b70ebe38bc026844880f3003c0f88b5510fa21e443980c1072e1d7c03c834902ee169c0f38b2686931b5c3ac8e55223213d41a481810b8901e600781f116aa21e403c45a7801e07c45aa887d171a333c6e94397801e07c45aa887d16d22e347298d2283e32da40f880c11dee2e340bd8b27072e333c691439783e203045bd8ef70bb22e320bdc1f101823bdc5c6908f02f60e5c578417b8b4e1ec400781f1018221ac04f88010ffa2e6420a8b951dee2e34246926d161a0c5c1d097d50e5e1d644098b9116d2013c92582370f66298c22889b302f621a24d9d3c30262032407c8cf31b6d169e00781f1018221ac5cc8415172a3bdc1c6839715e249b458683170b4e260c4fc89ff123e228c6db927b093603240bb81b31365169e00781f101822e541cb8af124da2c3418b8331071a21ac5cc84151dee40546d98d73144e27fc0ff80c91146126c0d985a7278526ce93685c52d164f5c02784f52cca311a1cbc1f101823bdc1cb4983882a3bdc41b8e350c321b5c2e085c32232203427b8ee703f235ea1cbcdc1171907c6246800f03e2211c4418107072d0e9e41f856a872f2bc41cb8b0d091a211c1d38b9503e24b441d684e48b4f204c3c88d77172513965c887bb161a1cf480182371c3226cc42743a7874e5fda257c5e116d10e9e3ac86d5074e0e5c2468ff31b920f1a1d3c1f1108e1234441800e872f49b4bfb926d009a07c45cc884725a20e5c2d38b26872f2bc41cb848d200628e4198913b152107c60f880bb02ee003c43b8b9527e62c345b484af01a60e9c6678cbc895f5fac5c643a7972a034c3dd84e5172107c65ca8b2727e62c340f882c1172107c636a93f303e22c34593800f10ee2e345ca8b69101220344ea88a3204605dc608952883e32e5406987bb17221d64733400f874e003c0608967172212bc9f981f0895f2e5400780c1074e2d545cc92d112ce2e442578af1072e117c3dd884f140e38447038d1f161a377c52f8b26895f12bc4b38b90895f3c3458683a716aa003c060845f147208dc0f88b99152a321459341f18e022d545868395101e2e544c18df7058205dc05d86e6801f259c0074079895e2e62007c00f17262e443648ef7171a0e9c5aa8b9501a6280c586873d24962da2007c1f117223bdc5c683a716aa003c5cc86d700f23fa43ee8b69198e2e540bb84050bce32aa0f8c6d70eb207c46ff4cab9fe22bc47868b0c874f0e9c76a8b9319562c9c66c8d049b071e445cc41f183e22b0a655c3a71daa2e4c6558d0597321e445ca4cab874e203c7438caa874f2e546ae8b271a0a3fac6c180c1161a0e3c7028b271a0a2c3457883a71b062e4411b880f1c1a57cc64d84f501f2395468d92211725360e4078d829c1b2e5c7f597f69c0b05dc7e78df7867211a470c4dad8a1a46526c1c967172d32ae1a68b971dee2e34a6c8cab0cb9) (q (ReplayFast.packedGroup 6 0x1b5c72a84491f4915f63d08b9d0f222e8436b978b161e0edc5b590a71036424c1348a07109e11a43f5456fa2fa1e44765444dad824dba19fc05f067e35542264519a36a15742be444d889a35fc591444d820e35fc3df8ae6880f297424a433f8a32017c19f8ef702ee03049478a9e867f101c28c805f0ade048c083844d02ee3bdc060810710ee2a7c40c833f15de0ffc1a68459091a0f1c63d875d1e5639e219fc87710320e2c0838a9f1dee03041ff833308b220ac2c68d27067e1d743b98af721c65ff43608fec8b1b21dc40c838b1dee03041998459105643c22b7c05f1c622dcc6aa85e117091466ad6805e880f017c52b8406890731042e04407820e2d445758d5520f50fa64488908870f03d41fa415582aa070202fcb7700be2e242ec8ba7020e017cb1442338f8608cc70a430d93522a32114c5cd0ba606b455341559112239202fc05f02aa3912105cd11002d055e36083e91bf5055602f8155024651a20aad00d00be120c10582531c5e477cbe48b770e5e055c0838ba7110612340c98b35045205547be880d007a16ba114c33100be2ecc5de86c1090647845e58a5504524b441868a071412381c4878e890f4a38047918961070e16da0abc05f1766082cbe48bbd0d82120c71791e11796477c3978b7704a629541978107174e220c7cd848d02ae08a4968830d140e2824703890f1d12380479189610b6e0b141c3c9150631055e1058e2f2f92017c3978483177a202c5d991e117a605540ab83871ad6140c2e6951d150655ba1c3cc67141200f47a58b4d1ee654aa1a4d2d90b91082e58d805f1766120c5e9820b177a08dc1a4830b174e2f2c6b489b118ce282418689c51bca2cd21a4c20b14162d8c58d8bbd046e120c5e9805f17662cd4710851916ed082e5058b3506622c6c1c7805f1766505c105872f0906101c7f58f47169a0e1c5f586bf13420d24a9543879416120c5e984071fd63d1c5a6820b06162e9c4078a0519ce393496892fd109a1ecc545952b195e14441c3440794162cd41988b1b071e082c5e5805f1766505c2418bd316c625eca4b86dd2a560d2447d8fb3045a0bfa1a4cd5b06ae03242e28bff0e360bfa123c0ad0bf9082e58d805f1766120c729881b056a0e2c1de8b35282e2ddc3a7805f1766082c5de833109062f4c12390e30f62509c36e8dc2848f2d8c02f8bb31ab62fac53f86bf1b862d32105c3310ade31120cfc81b12ce0f0c441405f96ee017c5c496c300be2e245bb81072dbd017e02f819f238633e4083887d20fa1d64c0d86ef080e326a0cfcb7700be067c729943a833f067c36c86db276a551c956419f8eb2120c02f8bcb033e082c12384f509ee00f43568fa4848f1d645e5805f0906067c105956b17a63d34b3e95a884172ddcab58b1b0eaa120cabd419f901a1d642418ba717962ddc02f956b16361d54734952909ea57cc1e18109246203c497e4109901a54a427a87591ee60d2202fcbcb16ee120c5e98b6300be2e9c441881512ce1cbc3af8bbd23c22c6cbf58809169a272c52d8cbf178a0c3436b8e55007a3dca02fc483020e04243ac875f04e6017c704864f256259f2084c58d1796041c4f8820b0ba20424048819f1b561ad405292d88417205440d804d0d4e19fc3418273002e518c17a824703fa0f1c996820a8b1b2f2c08389f1102a267435385c3223216324cec5cd0a06174407c8bcb020e27c440d838b16c6120c5e982b5133a5ec494f9547268636f4a3192d118a6281c70883df1b922cd2629d21b109e3a045e2499d89062f4c5e58b77177a4784656873b1de6267442749f196ee120c5e986d70daa2f145de8273056a1cec7928c5313e132aeaa385d0995336ec6a18dd498cb1f54393878705f70beca6d4aa782125b047b149b39dee00549e989b30fb61f7400b96891a8a17342e095f315b6493c6448f831cd24b324d9d3d31dee00544d98aa70ac2156caf985c50f0a3e0c37180e6954f49047a8448396ee32ac241903916c5120e5bb8ef7174e32a45538bbd09062f1436480d316ee2f2c39d8ef7174e4f4c632924b1635120e553848318fb31f44c986e30dca038263ecc7d27523514a474c7d9dee00547a885c10ab61e14ab787db2d124e3a241caa7091a3bdc00a8c65199e1b5c59a880d090654a41a384f5223232246264aa7979631f45538bb30f1e2f1436e87d52752053c2e08ef7002a156c7a6865e995f4d5ca954cab9dee50ea553ccab0eb21b54632804f1dee205479888730b961444553943c99572ddc77b8ba718fa333c8064ca98bb22e2263ecb8916ee3bdcb614c658ebe38bc77b943c8a1f007c287939a98a31b647344c4f8db2135437b434386864972378c7592d7a3cbc3788e68988f1ea441f491d91321ea43e6408d8dae1d643ea900b123a023260ecf01106d2aa606880d71551299e44a8e02934f0e645af470794ce10ec752931b10863bb438382cf1ef6127e1da849e8e0f299c21d88431dda2f64383880b23921e1c3c58da109aa161400b95a306ce1712383ca6708763a9498d9432875f0ebc5a541038a961c1c81240cf88762f647528d0126360d046bc93e31dda0a9c2f880cf094e040c4d34a679d4a298e98d82a91ef51c1e3dd870694073f9c7e78b4e8d5b4af428a85890f090aa66808bd91d4a4c6c53186ad1dda1954321883914060aa4acd4a03854e) (ReplayFast.packedGroup 6 0x41cb85967700e23bdc2d89631001e189441980752f0640bc06084031ce205dc95384051a9a27fc3dd88a31b990a3e2e985d10cfe493a126c339121d069e4199815283501d6038807510fa3fac038807510fa069c1e08818834f01c403a81a71dee030455581e702ee33e43b28c8f0e563dc203ac303049a069c0388107106601c477b85b1051e0304b9180752c62048436e8177251241744208927140a0e047a5830103cd01d641985b100e23bdc81780c100ea33ec0cf970a8607069c55543018f6608b495b424d9ee2069e41985b100e23bdc81780c1034e003c312830109ce0a3c1268303243a27cc65f95fb18310c0e1268071020e0c042739723034e003c31288330b623bdc81780c1049e2a8c944905d2275093641980711dee16c418084e7051e3d0cb9a875f020e069c007902f01821b54bd897a9049a1be43d9872303fe0c0c1bf929f19e90c0e31285b1243a27cc65f89f9123e5c8c427845f0a860cc4b57430180e2041c180919719950c060388ef7018220cc2d8902f034e003c0838ab5049e59dc2d292a1066215ba127cef70dae54ac22491a0834f01c42d89631232e069c09081771dee030408381e70675093636a87592fda4e220d3c5b1024201c42738177078a20cc77b902f0182034c0d38a052a6d069e2d8883310824f620cfc33108be5c4a0bdc24d049e0c0c7d3407182f61b1c180807102f6067cc078682833f067c3948ed5067a19940bd830100e2005400788230c5a1bbc93787652e4e288c8558ab302ee069c1fe88370f4227fc4518a6e8ddf1b5c738880d2392173456d84d315a916be01580270b790cf60bd85dd02f641fc0bd85d90f422db418097270e5e0ef42d78341033e0cf40bd8071002a003c41185a50c5a603c9158c51009e01ac8e092ff04360dbc1fe85d9106e40844fc89f31c0e254ca3c85fb0a4a32022d7c17b06020d340cf8015001e208c31681770bb2177494387a10f521e9c2d792a716a116be2d289f913e625fc4a98a310bf617f4712813f10c6217c466895701b2432c2de458d96de2c24a7d8b7089932b945598b0686030c040cf817b0b6216bc37784c900e2067c00a800f02f61634085801324da4a0c393838d071e2c1a393c8230c5a1c9c6d990548e4f0cc441185a513f234c448f890f2b0e1b2c3669055104618b451380d1111a22a42ec8b09009237b2377c071280605ea2d7d0390cb913260bd819f002a003c0388301099221cc39388230b4a18b45d58a412e222d642d7838d144e17744fc89f313fe0344708890f12a6228c36586cd111a224446988dd0dde17f43a7818b08ba4d8a3a7c10124fe1c92377c8d30cce19ac45881011fad13260bd84c90dde477cb8e46ef8f42514a264c4c90602067c00a800f10461694393971116222ebc3f28bad1daa3fa43778b591fe205dc50887dd198d1c9e0bd87a10d8d13260389480860341040bd40718b1a004c0bd8301033e005400788230b4a18b426488730e4e1d643ae88130f7e49bc3ea86dd27421fac33289f312a601c2393c19f06021ca43ea86dd2742468cb4441d78daa075a264c301033e2b0c3a74301903a38bc40e819f0ee6217442d8877060213243934301833e1dcc42d885d103a21dc18097691c7a3dc243bc6dd1fea1c9c9c38cdd27c920760cf87730026217442d8873002a003c0bd87590eba204c937804f2d061efc36e87eb13fe228c43b8177080a176440e487787e2005c36e814f0a7654aa3f5c8230c5a28aca7885af07fa0d0456247bf8eb23dc23b9c19f29ae1d3e4b38f708e5305ec2ec96d48ddf105493745af904620dc6d990bb28891636c06817a89931b547b8419f8b6216340bd819f210a58c43ac8121099205da1e2d6310daa0f12264c65d24da5c9c12c419f8b1a05ec41985b109921d640cf865c899305ec31680c10b5e281467d88330b6240bc33485a512ea17ec2a78837059617f40b1858d0dd213242d78a071c0e25fc502817b018219a42d285ef0b1a20cc2d8902f0c5a16f42ec865d004e49b45b78b7316124a0c3dd84cd2295132601584c900b6256439445af82f6030433488330b6240bc377817b0b1a03042d887590bb2197472985ae8e5317642774725815a05840a046ef909a500c3dd94528d071764826458d8b1a05ea2e4c8db116116be6cb8b508b1b20cc85041f38dba4b6c3928729068e07cc3d987d71d5e586cbc8457d9fd6601a0bdc17b180d0f160908c3482f7601c0bd83c30b623fcc81c96310182003c2be8ba282f70f140bd8ba2878b2d5c5b585b11066301c1e293fd0eb21b545d18b0f0b1a003c00a81210182220c0bb889f15e61be40ff88fe878b16c4b18800f0b1a2e8a0bdd11b16522d5c51e85b1106617242d7817b002a0484060888302ee498c05b894920462c3c1e28c6d14f917265ab8b29082a429c2d89631173e003c2d2857d300e06fc5d489f9123e384493681cd071a2c3c1988c450dae2ca440693232a522fd4a5584d32ade36c22d7cb570b1a2ca488d98070c4a429c36a926d161e223c608952b2645163688d98070c4a2dacbc18b0f077a429cb93826913f220dcb3183fd2d1a39a22bec5b11eda163459488330afa1894a348833108e220c5ab8a3d1e1a2a4c587458d9066211c2be8883190a601a2bec57d106651a4c0388470b4a17bc8538e530ebe1d6412c8177039a)))) (q (q (ReplayFast.packedGroup 6 0x2e4436e96d70f09219e4338b9b001e2e5c52b8b9907aa28e43f58b3f13d23a242c784a10f421eec39c8b8f0ff61e441848b930dae1e143c38557054e4c2c7a0806e90cf003c5cb8a57173212841ea8b2710ea219c5c689e31842481c59f4b8d801e2e5c0f88bf919322a5c5c88245161912861ea8b8d094110f643d864d0ca63bac328843d2c2d128665684a118d932be5ca85c9801e36445cb44a18b92128490646bd99822fba250c87b19a2128432886bc8b9332b45cd8451001e2e5c1ea8b27195e0cc465c8b3f140648341fe8b9516d21d4435c881113c627844988cbf183e35848e991bb1a6e591c0b085c922b132e623a977e995f21ec2ce9354995b11441ea8b2708f20cc459f8a57001e2e5c1ea8b271732308449389e3070208b464cc00f172e2e5454b8bf910222c345c893892ce131b65cd800f172e2e5422883d5164e28e45cc92d11b0e0cc440889e313c2356c65f8c1f0f5213a492f8d3723a61dce3d38aa487ab0f545ca4477801e11dc5cb47578bd62bc223bc75716d10f560078b9718a62e6c55181f107aa2e4456a881113c232fc41992d10ee631b422888510cca2cfc23a847719f91dce0078b971546314c5cd81f115aa20444f08c1f197e278c67d883325a21a6451c83cf08d20ce480b87731a6e474c07c83b5039e33146088b7a98db2cfc55183d5172260b436e84251e3a0d0418943d5801e2e5c6298b9b03e22fe44f08cbf1b9e0f5459f432990ea362c19496950fbe005a629caa715451dce59f8c1f197e003c5cb8773067247e2620c86311c907c60078b9707162e3456681f116f630d45aa8c41161a0ec457881cf009e391a620cb8d159a07c45bd8c3516aa003c5cb839f15e230de0769335086e3162236cd0b08d930d60078399172d30468dd889914e92fa636080670b9d2e36593800f07262e5a547d23f15e1249634388868b7716ec45648d98e7239fa1eac3d515e256ac417c1f116f50f560078b970bd62da216ec2371249050e24683cf171a278c0658b9902861144bf98b9b26422b320a1c00f172e2e344f18d5b1b7207fc1d2833307fe0d544f688a313d2319c4988b95079e125c24a9007161a0b7418787fd105e324c46c8b8f0dae35dc858872f0eb62e445b48143151e0f520a1c167031202b40a188df11b6222454c8cb291b3059c1ff833314722fa446a83d5031202b40a188d915192fa651c890515190b761ff800f172e0e945c689ed1146125c19989e31ab60d540b38b95200e01946dc893107ae52340ed8189015a4da416e4b8d972a003c5cb83a51b212b365668b8c95ab003c6c38b9695a72dec2f18af0959b003c8354ac58d9a2242555c015001e2e5c51c8990954f010cc164aa394ae2e6254fcb8f002a2ed2549c3472c850acea3182b2950708543ad929494df06b4bd24a5ba3920c4a4f8cc3717e9261e314898686d7206c1b595f293b344642e185c101c203ac27b86db0e2926a65c385a513b1268658680151639261e41189872dc5267664c896088b708f422d8380922b27b445189e1183e11740c5849691f71ce476648af8fe22a640c6c495031a126a44fc7a90e1a1fde42f81d90fed21de3fb885e90b7178c5bd44a9883212a2420c83f2d2d20760e0849a8fd7278c05b898d164d1dce5788b3f073e11a419c911315351d3e50c939c8e532e7c66790f88e4f283445191308e472e040388bbd10d61bac8ef86ef8eca5d4a375cef7173e43e437786eb15ed1bbe377926d1626333c5968b5b17723bdc5cf886b218a369c9418b4501a60ffc7f7954e8ddf2d6c6678b2d24da2c4c1d08bb91dee2e7c00a8b91177a208c30f8db3082a27e44fd891f1d122dbc40480d30dae0dfc5fa880c8dd73bdcb3c46c786623f5a356c08112311a0e4f08c1f197e278c043822f0075193eb188aef2f2e4912201c0170d2e17444578ad30b861714ba1942c8603179c5754109a4de15bc0848b6500ea100c180456f87160e3c7a18b0688072d7c0388b5328260dfe27b84f5002a1b5c40686ad007d0c060388b5306620054007882310662d5c92b834d0b8217148168c890192313486693d7096104265af883300e22d4c03a8847103e261444188150ebe095c0bb8301205a04242014301906626140388b5309ea3954a4a407580ea0dfc583838f16b608dc1988ef70182001440f834d1066261486e81e71c2a05dc2288301292a1b5c2b78e55223213d432792d90dfa0a9cae187871b4205622b7c2af1e3a1aac84e44e797d239521bfc075000a20cc5af898507b6504a03ac0750246001203ac00500ea0dfc1edc75f0dae0f6a1bfcef700ea49b420a80c1103e139c57d92ed06fd139e77b80c1103e105403a926d0f22573457c837f98f6306219ec6eb302d0c0631c95e5159a44649eb946480eb3bdc0608005103e01d430c90fb23d101d6060838d082a0cc422f807500522934b7a8a2080eb3ddc53e40059dee03040388b53146a58c45c0807506020014a9c830388be2a52002cef701821d7c00287bb00e2207c1a6883308be213c7178e82860301c47a741a783ba363444c407580e22d4c41980750dd23c1203ac07116fe3bdc0608b81170a1eec3c88d4d170605dc083824e80e301c408381a706061b54038807523860c02181c07500e2470c03881070606069a19dc0ab07050c0e03a83010eb25e0c0a5430180e2) (ReplayFast.packedGroup 6 0x5e8c2088aa490f705dc5a5486781822f420f8c1f10b85216e79a97ca84130e94104485988260d52420c16d15191c9e6e385c686775c5c43240af815e0cea01dcd37067200ec00388b48d371164393869b17a920be24286f32b491fae22084f71a111d5e076946a8e7f13649cd46af911623ac3e6820d082623ea354c8431e720a9c776467588f24e822e4d1e72d111616646800288fb21bc8f38d6508f9130e38687110d96142a260c7930f991286162831888ef11bc92d443d8dc61e121eac09b0f090eae156968882b7195c0ad40b7816e39b2176c74d043649cc27b90b084e3162c6d0869684df1f546a38c56801f003c566415d854e3baa0a1d3990b9902860648c58806f3104b2e400f801e2e5c6b68b95006e2c9c0508b55001e05745cc8143167e2e5c5bd82ed16d21d4440889e31ab61e445c987a11b6e2e3c06484e682bb2dec1378d15173500de5bd826f17362da40078b97172a1d4401b8b3f07aa34545cc403782ba2e3c5bd8b9504de2e6c01b96a282bb0bb45ca85c913d2319c5b4800f172e1d441378b9b02ba450c5cc83d5167e0d041388b910b9a35f428197be84e32e541378b9b22862e640078b9716d21d441ea8271167d0bb60508c3516a909be0508b55001e2e5c5bd8a390732117c5ca826f171e2fbc3d089e313c227b45cc82ed126232fc60f88a307562c9c4218c9f24e60ff459f8fcf0a92125c24a8d61067234dc8e9815f14b90eae0508b55001e2e5c22f8b95073209bc5c78bef16f61e845cc82ed0d3228e40a187a5167e210c4f08c1f07be0cc44f688a313c6356c1fe9307092e0d5448a8549021a059c420426f96d2003c5cb8b950ea202845aa845f07322dec51c826f164e050c1988811167e278c4f08d3f1ab632fc540921b17320bb45c986d710860ff4983835309ee2fca137cb69001e2e5c5ca875101422d5422f8399147210f44c8881f10222cfc66183ab13d227845c883fd1a2e32fc7a487b3261a1b541a08b69001e2e5c3a88b7b01422d549cb8787161a38a4153831703fe4b641378a8e887b2da40078b9716f62e64ba587568757003c5cb80a116aa117c1cc8b690d3228e41d589ed1b521ddc2aa86368757003c5cb845f073220dc67f89f913fe1cbc3a584770e7e247c45183ab171d0f560508aab16a907c661580e0838f34b4408415d81422d540078b970d022e6c33281c7167e2f545038d3f02b9071e3408b9b01422d5422f8c3b038e199425081f113c232fc96983d5055a4c321ead2d318be4c3477e8b9087572c341d58b90838f071c1ea8b9b0d0e1f745ca8b931b0602845aa914323ee2c9c0a18b3e87ab02845aa800f172e1ecc3329003073221545038d3f195d0eae0078b970e020e6451c86e90daa0be466f8b2685f3105454a8331262107c60078b97014239cc5aa41c781422d540078b9710b21a9c0e38a0325a207c41d28c9f164d07c642c8b9b0f6619940508b55195e45944f041c78f66003c5cb8859173619944268a071a7e02845aa815d894239ca050c00f172e071c3d98b9502ba199421e8b9b060a028443d92cf03e2361c74540a18142003c5cb843d1736057433281c70f6630ec17c84a1098613041c58e8b140610ac96840a1801e2e5c21e8b9b038e057433287b307aa2c9c0e786a915e20eac2508e8b1406028496844a195aa2e520aec15d173610f66298b9482bb071c21e8b99172a1e445c992cf0b0a1ea43d3815d0cea2e443ec84a08ceb07c45ca800f172e071c3d983d5164e123451c873919862fe47458cff033627a44f0841d1d12319c65f883f0f9a244c237856b11321fec2b9823701c912863eb938e82bb10f45cc83d5172a1e845c7879117261b5c25087a70f521a6451c8619105e16c431b911902ba19d4036933a8ceb36747734585801e2e5c1ea8b27038e2e540f8879117261e845c786d709421abc3d387a90d3228e457885850cea0ff498587eb10b616c427b86370dfa1bdc0ff872f1246292a3f5cb8f03e2003c5cb97f719fe13dc881458595e22e3c36b81c707aa1facbfb92d9054e13ac1fb8585228a3e1a3f5c00f172e4c2c325885a8ceb003c5cb83d5038e2e540f8879117261e845c784a10d5e2bc442d8b95001e2e5c1ea8b270cea356c4f18d908d5f003c5cb84511972330c3eb8b908ceb1b5c78e86750d5e13d47739529054e23e2357c6fd0b8e07fc064917306ae0cbc1fa467580d613dc2e3925522e635ec1fa44a183e22e540078b9714722cfc3f58d90887b21ec41d800f172e10f40e78af10c9a216a21ec87b07aa10f48fb90ac887b003c5cb84a10c9a10f456944a190f61ada182c305035e162c00b427d866247e20e3c1c7172909e63a08ec2838f2a8c1ea8b27147220ccc168aa717364b445c689e30fd633ec6ad8b3f04f21ea40e3427983e2107467b87a116f62e3c4f88d7c838f60b441986af09420f545938a39259e2e344f189e10fd633ec65f8c1f167e3e9c3d08b8f0dae1e143c382ad10ce19d441b83fd01360fd4a948c4f0a762ffc00b86fd038e570c13e82790975026e15682a70136005c29892bb116d19d651c87a70f9a263c41f8833259e1a6430c8c2100fe19d4a824c2191621594018801690cf003c2938b968d5f295c5cc8b8d10ce1abc3d08b8f0f222e4c36b87850af2155c2a09119105d2e360f885c890cf295c5cc982d10ce)) (q (ReplayFast.packedGroup 6 0x4a401b805f00e22dfc094803700be01c477c40f781ee04a401b805f00e22e147388efa81ef04a401b805f00e203dc5c28b5316fa28d4090800f104640541e7880f164a0cc46d98415071a289c4fc89fb13e627f44ff8d731c22381c74489531336228c0818b8108b6074c1388451048e19943338869115a22c43d988ef12ba236c392837d03be200c2d5899d0eda3c8c389873b18dd077e487860103be1344448437d9c220e341988823000e16b4055890f1a361b0411b87a90419091e1be85ad048d0df61c683e706fa3e640de85970b2610421bec37d01b50f9e0dd81610d4a126c2fe85930fe61fe440185ab0eda1c321bec8c7119222644c08a990b2617b435284930b6d09c65a98b25071a538c55e80af1a9e036c124ca1b0201074e0c5845d1c35040e0ff8055260a38f45bf40f7806e017c038812902424054007882316a60304bcb8d8f140a33ec02f807110462d4c6d98b2516fa220c6428f06806f04a4090800f03a6030441480371f6a343405d810301ee210c32c8249140e09c4a95837d184a07921bec1210176384400780c110520f3c40786e705822d4c19dd05516ad0b0600781911c421694a9c980484e3384400788290d7e1b743738331121e16946e2979b300903de08181290242003c0e980c1105200dc7da8d0d01760ff421a8271058254ac36e833b01ee3a1219dd665276503de5028975140e0484007882901ee04d44c58b250c9e2d4a07bce112a5203dc06380f91d42433c090800f1052117c26d8f7f29c50b0698386e30a6a37bc4064271a60e10cc1fe81030252048400781d3018220a401b8fb51a1a02ec112824904e2395427990b084933a1442686dd184a1ecca95824926ad09c609083cf101e281c506891f114623ec1388b21160e2d64198838f14f509c6007845f0642125418b8b032ffe06420e9c86b14222b2c19d4103901e199408181d310cd040e7da8d0d017604a4090800f204a19a45948b570206210c32c8b0f05822e7c36e8c252a56079612482fe820734340948121001e19a45ab845f01762ca41c68331147a19cc33890252f2e20a41fe93070a92040c4278a07141a247c451901d080d040e0948121020500de68680bb02520484007861903ca210c41d83fd260e21ac2a480c11052117c01b8851109e040e3d981030dba3d7201bc1e508be281c506891f1c22228c1388b7d165228f4750927d0c4e0cc41c68065006e125a138ca0d1146281c708891f08be188430d8a35164a538c198838d00ca31ec1aa88f9107e234c89e41e596a6186c5ab419190520cc41c68d8f09b6138c70b8a07140a0df40f2891f12ea17f42fd80b30322134444888dd0e4a21640a041d39d8a21ac565886482fb170c2e284f10cbd05262c5857f0d6904a60be81291f6a074c138814907d509c67a6806900d61b8c27a84d509a6112cab785d30b9a565407593351b6204142c5869683a73ed40be812903a601bcb2783e704e20faea948e1d2a5509c67da81d300de593c1f3817d1efa1b8c2788535068217046ac8a912ade4b5492a92d90a22005c08285d12e2e09c21f3c0bd1efa1b8c29a92b483a73ed409482a703a617042e1848904ef202ca9484d509d5074e094826308660a9c03683e7220e202ca9484eb185209dc26c865f0ba617348d081d30d4e20621f3c12904c6109c219842d054e01b47da83e71efa35f4201872b07d5098e15383f307ee202ca9484eb18521364131417d87da05f4a94880b054e1e145ff85351e9a01ba0becfa71efa203436e853b02fa09ca29dc1290a760fd41f682a7030601bc2b085c507da04a47d382a70a760fd40c1806f0ac2203436e8f7d23b60384af9453b87da3e9c7be82a7029202f40378fdb1f4e3df405e85c287db04a47d383ed0806202cbc9952888073df4a3283fa87db04a47d383ed080612267be80bd07f5100e201880b2a5226f43c6440387da04a42018fa71e721e1c91993072616202c37180bd1bd10fb62e183ed0807156c3c443ed8252170c8b683ed26163ce21f6c3ed2a562ffc2e243ed825201bca2a880b0dba1b5c2f885c307d728e432f42838a8245142ad85c6825304a41f68fb5101a3df46be80bd132504a67da8128828f2c845918809160504a624481470b0e0a0c7be86e307d63bd4094878d09aa136429d85c11e9a17142e685d30d625eec34b86a729d90a0ea94952b08061e0c1fc8283218a4c1c41c847f8ab21702141d5292a56100c3c183f90b0e12240a382830d5611fcb4492bd0b99100ea958e550806198442e8cab132519862018661142116a651381088807198414196231dda210c1f087888507161c2d4952b0dba3954a948489028e28e41418ef508050a0ea9480e102fa031c64481ab089e0a0a51cc05f00ea4aaa330c5871dea04a22c3c58719723df4371853b07d61e2a2c3ccb91caa54ac4c995470ba2161caa4448986823df4244842523b61982244c3411efa3ed47348e7123b6031c0d5848902521e2415383e11b9504a6a47812889131e0c88a92330ab615642e34147828e32e4bdc853d0c824bec30b930b054e0c141fc880b1e31051e7da8147002a12240948a390c2a14fca95817d0dba09ca51cd2fb2c1254ac36e8faf1f91113e0c1844e931f1b94549492380e237e247dcfbf170923e60db8463092d22de013802906b5104652e838d0936) (q (ReplayFast.packedGroup 6 0x94c77b800502ee00740358af32072282ca628b290196249a035cef716d601141cd8be700d62e8200ec237000a05dc00e810b0736139405d874300e900767b880f70dd238c400e89b1283a3e7481c8b5c803b38c4002817701964a843c8801c81ef00140bb84051fe238c205dc237000a05dc085839b09ca01d4022806b16ba4a1c59795f30196326c49389dc80eb00140bb833916a24a1caf98b231936032cbac406b81a608dc0028177067250344dc837b125a09ac1c281ff01f253245f88f70803b2eb46678af8800b045c07b800501a601ac00e810300ea017c6c480bb028e04845ad8b2102ae2c1a090c1470242007400280d300d601d402f8c2f0112040c6c48175018247643c784dc82eb051c00e800501a601ac07b807500be02ec0818d89022e21ac40c83c700264fa42658157279d051e090801d000a034c03580f700ea017c05d8c2f0112003c0818d891da21ec45208b59175a2cac5d7971116222eaca17943f064208dca0e924b10d631c44d889b910321f941008e1f06f60f1c2d6888b04da042c4534121800a00747b8833e822f03dc035801d0206001408b8ef7067e0304a1780712519045e090800f01ee0014035801d02061ec40a393dd0b4a01c402f80bb078e073440c886b022d051e0028013028e248c02f41478026001400e8f0f00d6040c00287b10176048400785a5039a00746c4801301ee034c76881170e464f3c1988cef137d045e090800f0b4a040c035801d1b1202ec07b80051da21ec4060942f0dce19a4271903681ef343407b406b80d602fc07bc05f00eb00740ba406b80d6007400293dc80d701c402f833f003a01ac4358f0880d701c402f833f0cb25aec00280bb0242003c2d281030f6203047688c0108be4f3c7f08c18803b0074002806b067e01c4699406b80d600747b6406b820e01ac07b805f028e13cca9493d72f662032035c07500d6045c0a3d22b24da00740908103000a1ec4a6c8013033a367c0819283002600140698121001e1ec41e7880f028e2e045cf8b2d2a9e186c39189cf0182384433482c0828f1cf40a385a503062df20a3c1cd03be051c40483310fca2dc20efc2370e7a0c5c1ca89cf1a62381c13687110a3e51e20cec005245649b4090800f02061ec44078b07162a2c4cbff8b03161e1b241988977140a365c433886b206101d603a811683072e04a038b0b16a6492c5b3411780be03de9368071003a2c2c5b380f7020601c45c0874316fa0014a038ce516a501d6936801d27ae01d436c97b280eb02ec0908c4d014610cc32d8842803b001403a801f0db213d488c8f4d0b8a03240c18ccf24da1bdc027801d03be045c04490c51a1a203443588130dfa0cbc06081f3033a3bd4ae141f3820600143d880131d82007c0ac8eab2b8603e42288c19140e38441c183df0add077e2e2806d19a5045e9368ccf0c32040c002805f0cbe00541ac80f10786045a0c1c07509ea17147a686d91cd2495203ad3d700e9045e08180050f6216a43734075822e54a400281df2a8e170c03a8069030650aa03ac1df2a8e593c03795eb03be551cb27806f03e61714b32952900ea548440d8c55078e33e4b4540758206001405f956b00be5a2c03a92a083e7077cb329547009a170c2e2964f022e54a40818005007a03c44908771101a316c40a96ed094e0bdc3798289078d077e08194c8822f040c9eb80bd2a7e5a92081c1170daa1a4408141d389ea54aa094cf311dea30c208bc103000a3dc402f81d31086195432b883d1a1a0cfc08b9443025217140ef8813104234f20efc5c5132613ec26992da8253040ca2181d3108619540028089025216fc0ef9529127a07cc62a41df8dbe14447d085cc83a7040c00281d31ee2017c983865503be1704b27944309e207ce38b954883bf00140e98f7100be040c9838655107621ac06087b101a60224007833f025230bc334884d140e247c9e783fd06623cca0e9c12902061b543ac8ab70df213dc84582d726164c1c22785c283230cc45344129822e040c505804b068212e440687790455045e094805f000a045c7b84175800a3dc208bc75d022e040a094c0bf020705d40818071025105d6081807100be34340818071067e0cec081807100be0cfc0ba80c1000a034c05d8121001e16943d883cf101e117c4278a091d1223ec0e9861b0cd206440a341d3820601c419f88fb02ea001429793de82eb0304081807100be4fcc081807100be5c7c0028c010eba040c0388005067e30bc090807100be02ec00785a5079e203c30d86690bba06447178ae682070484007800501ee2d4c081805f067e2df45c281750182365c5048e8903a64fcc78741d3970a034c5a98b0b10122d9a0bac1030253359c02f4103800a34ca07bc00517062e1468680378f22017a002c03701ee00143ac8856800b03dc7388129006e0cfc03880f7164a0014185824e81ef00dc19f8071025256b47824037825200dc02f80711e9e040c01b805f00e204a407b80c120a605d207bced501ed05d601b805f00e204a407b84a5020654e45858a350242003c4119797109a281c5028e0702ea1cbc3888dfb170a200c2664175a7ae00dc02f8071025203dc25286d70dee1be47388d7d04ee0892081c03700be01c409480f7094a048480a8b8102ea0304bcb81030eb207cc55b84d31ca905d63ea81748207) (ReplayFast.packedGroup 6 0xc5c08b83ad00962e7ca62873d1256384468b894b013a046424c404b808a045c0858175009604bc25c822b06c2052e3bc880c825f01d40ba880f025e219c5be807100be21aca6b8c2f0eb21b540a5412f800a05dc19c807502ea2c3c5ab8ba3022e0eb441581a3025e055a0d1cb9f25ce571a097c075000a2e8c08b810b02ea012c0bb8bfb0fda08b42358ba10f1e12e45ce404583463fcc03a8175161e045c5b58045025e03045ab83ad000a05dc5f3854b1cf2281c698809c834700140bb807516ae04bc06084591056045c0ba8b0f075a28f45ce81a3173e1cdc11a8ba30a960c5c73c8a07141228347038e89114628543fd849924122a342b481b51131068e03a8b9d000a05dc5ab812f0182116408b8175161e0eb40d1961f16520ffc1038d5f062e2e8a0d1c075173a00140bb8175022e042c5d18bfb0fda1e3c1168ba102ae08ac17f91da82af517c5b5412f80ea20644358ba300be446c097881b02ea1d640ab412f80ea2df4038812e830301d405f96b082eb045c085807502ea430c02f417580ea301c08b807516ae00140bb880f27e61d7c02f882500e210145be881b19920e2c991961f1652032c493894921c636ec43380151746260c4fc891f06aa043493f412fa2ba017a08bc11702ea01d45798b57000a05dcbe480bf23be4fcc5cf963116fa21ac5ce800f1406030436085a50a9639e41268a06822f05d408b812f030200540a3418180ea04bc0028902825f01d408b8b7d1c622d5c587831715e628f40028177077a060402781df018220ac22c97271fe62e746098339072a08cc3c78ba10dba443c00785a502aa25fc708890f0f4a4c0ca8886c501f204bc0988eab019206cc0d185bd0932175431189490e321e1c5078931236d05564a58a072412126469b81dd02a9077e03a817515e606041de886b29ae498c617418182ea01d45798181039b21ac642418180ea2bcc0c08b6b173e2c3c7188b57000a05dc06087bb1cf2281c1349726830301d40ba8e31173e2bcc642886b2ded045e03a8af3141601d45878e3116ae00140bb880f165206045cf8117033b00744334117822e408a0c0c00500ea4c8c03a8b0f02ea38c4002817703022e743ac975304b1060603a8b5716520e84002817707fe587c18b970682eb01d45ab805f030205d44a48b0f000a05dc93d8ba2830301d4579805f24da446c718417580ea2bcc0388b7d000a05dc0658cbb1651055e00e8106828f21ac03a8005301104868238b08820f2dbc03a8bb916262e7c5ad800502ee203ca38810710ce1bac3b281211296247ca7297272ff5048618b800502ee401c8bd8b2d2e4e2bda083cb1316b60e54002817728e22ee418b8075173e041c811917b165a2bdc394811b8eca5c9a083c00502ee20ac19c832a820701c403a800502ee2d4c5be8b0b2c623d4c99540f786022d4203ac33f00e201d407b8103164a0cfc03888332f063c12081c0f7067e01c403a8a3516a62e140818aef24da3bea081c33f000a05dc77b80c10be62524493840508b20e8c24b83a3202e043453e40f7867e01c403a800502ee2d4c58580f7164a3bdc06085f31292408c5c240f780ea0cfc0388b0b000a05dc5a984051dee030422c8a35069a2d9c0838aef075a01145c287a1062e1ea43aa88ff16fe12544a589491a6233ec6f588fd0f221e9c0ec8b83041e0f14478800f0c56218203ac07501ee0cfc00281771dee0304412812325124174936972321c617cc41983db27b103debc1812280eb040c07b800502ee0cfc4128ef70182565c03a8b030be6067a03ac00502ee0cfc07b8ef70182048c19e81070d1e0cfc3c88075165d045e3dd843e8207048c667800502ee3bdc06080f708b2013c19f882514460ce40818b1700ea034c70a84b91829040e0918ccf14460cfc08180752691040e00281771dee030419c8123199e288c19f80f7080a209419591c481ef048c0028177067e209477b80c1020e41745118f8903ce1d6436a8c8f2f524e7c48b4075867e20cc77b80c1000a05dc09181070dae01d4bcc933b00da3f04bcf89a50eb2326c19c82730d76204c8484075800a05dc77b80c1067e079c2588b0316462c8408d8b3115c2011418b8459092a252c4a38d31197e37ac73c822d0f663a74880401d803a01ae77b8015000a3b5403a80bf00d609cc64480f7045606042df865f2be6156c7c191db0dc64b3207bc75f06fe0daa035c0bf24da31f200ec01d00d62c245b88b73017e00da05dc819102a477c1dd80bb0ebe34f4af9406b80d63b1c1e08bd9162a00dc58b406b81a63bdc0028177067201ac43580bf2ea620645838b15161e28849418b170eca0e2c22980bb1dda1104581883d05ae2fc4a6480f925c20e0c654850712563a2453840bb8b8617047fb827280d73bdc00a800f00be5254ba3805f000a05dc418861f00be580c002817708a6017c9e9980f24da57cc95086cf19350076129801d00d601d600280750dae0dfc4068f4d0b8a1bf40f7967d069635ea03ac7652ea6206c63e822b078e59ac8ed406b9daa007600e805f04a64a0c0698237000a05dc5ec806b2d5231a45e0406b84a621ac5ec8c9d01a63bdc0028177067201ac03a8b5d2d4e2dc4be6880880eb094c43588150eca32749418237000a05dc19c940d137224b469a838501f253249da8ed280d72e849918cb6803b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ca4a408d80aa012c00a800f011a535c435805f00e2046c5a9408d802a012c0068075000a47349e9405580960114be4865c809701d40258b5f012a2d6c04680bf0eba5f2402f82d300aa4192046c04b012a2d6c5af809d002a02ec02f87a1292a02345ac40bb813a012c04a8b5b16be21ac4b394d729110276006804b164200140bb81e701810256025800d164201d400281770e020074084805f017e0962025c075012a1c0400e804b017e220c05d404b800a05dc04a8701003a012a04ac00502ee114c04e8095020e49b408b409581a60274374800d00ea259c3ac86d51e62172c2888129001e04bc02f80bf18aa1bdc4ec804f0b7e3bb432b80a5012904be002817710620e341ff8453001a4a2402280cb0c3e2acc70d89271292289c6b9900f1c6206dc8e2831503b60aec1068e6f11d6234489e412980ea00546eb888281a702740068b3116462cb44b38759025e2c0c0948045000a05dc1af886b01a65fac0604129801a1d640978917009e1b5479885cb0a2204a44b3807500be220c0298695011e0bd4b328307254104be0068b23008a5f248c4409d801a011403a800502ee051c596812f017e1d74be4805f05a65c8c04e8ae6825f00345958b23166200140bb832116061e8402f812f238a0ff40be86dd101a0d2c0c188430e9a35ea0bec00d279d04be022800502ee203c4a5894d128e38447448cbf10125dc40974147801a0014944817707fe0e340a3817d0302041c588819306aa03240c14193800a05dc407891b197e307cbb887a110ce017c43594d70995060e00680051326593c2e28ed309f50606022838d000a05dc1ff84530b620034944880f017e017c41280cb1292438c84c8abd10ce0054007861f196a289c4fc89f3004e032448f892f2c9e17141158d4b09f65f2409f84c714d22eaa0bec045000a05f40bb4147808a00140bb8253020e051c0bec0131c6208ac0de914e828f0e34002817707fe114c022880f200e252c4a48947123e38440658cbf14fe017cbb88c75025f219cc1080d28243051c02f411b800a05dc2298831001a0114038861f170a2c944478b0a8233003c00a8866822f00345968075000a05dca0589490196017c05f8106818b283c0f94085800a05dc025c07504b2003604297270096045c0629631001a021400987b1000a05dc08c98030b19046602581170e5e031400680d3010a004c02285d90305045e3af80850026011400681b5018b02141de8075150e206c07689c5009e09fc08d819306ee47247e6817c810b012c04283bb018a045c09d80bf1365045e0c0813a818b30240424089802a003a042c04515ea021402f800d00ea4192042c00d0f62012c022800502ee02249418a2306720214083801d018a37145ae8b070fca2d7a062c00502ee0ce40698453024208dc5568edd13962dc44048bc0810b00140bb833914460034044804b01a61ec402280750182417470a879b046e0482035c05f023201c445f400d80d6003409d406b801a012c03580bf197a3e0c3b2822b103659ac073406b810a00140bb805f104a00340258075103220541c583bb00d6030482e87651f123244097800e810b01d4441804b00d5003603a8005077a00340428a87103603b4667881910d6013c13f83770c1e1ee2042c00d039a012c02f80711702040cbc181a2801b003436b804b2f1603046678045000a05dc009808517021eec0f74085800a05dc022804b0182003466786d72f160f14415800f0cd231cc5038e11180500360028177018220ac03a876b0096011406291f1001e19a47c78a07140a282470389751d12045c009811b2e4e1cbc0ef8fe30b5616b42d298033002601451a90510f76380479186a1058a1e8c459800d010a07ca0efcab90bb2500c0bac6c116d9046e8ef8c8b247d045e1de80752d61031608d804b808a001408b804b0f66034c36e80c50eba077c3ac83bd190a21ac0ba905d0182003c50186691fa228144988787000a05dc19c829105f624ec1eb935707fa37c20efc1170096034c65e81df027503163d980d30dba0db4a26404b822e03143ac9727009604ea0f7c1ef170907ce301861d0bfd031602280c515e9077e62e822b13a614440734175a21e0222062c117008a00140bb80c502ea3214be4886b01823d2c5038a0512fe25d40da910f001e07bc30d81de83df2d4c5b397eb1615077e334882b0b4a17644c58fe30b5e38945b6813f061906d63058f0e82eb031409dc65d008903de2e68ad10ba5031608b80bf253a03dc23586dd101a274c38e80c481ef00140bb8117027621ac06080bf253a011403a8089001e19a40ba89cb197e214c07b41759b364ca42cc87fb0a7250fa09dce9f022f045c3ac875d000a05dc02f882500ea05d406081b503be53c430c813b221e0f8a0efc00502ee27cc65f8f4b221e034a0dac0c1000a05dc4128045001e187c334906e82eb045c3ae804f0eb2017c038807502ea2a1c0d1cefb002505d602f811702ea204ca6b87be82eb045c0abc75d0eb2072c114411799925c9c02f8117002a003c09794950dba031462b412f80be011430f8a2300ea00140bb89ef099237f447e411980be01c403a800502ee475c3f1411780ea3e8a04ec0151566003a025c7590daa1104406872723920d9c27a86fa808b01140ba811702160f1c0028075264605d45878b571746) (ReplayFast.packedGroup 6 0x1459a8bcf07fa20040648de90d720f843c386dd0dae25145de405f802a0d14a94805f0a7a1e041fd91f5060a1742035c01510ce018c59b8bb502a21ae202fc617002a0d14a94830507f60ab468c404b802a0d1429f8615009601560028bcf2a1a4beca1c404b8dc613aa022c015068a182402594650dc61e1400a834500965194371860902a613f400a8345009651943718609029a1624022404b8c1200546408344808b29cc2b084eb00dd00de5f285610eae426c9ca923325bd00760028b6516b62d7c5b08b63130a207c661931f17ba4fb4607835c80272f340028b0117a6219c00e947700262ed401b905e807b032442185bf05ca31e201bd03f0c9a4464a9785c0803b0014ba5905e8027001459b88670e8a2f4c19880130c9a417a009c8670b8603246f086b8801b00144408518800b00f4006801d0026336402f8045177200140429048800b00f4022800d003a004c8e18b9f006e012c0028be52ff5012e022800d003a004c66c91c3191248fc1394005808a00f4006801d0026336402f8bb9076e206c3c88bb7000a012c84885bf0eca45c44c9808b2599012e006801d0026336402f803d008a2ee42e180ef00de13dc8244045801a007400983b710364a740ab403d801a00748e18037000a05dc380803d04a601543b2806b008a01d45d18269140e373a022c04b001a00748e1803725d600dc01e82530e0201543b2801d001a470c035804b008a1eec4268a070bce09a2035c00d003a0edc4078ec710cd01560068dbf0039012e006801d076e01ac40d8037007a094c380876500960304718800d003a470c0388af3143a1eec3a1800500be015403a800f011a5dda038c03d04a61c04009801d001a394c6678764807b003400e801323860edc01e8d5d19b2206c03880ed2396593c027827f0872127a038c01d15ca5e0c7464055802600744e280851d19012e0069287003900f6006801d238600dc3f7800d003a01ac8e18037072e179ca344013801a007466c804b00aa004c01e801d001a0014035805f00e228d45be809510e60304b9383970e5e1d6458596311702003cbcb87bb05e602365038a050f4e381c118808c812b0154642801c80d7003466c801c80ab3db401ec00d238600760028055067e00f40388ef7001a21f400e8d0729f9015600e800d000a05dc02a8095007a007403597c91ed901ae01e805f00e2034c02ac03d003a00340028177002a478c02a805f202a01c45928b0b071e012c4c48c0480ab0074035800c807b00f400e800d000a05dc091805500be02fc12c806b8b9211f202ac03d001a1d2400e803d000a05dc091883304b21d7450b403d803a003400281770eb2465c01e887305a6096201ec967003b007400a80c12c62001401e806b013a0154b5e9225003a001400a80c101760034961805f008a05dc95587e9140a31fa01ec01d002a0304b18803d0342027201ec01d2c62003402a8f1f01e200f41e195f280ab007400a80c1001a1a64b18800500a902ee00e80050cca5af202ace5305a62ad200ec0bb003a003432e81032ad640e402a410381760074006865d07863334025405580aa0074069c00529f9007605d8699003a0304007800d000a05dc06994d900be39ec960929681a7001405d8699003a0304007800d02ee57cc1398c9b1a8a1584b6084fb2ad6034c02f8e7b252d034e98d800c803b003476a801d17b22edc55f805e81770154407806b16fa2e7c0ce809d813a211c006800502ee536472982590ebe51a204ec00502ee11a4b0f8b29001a2bccaf98391193603e41c1892701964c6c02f406b9dee0304006887d000a05dc40c8feb07823e5202ac071067e017c00688790af900de006800502ee00dc5b3807100be0cfc9618b73001e600c02a80c12f2a01ac591809d16de1eec12c90132fc205d204ec00502ee01ac01b8b6700e20cfc02f8055001a0256b8f825880d7003401b8b6700e2336402f4055806e2d9c038833f1eda40e4006404b80be01c47824037801a012c76a8b7116e62f6401b404b9462003402280c100962dac02a83b719b22dcc40d805f0e5e01ac5b78e450f7655ac5848075109a281c5028e0704621e9c042800f011b187c4ba8cfb008a00140bb87a904c2217c65a89610bfa0f4c8318a0e810b00341db8f9101de206c958967d01e101d600686650cd21bc4007406b801a030402a804b19b2017c5b988e120990156025800d1646015443c806b103600140bb8ab104ad01ae00281771646003402a887900be032c502892707165dc202ac00502ee2c8c025800d10320f0412b404b801a01140028177067e470c185928916462bb42348391138501160028177101e20c44158118801b003403a800502ee01140428258808b011402580550e0258c43af93f31c5e01aa042c04b00aa1c04b18800d02060482022c0550e02021402286ef008a0214046804b027501160028177009601543809631001e20c4006804500ea017c80a8071096213fc8eb8b2516a627e44ff838d144e384445190bd04e1023643591de810b00140bb804b00aa1c04b18800f10620034944804500ea030409d82590cd2004c7c787bb140e281471789291c22381c49890630e5e077c386890f0e16600cc008dc52fea141c65884b680ab012c02290f90096003402a8085002a003c04687591fe65d4c0eb805f0faa)) (q (ReplayFast.packedGroup 6 0x2a22190c73d1c450c361d993b8861701b462d43078dc62a42182c6df26ad0c061c68db685ef00a455042f586821d1a120c08f04810bce40597de844f1b7411342d58ab2135a169c3b326cd0b2623a8eba85831b744a842b18dba0ac204dc2af01350a264d3811482b70d1c0ad425b8592096a0fec6db03f90a0eb22811484ff4614094427b9faa042213bd5f1020509ce3bf80ba84e357bc078426b9ba2046a134c5b310f50976a3b886684af410c08d4251aa4a21ea127cfb110cd09367dc812a848f2f7c078423597c2038a115cfd3025508a684f83a500e9084e30b800e841f045409480bf0b6e040a02fd66500bd082e8e480e3001745e40058a04800b00144d44201800a268a0f7c0051bcd077e0028ac883af001437f41d1800a0eba0e6c00503a106f6002857680a3001402841b5800a3a3a0d7c0052b3906b600291e4834b001497b41a3800a27020d0c00509650676002919a832700148694183800a53a20c0c00513cd05f600295a682ef0014a2e4175800a4f320abc005293505460029446828f0014abe413b800a529a09bc00527c504be00283cc825b0014440412b800a2c62094c005174904960028a50824700145b04121800a221208dc0051785046600283ca822f00141e44115800a2f22088c00510fd04260028bce820f00144434103800a2dd2078c005170d038e0028b3281a7001457e40c1800a1d9a05fc005177502f60028760817700145d840a7800a1da204fc00517b50276109955e812b2b6c3c2408d858e34e2045c0050da500de01b923e80eb5d5c5ab4063800a4c7c61e8b60808b00147bd4021800a226a00ac0211c8200549f34021800a022c010800f10464b4402287d5013e523c240808d00c62ecc5f68bbd0f662f3c3fe809500ea0d0472783f3028a0a9c03784f30dfa08846908b1a80eb0014010800f1046022c0318bb3179e027400280950042003c4118bcf166a0e4c04592d1008a1f5404f8bbd17da1ce4a478481011a1f743d987fd102227a4633870b0a0601d426f4095800a00840078823012a027c02292d1291e2f3c5bb80a72d2a17945f140a7800a00840078823166a0ff496880450fba022c00f87d504a22ef45e78bed0e72523c3d987fd16c6447c6908ecd03aa2c6c0ff85032b16041495c409d89ea2ddc2ef8e7c812b00140458021001e208c04f804525a2523c240808d00c62ecc3ea8bbd179e2fb439c87b30ffa10949198b6309e614d44da81d481170084007882325a2011404f948f0902018c5d99529012a3ca41fa808b2e2e21940d88e71018e12d46f440958042027c9688045291e03d4002802125a201143ed809f001e208c3ea948f090202340318bb31902451478e83fd177a2f3c5f687390dfa07fc10d8c1a811b1b9437180f507d501d63c0807507ed01c6a94838680c7018c00286e90042003c41192d1008a1f545de8bcf17da1ce404f87b30a063a5c63389e9013a025404680050042003c41192d1008a1f545de8bcf17da1ce437487b30a0601c204ec0050042003c41192d1008a1f545de8bcf17da1ce404f834129662cd204ac02125a2027c022948f0902123ca3983f4811b0e641c98b63084a2cd2045c021013e54a49688045291e02169e382af253d01d60d292b880e34ef474b406380424b4402297170b99011601092d1013e018c02286e307561e1a022c04500c6008404f92d12a5231acb444045800a018c010800f104601145e7809f25a201ac37180bd0d265a2434082ad0f120a0ca1c406b87aa1e1a031c0050042003c41192d1013e01ac4348451179e11e45b183991002018c5d986dd177a1ccc73989e1183e3aa2035c02125a221a40108785013e1e1c15692d109024fc400b40638042027c96886d70f0e1e141568c61002e1604a30405f81ba031a02ad3432735012e0028ac3124a4e82022c0211f4e027a010c015068a00840259465055e1b943c38021002a0d1402594652a52054c0a680450dca5844519806f002e5f047d6404b804201143be4021802a0d1402a853f19b6012c30a881f10ce530497d802080ab00541a2952900aa277c1fa83f92c660a9c631820b035e06ac30b95f9018d0156002805f002a0d1402a881f010a01c400a834500be3e9c00a834500be015440f80850d5601d403180052f72534c00a881f166e2d9443383fd2a5217bc400806b00de05fc06380f9035a005c15683fb08a20f7c493892d1ab627b41a994a503fe054438f8a9e80d70014bdc8015103e2cdc5b288672a5217bc40082a7220e0b5416b878708a2510405386dd0dae04dc5df8bb5184605444d08e0f050e0a2406483cb024a031a031c01500aa207c59b8345010a01d443383fd2a522004227806300d6441c5da80c908a20544063881101f2278460f9646810b00540714075802a015440f886700ea038ca9d4075800a005402a881f00be0d142128071885a48cc21785370b4e43fca334055800a2f3c03a8b630732005403a805f068a01c42169233085e14dc2d3805480eb017c00a8345084e4c2c29b8e2700ab0154a33407196c62cd41fe805f002a0d14a9482b500e23e9c03a8015068a54a406380f907be38444a58497022a599457f4075800a2f3c00a83452a52200435c83551236356c60f89490702591c24a8497045a03e412e81b302222c6c57f812d025609ec4c780c680e3) (q (ReplayFast.packedGroup 6 0x49471989b7137222844cd88a30a4601142f38025008e303c45488ab01c607bc41f8621157a1a9422e86671159017e5f284f523922f9491f8561080650a40bc821b00bd028e1b88375044204ba00cc07710ce0084084834709da02ec36a80190eb6365414b82b301463b4c3ad8d950daa1bdc6ec886f052e07ac776880d108635ec68e41eb8a5a13e2051c75b0daa1bdc14b81030146210c7768da30ac20cfc03797bb22d9028e094930709ee129a00cc347025601dc43380210212045407184ed01761b5408d8089105a04a4081808b17b2048c1b3887b0906210c983843309ee1bf405181eb003e00643ef872d0b0215ec2b140198b420fac00c4483a18a022432b86551072392419f8bf109ea5eec1fd8a6b07ee39ac0ac81a910d10d9e18b845307fe401c8b7894d0ede31da1a3c4ed01761b5401084830212472426086fd06ce0d1c04544c98ab60fea260c4f50115120e2768df3017501de045807702a10a4e065929a818b179c06940778526123427680bb0236209c2608129018a10ac421861908823bb41e4815b022a2a2c3348793090657445038e070992087c0818bf10b32179c6b180d3036603841df8076899302fc08a811b283a04aa241c1290cd20ae40718125052e040c0ef8599109a358c503891f1c22062c2f384431be605a44f840c5818a0a4c27680bb0906210a062c87b09da02ec08d84c11dda110407180c5017e0a5c03e812a852f1b543ad89d0818b04a41e486691dda0ae430c8827024a1b243e281150f26378c502893112ea26ec06289770eea11a414b42938992034c010810909da02ec423811b052613fe09090c4852713f407181230252049443d83ff09e2186477683c9057219a41498793022913c642384f089fb03b41a344f1824220ea277c3fd082a210c08444c1808a12cc078832f09da02ec0de833101c603b4406882f0b890f0e3ca84c0868758ac1a1421782f2006c10b83c500dd0e8e1e183a3002d13b6374843e89c7138c2e144dd87921374271c4e509c61702272c3e729c2003a271d0a31d9e55541f144dd8792170a26bc6e10dbe038226ac0e303de2982266c6e12a5513260858044836f06ec0db8aa4852f201c2fc83dc818b1dec2fd82970b56031225cc9751262389409c8a52896b17d4949429388b2209c1498a052e750a4e199893112ea0f5ca468293052e16ac50744b3825212c62ec810286234d841888b16894f1764078443f823604543c780ba867710d4590843f166a124c5818b3101c61d4ca4e89ed114649ec58f84b1094e0cec00f84490f42053c612873f165512c69ec843f894e112419d86df087e2ca443692071da5129e598833b087e2ca422487e10faa1f7c3438b2f094e4dc4436886523ea4ae2253c4d309b239ac9e74493867611242588b3109b2134c25384931cd62caa258c4490676129c3f08db0894f2cc422484b10066129a258c4490a220cea253c49316550cee598849316562c8c19d93d9086a112421f8b2909262cac253875b10da1b548fb883d1dd226aa253c493165610fc59484a710da20f468a8d132fca368c16b81d6894f11242498b2b0daa022459a92a10faa053c3c38a6b094e0fb42ac81d6894f160417d8c26867710fc594844901c617ac57386810676014a24dc681006a31841f8801689271ba49e7843f1652112494887d510da546a224c2f10891123e2f284ec85e32cc41788b2b01c610d4590848f17de278460f84931c562c7a249d70316620bc4954448f886a07ba23ec6c900464ec2227c6c90f8e32ca178c2f1166a4a8423e8b1f05e22cd400a844f087e2ca4071843516422cc411a86e9165a2894044876b03de2fe44f189e912fa33ec4ba8c670f523c8c2448b250b4a189451592750f4e0ff43e6885f0d0225a44ab93d7091e21a4a478071098e222c1bb85bd0bbe13ba247d7bb1caa1f6c5ff830689131a04240c5cd1caa446426c958f25b111f621a8b3105e22cd451280e3046a264459042f1887e2cc45968b2905e22cbc044886d23ee2c7c41880e3086a345459285a503de4352178c86d107a369cbf282d705e111ae31285a51be9113e81587b3087e2ca436b878515b61a12225c465184510d621a8449965210fe80080e2886b295c59a8043254110be3c88200882316948c98a2a872b0e641ca812a880f0cccbaa431f8aa21fea072c0e5063d0dee288837a80d73e9c035433f8fbe0cfa019cd850065100e2f7865e803717bc00d41598bde05621fdc5ef0a890fb62f7854087d717bc2a3400f8c2a003a1f3c60d001d0f8e308800e87c3519400743db8c0a003a1eac641001d0f4e322800e879b192400743cb8c12003a0a6c14d001d054e0a9800e8793190c00743c78a66003a1e2c647001d0f0e346800e878319f400743bd8cf2003a1ddc677001d0ede31f800e875f18f400743ad8c76003a1d5c639001d0e9629e800e87471a24007439b8a7e003a1cbc537001d0e3e41980151ebd0e364198015106d0e1e41980151b650e0e014889e8023117c008427d872609f2119c46f04650dfe91b851886fb20143d7437b8dc611221bbc6252d210dae5fd94a2834f20a40d343619f82168a1afd4ad02110d66b4280ba849f093c72c434788821c9a1a2cadd02110cfe049850e867b009c55442818aa60a0204cd7910131077641481dc86771f7475c432b8052) (ReplayFast.packedGroup 6 0x1c43eb8cb9002e070c0828153036101c661286dd1f4e1e141d2839b072e32e400b930b00e101ae3378669022a1ecc54587bb109609d405f86dd0f0a1e1c1d2839b072e0a44108900f10f601ac65c952911750846092820b8c6218bc6234201822a040c094859902120054092820b044e1864316862f0c3e03c46238115020604a42cc8109002a09cc5028a0901963a2443d820104221ecc54587bb04ea02fc0c386dd184a0ef400b42118f421fec00280bb061244642e085c309ee03ac070806f2616084213ac7c313a909ce03c8eff13aa2132113c20b0d4a358c4cb87c30f8232fc3d48eff0ee5082e1c786311331057e08881290212005408181150366089c20e838f02d6057c4f98cbf125e254c6b0887b0d3e06b410588510f662a2c05f84510dba12fc3c2930b0a4a17fc1cb42278252042408a812502161234113866f0f4e1ea42214227822204a408181150366042400a810b091a1a8c3c8811b041602fc1138837035a27cc3e187c1197e3bfc45c422787fa102c25f84c510f632e4289822704ea07d2105c0150f7606b442683fd1412131474483090b6d080608a81030e5e1cec0d280bf0daa022c9bd952b1be6082c43d41ab8dba1f5c1de4093879a0e4c04984292555024e1c98179012606ac03783cd01d60dc20d5c3cd0726024c27b82770b82179496c8b288127077c1c9849301260ff40bc81ef07160c9c10f827705b209cc1008211054e177c138842917e203842f281ab039e2ca20d5c4c509760bf424581ab265e0442139c39329161e4459a85df085209c2049c09304e60f341c981ef291609dc5748ea5252110ce61d938e8127024c0ef839309262cdc219875b220110ce1e680930726077c2498b3702f24dec6ca80e122020a5c1b8c277266a2ba2172d37b1b2a03fa152c42b02930f24421409387260b941c581ef03be0e4c1e68429166a05e40e782a52916052461d837101250a962498b3725b20c9c219414982f207bc0e787a1254209cc40b91190b8601b407082a5029110ce30c92d91b5e3e3458f8451084e12ea049c17903de073c0ef839309262cdc1e68429166a0e2c049861925b236bc1648b1e81270f340ef839309262cdc2148b3502f207bc0e7948b002a0e2c049806d102e0b5a049c2db01262894037859f05720b2435a9289163e19941dd846922f236bc3158629140a1f3449889051ac20f5c5fe84b485cb0b945944429872607bc13b85e51d4a2ca2203c2970eb63bb44ec44018b3212842db43cd84e2177c13b41799b2605e407142b1802e4c54158418583920f3406ec14d2c66061406e839b001d0fae3f08d8486e301a41b843c38eb6144c0fa43bd874a1e121d4c06f029a0f8a1c8c75b06da4e24121966086eb00941d283bd07cd052635a859f0af205243c4437181d64cd21b3c42708524cea1abc51b0e210d1e337866d1092212c3fd82c5245e1ab4072430f872e0f9a172c5e504ed0b5e3d0827285671cf439c812a84ab0f2409b422b869a0ea411541eb978202dc5a341b791160f0a0a8c3af07cd03fe1f083e280ef1b7c28884de804b0eb41db806e800b0094002401982a60f041f14005887e0014071833103de03fc04481810246046c433882700ee03c400c81250dd2054408483af09de0454545921b0f2a1e4c70a8a07123e431c80e81b682a3038c1988123104e04943cf879d02fa27941818a7d123e431c01780d714d9001607f8005003205440bbc3af193d03fe002807701e2006434c811b024a16940108109004a048c21f811523ee5c0c43381812436281c4bf80ff01c6327c1a084310c323bac32886a70446537461c80c92f9616f415184e10dfa1b6465540ffa436283445185a5105a28144388a071c22247c3c98795066205dc71083df12ee387c80e833d078620fc1ab888b11c60bdc12a80ff01f6503a0ebc5e101a505e61c880d2800b00940de887b192601dc0788019023604940918453000a038c0f783ff087e008408a86e902121e543c9817910ce2a2c90d8e15140e247c86390a9036f00bc53641798dd221ec07183ff08a603c409280890b4a05e405f86c92e3651242038c0b1236035c11d887700c105e6436883d2fca0b5c03686d5052e075c76984f8825f0eec0974005800a10fa097c13507c5001643d812308a606f4649807701e2006434c811b0042045408487950f26450c433921b140e28145068e11218e24c4451812f27fa02fc00283af0776210c86083e2825f21ec0918453037a04940958395062e4c0c71c8a772412126420087cd11c6222c07d965c818b47246f94077887e006401081090c9a170427b9273087e009401081090032193408d8d1510ce04540c0921b140e247c0918e110b8213dc50688a3140a24c441387930f2a1ba407181ef1c4246b4064884301c604941fe9307092e12540ab835b062e057c3fb40258032008452b81088033040c00c80bf022a1cec27680bb00ee219c010810902361e543c9808b004a273c7038e330a0604940948bd902461f2422781b70f6a1b246fd812b018a13d40bc402597b2048c08d80bf022a1ed40948809041e04ac01280c5808a170417295ff1dd900965ec8123061e04a43da880902561cec044812509c213d401285030a0e29c409780c482f30114097c5d3181e47ac07c80e327ae3edc43d4025825604a42cc873b0246)))) (q (q (ReplayFast.packedGroup 6 0x133c1f640bd8b820324026814b0232069442183fd02fe495494084fb25e23ba439580bd0516245c1988ddc86cb052c023864d06ca46b406485c109ee30cc1fe817f260e25cc9448c9320ba4ed438a872f28621ae44f08b37197e306447980350cca30321b2c14b008e19340d291ad01924f3c42183fd20210bb60a582c38c9a46b41dd917307c5052e1d3912b0caa48fc0a541b3975211645a0414b808a450c1d3814b225619541de414b808a0e9c2188c9320ba44ac32a82c307fa0bb41d281a5029617042ae9351079a30643328a0d0d6a228c0d984971801052e1d391ad06ca052a04cc2a3114a026400d430986120d421d3c8431dda1954220842f087a0e9c210443d90863a7c3268120885f210c220864d05da10a661785e526651086421864d0089105e5a08d2f1cf10f36a2c8e9917aa436442643cb8aba0d821e0c0d30bce04a2161d12b086213dc3f582c30b8d0bb600282ed0c9a210c89583bd9f0611b2176c0051d3e0bb40908045247e3bb432a83a797ca45c427d84d32ac236c2176c441000a210c176846d22550e96031939507250e5603a812287270e549f6812283730ff49838495092e15240dc8a5c871320a43348e8a852f01ac14b84f71dda50021bcc5e516e10dd637b86fd0e5e07fc4a74371815e036a1abc66b116102460488936863301bc7768c4b0b850c2667683c906120c64668842b233e2144332847f07cd0c66676814886130f2427842fd874a0f9a173d1c91392039a172c80b0dca1b8c20b42df872e1e2a16bc2211b6a2b7a0d4c00f07ce06a475142b1873610f2157c6e11d290a1e4bf890f2d2616f20bcc5a520c64112049c80b0dc60f841fc40478126011c0bc812914ae07ba13bc1ab072e4b3400783e703520ac20bcc093008e09dc078817903de0aa40024277812612c20e1c2a709d632e41e594b0828b0e9465c406b8daa39da023c0930212045416b804700d607bc0498109022a05e40ef842f0dae090c10884792d12128c434948f03860414694814500de09dc143853524ca03d2143c6d726d509de2ac84f3190203d2121c2ad1d6501ae023809300d602ec12181df07d6014c0bc4243812601ac05d810901c621ec06589b10816011c04480150206045409281ef017e1cec00287a70f521e4436b8243050e1ecc3c3829104ee4962143c87b019626c420583311e460a1c92c8d4b2b0a0b9c1bc8467120e340c458428790f6102c0448277926a27fc65a804302510976791823d0d96224211ecf230e1a1c2c11e8a8484871cec09e8139027e20fc42f8a991e46224436585050e1501ae04981090f420452023c093021204540bc81df04ba01ac02387b315161eec05f824305ad09c6612843284871b743ad8785135a52ac143807b852e4b62023c06b04ba024c0848015020604540bc81df03de0e2c03d8619008e1cbc39d81a5017e0a1c138862504ee090c427427783be024c08480e3140a032c43d83bb04ed090e084862508d2090c43d42878b860a5c21042778daa0b94b9883e6808f01ec03580930212040c08a82770f5218640bc81ef04ba024c08480e303be0e2c0238a05019621ec00286d701ba189407891192a55011e30c817903de073c0498109002a077c1c58079109a213c7a5866508e221ec023858f0d69011e33282af0d3204940858253091a0a1c02342af8c3218cc31480f122324f5c07f42878c56090a023ca65128220fc3fd88a91162273c023867112c6148c2dc863684ef024c0ba423980f221342b5884e80f701ac04981090206045403d82d7012604543fa8093022a097413b85950b22042400a80e3066204940bc81df050e21343c881ad140e281408d841b083a381c4ba823910be016c791906312de258478a42878126045412e82770b2a1644071810902f2005409281df0ce60a1c11c82af06ae26c46338cfb14121ea47538079074e213a157c379047a3e3445887a9083a20fa11cc0bf0eb608e2143c093000909de04980e302124fe443d817903de077c1c5824381ba001203dc09301c6042412e817903de01ac00a8103022a077c1c5807b0e5e1cec0d282390009085610a8243050d08e605f810927f221ec612823904e70854121898e8473057c05f4227800e05020afcc3b2f62598203dd3f910f6073c092810b04a6123400287a101760374108807b02be28145048cfb1d12461c41b415f80f22134339867102bd01ee00287a101761b5c9fc887b0f221ea43d38331024a12342288cb9109e3e342b28a07140a282420e8e111c0e25d4744883f10be016c3fd88d312de299416f807b0712133c15782270f0a1f5c05f823920c62584448852b01661802113d2bb01520402108c327084e0a9cb5a40dd8dae073c1008cb901ba109cb3f40dd839e0094105839726160374037420baade005c1e083e684030e94ac7837482bf1ea43d380811162246441f8319083a30743fd406b84ba024c084801502060454071833102f207bc0ef838b0252057c10086650cd219bc336806b041622c42378079140e28147088e07019621ec00281b1017e1cec11e8f3d0711082e049810902520454092820b03de024c071810904ba04a40ef8179091a0e2c0af82010cd201ac332811502061664092825304221cec05f93f910f606c400242118f4e1ea441f841d071e3e344fd89f31d1232fc1a341b1984a) (ReplayFast.packedGroup 6 0x4f6c89040db8156052c03e833b002608a406d81390faa076a09cc6d7255e3bb40e240db8296004c055807d01b60cec044813916de2dcc5b888ed25ea27a46338c491c6619540ad8503008a51848f583fb15c504e62f2813881b701f40a580db015504e603e814b002608a40558139027a076e19d81c503220304bea41c58dae210c1fe930709ee171c064837483231b5c0448eed0caa0a9cac7968f099e13d41f6413d8026052c055822900fa04e45cf833b16d62e8c3a8881113d2319c5d095810f2a1e4c719850506d64f5c5d18a3d0dd2094c6248eed043e2fc4054823b0d5d04e636a8e4901b613d45f887d500d642ca06dce4909ea1704035848280fb01f45a8807d00265dca03ec14b002608a405586e90b620d440908da7218a324c09c8459027a0ccc1ff807d02ae0c245038a05141a247c49888a31b720d5403285e9291a0f5c55e81db041a02b447888cf01b5055e20b8ba31aea2daa09ec14b0026427a09ccb41168e2d2459d87b70ea20e241e4883a821b20c409e9714815704340c880bf029602ac19d8123038a21ec0098129017602242d88047022a00141a58139124e375407c85d32fa2145209cc87b08a61b041ff8333106204946ad893112ee1e941a98157040604e20c8c14b008e04340a580ab0676048c0e2887b07fe0ccc044883108a600143ea86dd0696064489b891a83230ccc1aa80c9049104e609c813f08a60ffc2d585f70bea283c0c88597231a267c7cc410d838a052c055833b0112004c2d88229047e04345ac8b9d16862eac19983ff013e204435c89e313c227b460f88a316b22d0c6ad8db90666290424e820900ca02bc1be420987fe0ccc4188d5b1262418c4bb8db906aa52341eb85ad0272076c2f48893119a58f20f8c33312c2283c484840910bd06ee2f28b3a821b004c03a81c502964a2411f8013045202ac19d80890b6204343b5809f1022278c4f089ed1aa6356c4988c1f1146360410481bb03e209bc3ff85ad0b56098c12841f18ffa1b043628b451f2651c41ff810b157a07c2137c08912ee20c412841bba15e2d045cf9323174644841ff8db908b61b041eb92f3047623544b08908821b07140a59289047e004c11480ab067602242d88ed1021a09bc14a89e31ab632940dd4295902217943998b6e8377356c04485ab0b5a16c44f688a3052a0ffc6dc83550406224c4668dbb03761f3a14ad457168d09be7688c9312ee278c04f8810821b324c51e8b4117422e7c99183ff0e661ae476688110406278c4f089ed126225dc70f8c1f114652342d6888b2a2236ec09c88c7021a58f2131c3ff1b721ae410189611116242446395850bd2239a11fc23f02960714055834b0dba20341378d7b04931714afb85c2847f052c00981c5015651d438082290676022412485ad0b5608fc2f28b730f1e09aa11fcba3047e2fba124d289192608a412485e516e62fbc4f189770d8609aa124cba117464a945f7423f93c6356c65289e1183e2d5c5a08ba122422e8c53f83ff052a00bc53341f1a91a04fc0c841c780d2098a0e2c0ab038a3ed40e382c303e208fc6a084d30d26598211fd1eb0b9a5c5c5ff41f1a18a3ed42e090a51e9a3bb441c83072f76098a0e3cc570faa54a4630836d060a029c12281c7089907160e28004838f014c3f08245060a133452f952a838b004c0558045085243147da81f11dda195c32a8839054e098c14597bb060e42920bfc851109a11443d986a8825f05b41a940ab80260d440e2814b074a05fc023814b002604a42d88669024621ec22c80e307fe20a47c7812f047e281c5028a0d09b6384425c88a301560dc485e824882ff16c40a58013038a0e94114817f038e20a4944905d1f1e281c5028a0d123e384469f893111460e542f4881104a217940c9873116462db4129820907fe5234b10835511ce3cdc8c5831a82ff08a44148669147a587c5ab8b9d16822ca40bf836507fe20444f189e113da24c465f88a307b2588424b813f0bee0b8c45e8fec874b07141e485c30b8245c427241c796ae2d040e38365973a1d2c5b542ed84062582168c5cd0ba2144426696648587004c02241c5802613fa0d9c397261105fe0d98b56825f048c26a9553123503ae3718ac0817b1cbc6ca8310801f171c8b8800e8027193468980bd02961934009812310ce038c002817f10f6170c2e080eb1086111477482d10516446436b8787099e1e2c3d983ed025e4252009c0bd0c9a052c2e185c101d6004c421817f1dd21114168828b22321b5c3c584cf07da167c1dd86b5038a0f8a145d17124861e2a009c64d0b8603240a5804700264a241458b3716ca2de45e68b4f0ea23b5a145c0bd0c9a004c82e814b0b82170c06480470516276427b872f1d32324c7c78c190cca00d42cf96990ba10a2e9448047034a4f3ca2c88110d7227841ff969d197e486c5ae40138c9a02f42e085c30216052c02388331892004c0d2881113c232fc145882911e619941618c1908be3002161c4d70b9a134ca95428b877606e68ba83e682ff19347da81f0817b19340a580bd0302219c8d682c30b8205fc88c84f7000a210c36b828b063105fe2e088290192052c071811501a6048c092804710860ff40bf8c7b09aa49540ee8d371ab613ec4a481b91dd102f632682ed06ca46b42e080bd10861b5c88c84f702fe01bc145c2d10f16)) (q (ReplayFast.packedGroup 6 0xccc1ff82e91b7101961dd85cc80c3004c03280750246219c08a807d0dae01ac05f87bb012a052c43d84591cf2281c502891f12620264071833307fe0f5c148878b2956018204cc06b00ea045443380bf0f76048c04a887b1cf228144988a0712fe116403e801300ca5cbc060814b01e2026411085a521621384a5580ab1086186477585bd0142068a055c6d70f160a4443d83fd037a0f5a04ac07500260194091886700fa01ac08a80bf0f761b5c04a88290156038c07580db140e060442740eba3ee3bac3538f6f2b1d036e48f884309de4c1c03080db0345018685881ff00c102ae1a08431193e057442d406b80ca01f40098075022a219c091806b2e5e1d6c095831702765cbc3ad812b02961b5c05594ab03221e2c148887b07fa45ba055d0b12406269409c8eeb108501ae0099607015652ac0c0806a81571b5c3c5958f1dd637cc1f2884280d7025436b90b10dee01ac8728a6b099e1e1c38d80ab0ca20bfc1f640aba16201ac071812302560e8418b81ff09de357c1978df280fb01d40c080750176004c078819d034a045443381030246049403280eb017e1eec03e80e302a20ebc1dd83e3026a4254055887a82a31b043dd88290b4a213c503892912fe381c4878c870e6a0cdc1a7820703c616f203ec075017603ac05f86c1022a219c3dd801301e2019403e814b109e281c04c85a5037a243a03ec341086205dc64f807d1dd60a9c88a885b0dc654fc14740eb80ea004c433812300ca05440a5887b01d6038c0d1803507fe0ccc36e8433033e1f64aed40eb80ca004c0d18191225603ac33f87d70a6216747b441918dba20f442186a702862032075c0eb0fb210ca075c6dd01d651320a8c0650026068c01a8270827b20a465f8c1f1a6e460c0ee85bb1c4104863d982b080eb004c03a8a4681b71b5ca5584f30f0a55bc8ca8c812cca30ec62140bd9db61d6c0af4099875e02641cb927280eb004c1ae845f00ea019400980db024204f45038d3f034639cc397903b017a057c612972e827b39e44278829012a1422090c6d70f661eec3c28787295642c416781ed1dd6210c09081390bbe2dba09ccdf300d60d8c1124121970237cc035836307ca53f206dc06501b604f44f08cbf1cf2213c42a88290a1219941d7809907c60e5c1cd809b07c24c1ca9490831f4d036e03a801300ca04e48d9813d13c232fc09089e1197e036c0ee8099072e0ebc0a89273008d05464f08cbf0296287c4f688a31a75052e4158508827b069473941218f821f0c45688f50f761ecc34c812107322fbc2ef89e313c22cec5b78c1f10560ce454d85a5021904861cc87bb0f662fbc4f688a30bbe2dbc36e812082732d9c0d283991ce6278c4f089ed197e307c4518139167a20ac19c91d30bd600ea09cc7bb17021b743d98121a55e3bac830410d870225dc24897d304a6029a04ac6d704020ebc04a820b072e4c1a06dc1dd01570ebc0d9809880cb004c12b801300ca0afa04ac3af108501960328095021a0014055872f062240ec3a886d516a22cec2568a07123e1be40ff82211b722c8a04ac013021a001452381a50f6e036c04a410d802630fc08a406580ca001204cc3bb02a10196009825700260194523407d90863bac329809880cb01f40328075104e1edc086831120761d445a88df303de0cbca94851108be5dd4b80410d815601d206dc5df01b501f600980751e1e177cbad406580ea004c03e8065148e02ae3db80ab01b7276c5a840ab8bbe1edc009809593b62d4a03ec07500fa177c999407d80263c3a03ac013187d019618893fd2075004e05580650dae01d4406814b002601f404a834b008a036c32a874d007e5994a3f40db8026052c03a80ab00ca01f4022834b0dae203404a88430b863ba40708319007e2b6c9d240958dae1f543c38df303f20d2c0228d7b0b86014c1508eec80fb1b5c02a952b09ea4dec18380c10b4206440fd88430a6a4c1a02ac6d704861f546308fa700a901d600980ab00ca04846d34065800a004c032807480e72d145a394051609019606d814b00fa0cec0098229015604f436b8065021a01cc1b4881113c6356c40681bb07fe2fd427a84f7007e338404a4073815604f403e80db02960cec00982290272076c1ff8df3069601cc4f18811008a101c18840738dae356c4988bf509ee01ca0edc0db037601920e2c581273504e61978c56821b19ec0324073811220c43ea814f0f0e0fb4148858300e60f5a032c07d01b6052c19d8089002608a451e961f215e2d045b58ba307fe1d4440886b913c627a44f089ed1ab624c46338c1f11460d4c0868139173e418c991912100ca12dc05787bd06fa08f209cc0ab002601f45d18089215e052c06d961f067608a43748701027104f606d814b00fa0cec0448013045216c409e81c503b60da440889e31ab632940dd85e516de2dc436484530411076e0a5801300fa036c09e867b038b324c19d8089045228f4b0f8b4116d62e7c13f8ba107fe204436489e313d227844f689771ab624c48318c67183e228c2d68db9021a113c23e88b1111a0764890413d827a02ac06d814b00fa0cec0098229038a179459d83ff008a101c9b08d491f09071633d813d80262dac5d180db00262d040a5961f01561c04649807d067608a437487511022278c4f089ed1ab624c460f88a31b7204e65a083ff2646) (q (ReplayFast.packedGroup 6 0x5422f8d8f109e34dc0cc88b4847b117c17c41b983c603fe1dd83ab037101c65d78029040203fc11e8015174629347b887ad0f560694408833113c6278406680cb197e307c3e68b491dfe09f403888990f6619b4745423d840200a407f82258026542a07fc1e3075608241dd8065034a144440889e301961e5c5a48bc101fe181c0fd4029975e2f3401481a51021085e5af92ed13c9082e0008b50805308241008139034a00544f18cfb0f5a3a9c4f08c1f197e032c6ad8d5300521e5c5a48bc104fa149c01a80150f56309441f8017187622c42e685d10ce21444bc7929e8413004c5e5417182de05c41ad420180264aaa0f6d18303ba22620f1c01302b605d20edc0151e41074600a85a501b506de2db84c282b7004c0ad8f0482ef010c9e9415d802a2fa20add1b300ee1e8461f41499bb64cba06bc015083a18d406b90cc819f00543e8961c819b005420e8cff02de1ae203ec6c100ce149c2e74077802645fa030c3bb0ba100f61cd8076802b0054009c01314ae05740db814902ee00f4094886700fa19a403083c924e501f60ae81b70292004c0bb803d019e34d403e81d1019a056a0dbc76301150646066880c82ef00f40024149992a004a03ec03d000a05dc009807d0e0e4e540a4407d807a03c403e84b282ef01f40aec03d000a057401e808a82bb298c009403d807a004c52b8bd90ec503a61da81c901d204ca0adc6dd1ce90526009843b0766198c7c1880d026f03dc52d403d807a01f482b40759e4616b40db403d80ea064401e84fd029102a66078762807b01f43b1803d079201d4054807d04aa138a054c3c90026076c4218cd109ee0e5c872403d80fa1d8c0bb803d008e04dc0ad807d062202a41c4415b808e20a40c8807d1a5e2ca45fd81e720523a2c5a089e90cca319c168836a807b01d40ed807d008e00f40ae8a071a7e056c5fb403d808e00f40adc07503b601f400980a907120a5c81d40a98f6e09aa01ec0130856011c03a81db10520644085807d147a2e846978b2916d60cc43a888111dca3a2c01e8c490b8a278c4f489e10cca19cc0ad84f51c3e319c60f82d1015200ac5cf86cd0479076e00982970e0d067e4568961132905fe0ff8d2482ef01f409c414980fa1d8a03ac07d00ea04e633d8ba280eb01d403e947480eb01d403e842880eb064403a807d0ec6004c21d93fb0e0e4e54066c0a701e501d603a8191021601f4023928917de278c4f08cbf183e04e40a489790cd213742ed80cc829304dc03e8075242201f403a804717de0644085928913c6278465f8c1f027204dc0a4825302ee20acb62417797de278c4f08c1f197e24c4695807923a622c445688db11ea076cb62414993c232fc67685db2d7d04e67488b4123a611a401d8f4a826f04e40c840758322004c03a81372b5630fa09bc075026e01f45d1801308560644023964d16622f0403e8149175e2e8c0d2866906621b0c4138a4d02162044ae289e313c21f2c70f8977197e307c2d68eff0056080c5f5413780fa004c0f68075032201f45d180130552593203ac013032201f40c2813700ea2eb45178191008e05dc6cd8b11205257144f4866518ce50741688baa82ef01f45ce8a2f002605dc5ce9149071101d609b819100fa004c0bf818527be01d42ed8f0e80eb1d14023902913c6354c6ad802913c232fc009842b099605240238745105201d4772820882ff064403e801302fe0616ad5876282ff04dc023807d185e004c0c2817782ee05fa0c2cbef13c232fc61786691bc60de209bc07d002607b409b819100fa2e7409c964082ff176c25241398552004a09bc07d002608040f1819100fa2fbc4f08cbf041604dc009842b249a230c49d8d5705ea44542288cb9042e33b404984ce826f01f40c881e304162fbc4f1801302fe05dc0c28137033e1ffc2ed81391649067e5f789e1197e34ac2ed8224826f004c36e819f026d0616009842b030908965f789e31ab61d146a98029044905fe5f789e31ab61d146a9802913c232fc4148ee50bb605fc112cb0b04122c920bfc8290cd2004c215817e84172fbc4f18d5b079e004c2468833147a2c3c1058b290662081c3d18a78841707b4009420997de278465f8079183e1d141988527040e12bc44c88411d99078e009807d03c6080602381ed819e1d8a0f1cbef13c2004c0f185db03da12920fdc3a3038507b665f8013085605dc414866902fd078e009807d03c6033c5b585df0949078e0c8807d00260aa43b141db9056373c0439017067211a42c240cd819a2e120e1c2fd07c6054c00b41bb87360dec26f40c3aede030ca6441b387ce0f8c56d9522833f0f1403781ab0385067636e872b101a03de28880f6832301f4022415d92f219a40ae4177854a004a0aed18f1681052e58a8dfb176d03365bf86bd029502e619c85a5027e03ec06680b882a32cc45dc83311fb1052e5c196bf243504e655c8b81229a3fb46908b3d094a2c2a075c035181901f652b80128057223446988b102021b1a009c013005601f404540df84760a6c0f440dba0c62b144bb407d80fa00ae015886d01bd02ae333835681431b5c3ea814f27fa1e1c17d8c2709b20312030c66500c102568e492ff06e501861e2830e8057004c04a80f100c212ca014c02b004e00a491e8a24813320a4567409580c201f6009876280eb2cbc6718b2880d7) (ReplayFast.packedGroup 6 0x4c5d9415180262c6a097c0131699037e00a8efe8157063440e407d802a004c014807d17562ecc5d78bf913da228c59589e319f61ea4520809f015602243d38ea7107e04bc5ac9445115e037c4f08c1f1ab633a434085cd01f25c4428183850106075411b82f6825f004c055807d17662cac0148bab175e2fe44f180cb168611e481a80df80fa51d2055c013002a01f45d98b2b00522eac5d78bf913c6032c5a18cfb0f5227b445189e1197e356c04f8a4103c616c45da96e90f2221345d6866501562e7406f8b592b6a460c30c87a7034e023431b81c307c60e6c254817107c250fc0ff86e50481037e00a801317562ebc04f8bb52dd202ac5ce8cc317662fe44f08cbf109a066c3328791175a11444f180cb168633ec3d489e918ce033c3d38ea71dca5464175889c819f0eac04681c307360e5c15682948157004c00a8cc317662fe44f08cbf109a066c4f18cfb0f5227a46338e89148244cc1c787a72a32217c91782eb12ba06da046c3ab07cd01f60098029267a004c067808d174e00a403e833b03c6004c12487331022278c6a98bcb1b02037c00a80890c420164399881113c61e944f5899b13d2319c4ba8d5b0d821dac1988e01025e25dc83182030b5a2584446896d0156054435c816302d207cc2b386a482a30054310805902ce0584352911703e5037e00987331022278c6a98bcb1b0227a463380890b6209243b580df0f460054399881113c60ccc83186c112ee354c3d2893110be07c44ab8203091e1bb206fc0150f4a1b04044876b066238044bb87a306621b0442f886112c2243410180de819f1ccc014881113c6354c6c0807d1ee200543b5833b01121ccc40889e319f63a9c36087ad0196278460f89e918ce1eac42f8861121a05444038961040608ec791838103d20bbc14d407d802600a499e8015002600a404f808d1022278c6a98d8113c232fc4f48c67255651a41a886c100ce01f44c28c97019e5bac15a884e819f33ec3d6838f0b9d01f60098015011a0d44014809f1022278465f89e918ce033c36080671d12278c9559469091a01f4b758bcb1d163a5c3378899112e24444af83311a4225dc2008c6e80fb00540098351013e20444f08cbf13d2319c4f18d531b02307c67d94690f5a0e3c03e41778bca0122046c0150052078c04680890676064c39981771022278c6a98cfb1ab636040f68ea70f421eb45af87ab10be0cb4176815083db004c014808d0676064c39981771022278460f89e918ce1a0467485cd01f2140c6b581b508a2591a0a8c0150f4205420bbc01302ee02320c9c01326790236009802903c6064c1298255013e4aac40889e31aa6360455d87a1179a023493780131576027c40889e30f2e032ca7b89e1183e32fc4f48c670f422f040f683ab077607ec1f382ad08ea0e6c1cb8295aa5233c20f6c015013e33ec3d68d5303d9023600a87331022278465f89e918ce033c3d587ad13da228c14a8a1f08c61ddc387808c852b005439986c100ce033c0ae8081083224641708cfe851f572459d426f802a1ccc40889e1197e27a4633826f081e4442137c0150f5a1ccc36080670b9e11a452742558052004c00a8bbd0e6620445e989e918ce2f2c8f094eb1429081e00a85268327064c7d481e30052064c1008f5713c6354c55d87a1162e081c8a084e113c2307c65f89e918ce09541d585c084ab00546a98cfb0f5a48d40f6cd811d4e01f20d3c0151022278465f81a70f9a10648884193802600a45de86c116362f2c8f08d20825f0cc40978d24805307b4a3a81ed005209545d7826f03262042137c01317661f5419d89e30196126c5a1425580263ac40f6c1ed0f4208940f68bef13c2307c12a802880e30054038425580264f4c7d587d516c6126c6748b4d01f237520f6c1a503da082401481a5067620444f180cb0f2e2f045a487d5093507b610480290676022440889e319f6032c5a48ba30f2e187c5e0838716be3094b44867480e32b1c4f14029802600a4038935a8373065c23940718052080403881ed0372092412a8193002a2e7440889e313d2278467d80cb1d1232fc3d4838f168634ac5b6859904de09f600a8a0084df1e9ca8c81870355095601487a103db004ca8581b980e206e207ac01316ed01c6014807101ea1e84a3a40f5844a01c600a8029040206944088ee513c627a44f08cfb1d1232fc03880cb1d4e1ea43d380f504de29045a1883f0f9a092412a81ed16b1095600a891304a60694246825501ca1ecc11c87fa84df00a43d0807081eb01c401487a1002a00a40d280710f4e080440889e319f61ea475389e1183e32fc7728a4116221f34b88823323a62262038c0130052069440880f500e2278401a8edf169a021412a87d90e3230ec2e6425583c61b749d480350dba30941388787187603ac1538348810b5ec416095291876005c04285d081eb004c9e84071802600545d98029034a20444f08cbf13d2345c69f86990402029c58d9417292e1e3c5e280711aa22d8c08583172306117c0aa40718dba00d4bd885cb197254a476683fd07ea0fcc78e80f5055a4d0a014cbcd00260054038802904022f2c5af841504aa2e8c0d28cff0c321a6c5a48f7104c730940fd425580262f2c10081e300520eac0d2881113c6032c7b88b49003206ae0d58bc68493004c9e9423f96ae117c4f24199997e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec1fd831903364a2411b823304d70e944ca4267952e2fe458941b981b6016c12982672512123439c8bf90f4e03344f189e913c2356c0658e89197e1ea4652810d169e010c0dc410d8e721eec92f810c84cf2d1406589e303d70da440841b98f2207aa0d9c3ab036503761df80dc81b705dc59880db04d6016c0dc8bcd03bf21d423c8f648373042c5dc8b3101b608ac75e89e1183e32fc4f48c671a2e278c4ba8d5b04d62c5c3a0807d149a016c2468279178205ec1988237040a308c1e68477040e346c1d28889115a22c418e88d7115620fc13682670092147c0ff92bf0e22263c61f81011006212c22780b3059d036e023805b02ee073c06d8d0f1799036e02d807d02ee0efc0e78b31177230fc40b903b01b601b4193881116924c2c25d89e108a232fc108836c82ef28ec57d40fd90c2217c478820d250a224205bc23b1e460e1407e8a9880b7011411280b7021612340ef8177108e022421a81b9147a2e7c5d1827f161e4b9c75e87a7040a0cc4611856d13c627a44f080cd075e3a2468b8c67183e218402d83851286257c0cb879908e61c4403f8f37225a142c18fc51d0ff506e6246810b016e05dc21a81df00fa19ec0dc8b130ea615b45a28791176e09f636b824308f25a244349009291d06e605b81df1d7a278460f89e91a2e278c6ad848d021605dc21a80890c3e19ec15983a1081610743d487a7108e17941988ca310c2217c4a188ab00922c2411b8c23225a06e41c2417783be0d440bb8b29147a152c5cf8ba304fe2c3c97383191d7a0fec198820513d211bc0668c670e221e9c4a0417783be05dc8808235165a2cc418c902907f627a413e89e082ef077c0bb831f16260cc454b8753046603344f08205197e037c17c937c863f077c1598ebd0f760fec4f489e1063209f67448c67197e19b433787bb0bca1a7413e8347115a08dc4ae84c282ef077c5dc8b171d7a1d041988237184627a44f0820508e211bc68b8c67197e0e94456831d115605dc136426b97722d2458b87410ad902de112831f086a011c03e80b704d62e7c5d1827f0662033404487a7147a2fe44f187a900b6256442f8d5b12fa1ba40bf84a50bbe18940bc80d103a105fe3c8817f174109ae05b831f0cf610d4023807d0bb6129481d881113c61e446ad826b02ff139c72a80c902fe2fc205bc31f086a011c21d8b9f168202dc5d1443b808e022430f84350bca40ec6538b3a863f011c129848d06a20c7c1ec818d0326082439c83fb0922204218fc351008e0c7c2498b28863f123421d811106a2011c1df8253093628f42a58b9f174609fc1fd8811066211bc22889e913c203347448cbf0f5204342a484bd063d043641f8a65021a1fea24dc351008e124e129848d0bca40ec5b78b7310221eec1fd849193d2278418c8e89197e1a741a3443b86a2011c23e843b091f0c24241c19308ff0fec104447d808e2cb45988b1f08d20fea21dc3510876152c1498b408877011c2f2843b167511d62f2818c88db33ec130920f02b9110e67d8a2b08862c920d3c1a71162154c2a788db032a16f206dc0cb13c6036c408446b8bbe06da233c5eb038501061d580410b81118e0658a05124e0ccc234829305d63d541f2407780ee06da0d9c3bb0365113e1d583bb1f8606ca226cc2d1c91111613c8ae4888706dc0658b3c88832cbcae68a8116b910fe1e9806e887b0f4c1ea806e8877032c4f1881104fe17945bc80db16dd10c68c083f683073fa450897bb2e2e060a217c07d02e90a1e12287d908ea0ab48fe40db8196249c1498705010d005600a80da80d700540354179802a05e211cc015050d043600a823880f3005403c405f802a0432009c01300bd10ae00a8ea6882300542084429802a11aa201c013080510860099276882f004ca1e404b8026012a1e8c01307a10076009801c801b004c0064155802a055201dc015007508ce00a8232881300543414407802a33ba1a2c0130689100600a8720839b004c0e640e5802a03921fdc0151985000e00a800287db00548fc43e5802a2a6a033c01500cd0f7600a913287b3004c8f043d7802649421e6c01509d10f2600a9182878b004c74641b5802606d215ac01305690ef600a8a3e875f005483141af802606ba0d6c01303590e9e0098e44874b00542b943a1802a33fa1cac0131f8d0e2600a953686fb004cb00435f80260d7a1bcc01313ed060e009818286eb004ca7b4373802a43321b6c01518310d9600a8a2686c7005470a427b802609ea1adc0131e090d5e009946886ab0054a784353802a1dda1a7c0151d090d2600a8cf6866f004c8bb432d802647ea0bac01302e90c6e009897a863300547454309802653e2183c013298d0bfe009949885fb00542944195802a065217cc0151a550bd600a916e85df005493a42ed802646c2171c01505c50bae00a91d285d3005450f42e1802a489a167c0150a990b0e00a898a8583005469b42bf802a438a154c015121d0a9600a88e8854300544bb429b802a3e3a14bc01314a90a5600a884c84ab0054427412d802604b2120c0150bf9080e00a85fa83e7005430041f1802a0f620f6c013178907a600a88508223004c0884109802604220f1c01316c507560098b34820f004c08341c380262bfa0dbc0131711064e0098bbc831b004c5d3417180262f4a0b4c01507b9059e00a83d682c3) (ReplayFast.packedGroup 6 0x1d4401a80db16760214b6a403181fa016c01a8cb9006210c4a31801680c3002c02d821901f9002e047805b005203f4030800b144a2cdc59187511022263458f80e52c31002e02d80fd00520184047800b16f21d4440889e301962d3c4eb80e5806a006c65c80e48017016c07e802902b2002c0f3c31102ef20444f189e119f6356c65f8c1f0f5210ac6cc8079040e01ca005c75b07865ec400581e71972129410a8751045627cc65f80bd1b0a05dc3d9966519d60a52115ca2b0f220ff45b88f1d050e057a10ac6250b4a204477289e313c225f467d8cbf183e16bc0dc821483cf0cc40f38b3b0c4a035c3a8822a80170a4c00587b30cca0e42115c8110f4e3b941d089e10816106c65f8c1f145220fc10ac079040e22c20f3ca35167a2d9c4c68e4282b303f402d8029006a205c21982b905b6056400d831103ce4a245148811019a27840398cbf183e0baa0acc323077e1d6c1228cd680c303f4085805b0052019403085110a260414b32843302ee0c444088159166e2c0c2048b1f03564a820acc0fd00b600a4032851100c25994289843302ee0c4440889e302b2032c1158b4e82b303f402d802900ca144403096650a2610cc0bb81e7039e0564115826882ef0efc3ad8325042905661dd83ab0b820f2c35a408f82ee2f3411a805b005203f412096f1187e006e0e78035102e0d9c0278cb9086601a414f808f07ee006c0ac953f264d090607e8b3100b600a41df83c3187e073c40b80db08660b245a442359662016c07e869908c62dcc5a491ab04570eec1684219834603ae1dd83ab01d6170a102cf55241506c636a8edf025e4f5ca9582d11f860f6c61640fd844a011402d8047005203f421a819b81121d8c02983eb062209342b682511c9230b427a91191e9a156c20140fd808e427c07e804482ff39541cd8c2c81fb03f412c835102fe0c44408417f80b600a44f189e119f6356c65f8c1f1b320c4409c87a924be081c1e68197168201cc0bf8b7d037209d414a86650f2206c45d040fd808e427c07e8044832f1ea41c7810d85f21dca07ec05b00521d6c36a835103ea144406d952b04a1036e19880cb08d20afa039cee50ee5016e039805b07a1033e2f181b680b7016c06781df00e608240ea80db0456099c4f08c1f13d2319c0a881930e720f640b883190cca08dc79e8d1a81b7016c06781df00e605c406d80cf0412064c02d804707f6114407a846b01cb0d9c0a540db808e01f2067c073025e016c0e780730412064c0238bf913c232fc6e78d0f02e102de4aa8241027e222a039c04700e501fe16280e50ff501ce06d805b0d32123403f8a2505e208d45968b37102244043c883fb13c627a44f0831912ea319c65f819b00e61e9c77284771e4622c4456896112d61ea404d883f1bf618ac36583a10a56058c0f9409b9022278465f8477113225c448888b112d622b44f48c671e4625843d38e8913c625d43c8810d01ca18ac3fd83a10b36058c12e81f3001214aa039c07f165a036c02d82f1166e08d4880807307f60c640cd881113c232fc4f48c670d32026c5818477046e09aa04dc3fb08a21e4459783190cca033c592807d01ba35ba03fc05b01b6026c03f807303be2efc1b4833110221e9c77280cd13c232fc60f87a924be081c460407f80b601cc0ef809b079e036c246873917f21e9c4f189e913c233ec7448d1718ce307c3d4842b016e03f458e95e114b208dc41f8331070224fc4ad819708e61e6403f8f37225a1c4418f84c281fb2fe44f18cfb08561ea44f08cbf1ab61ce43d387bb1dca0a54339833108ee328c55240b797f2278c67d842b0f52278460f89e918ce356c3d381df00fa1ba4129820514b20cc41d780b71602291c1b38218816f0cc441f8739016e03f210cc5b104a61ba408581cf0296343c2288a5910c2218c19888f1119a0e041b8823b041a3492102c25317f2278c67d842b0f4e12345fc89e30f52278465f89e91d12356c13f414b839e0efcb3f8816813701cc03e80db00b61a64044814b177e0cc410c82671626278c4f08753040a08cc6ad8cbf183e0f3410383e508a20de436b87a7118215948ca8397073654a498583f301360fd210cc14b00b609b40a5807300fa016c06e83788297016c1dd807301120f3c03e80db091a1ce45fc89e913c2319c60f827902962c74af082370662308c07c81970f3224ca0a5cbf913c232fc4f48c670e721a6424687910f760fec18c8451059e08640a581b2859f0fec39c87bb0632066c5fc89e319f61ea44f08cbf13d2319c7448d5b0f4e0d24198846f194626540868237074908660cd9539074a11bc4ca414b8776033c1d5881702963f0c10c86bf1e5909e606d8bf913c633ec3d489e1183e27a46338d5b0e72016c039808900fa1ba4129827914b20cc41e682cf01ba06cc5808b8b09561e9c0dc8861016e1152167c089290909e61298bf913c633ec3d489e1197e27a47448d5b091a09e40d984a50f4e0d2413fc3311946043213cc79104a61ea439c848d01ba29241e687a7021909b657b81b32cb106e63d487a7069220fa039c07300b60bc423e8b3680e7036c02d81b904ce278c4f08cfb1ab6032c65f8c1f0f5232945a28b0504da10ac3d3883f251201cc11b8c230086346c5a781971b1a08cc458426d84ce278c0658b450e722c144f08cbf13d2319c34c8089169e)) (q (ReplayFast.packedGroup 6 0x228c3d4845b0f4e00fc42f883f1e4623bc458820d046e121c87b400b800e07bc00d8699005600c4020800b010a002c020800703de00c4015807d0dd201845228b81284a0cc4000c00114fa178c48f8e1101a208f41ef8199128d021600381ef16b62d4c39c8215059d0106005800703de00c4015804100c229140008d3f03d5018600381ef00b7117c1fd400b800e07bc018802b149a002c69f903b1021010600381ef006200ac00d812d16b62d7c86e8739063205dc33283ab2db2023201fd1ff115e05ac41f401b800e0d4400d8109024a038c091817d022a02fc3dd8181002229f47c680c90b6a18642e180f080370d440038229003600c600382b50905006e1a880070452006c015c007165a150c1fd8b308037001c1a88229207620444f18d5b1a7e366411f85e50415002e10b8007808e002c0848007003600ac7d580208057002c08480210016022c003801b085e01540058129085e006c00380890212187c071887b00c203241a580450daa203404485c50b86014c27b83eb08f64acc201803f009e0724bde401b800e006c00581090086008200dc00b000a006c7b6802b000e09f402d402b800e0224005801b01e2169408481290c3e02fc08a80e310f60ccc60280612ece035c06886cb005604ac3d3832a8057002c09280bf0d9a1b2c44a88f104a6096a00dc05b0036002c08a8109010a001c13e80448037002c0848007011204a430f80e310f6018406480cb124e016c05f81150f22046c02285c50b86006c27b84030256013cabf823701f2025a00dc34b1afa1b5c1df85c504ca030c27b948f03f200fc56d878c80130104084400780160394070808f00b600ac018811501c60424003800901e20084084886702561e9c1e786d50dd20494198823301ae006c33886731239006e3b586250b4a1c0414a87a70f52281c502886110c60aa44ba842911be0b0c101978d09a2061c11388c48013002c084801b0041001e0058867006200ac02d808f01c2040c072812b079e1b543748701022a038c092810915161edc3e187c1003603c42d28331000e212c3398275010206e44fc8e1105520e0411788c50012178445a40078662035c31285a50f821f0c3db87b30852249c50282eb04ea020446d81b913f227cc15489530586080c0a084d1000e231200dc01b03390396005802b01c2016c018810900421d6c14382731876057c24081a281c3016c015800b10ce038c09d887b0212032c493875b0daa0a4c5578086811f002c047800481bb0eac07593d71f85023e02d80310d32002c43380e3021201fc231887a80b7002c0ba40418f4202ea015c00b00b603c408a80bf02ea00c40718041005604ac1598103011e042431285a510ce1eec0928331046e08cc06b840706c61b2c366847101ba19c44588051037203444fc897f1c0e16f428b871081bb042431288670f76049414a81ad140e106c3d38e070f9a0c8444c408f80160424010807f80fe023c0a2958e811f01fc21381c68057016c01581a280ff0eec012830f075100ae12980410016016c0788115017e05d401880e3021212340858331020600ac06e802080571cec08480d710ce1eec09285a50c4a023c338867300fe281c502891f1c22381c15483af1e461e9c01582f7219101fe39d87bb00f2020445688b1123206e44fc89fb12fe381c744825d00fe034429085bc811f042431285a501ae219c3dd8125052a06b45038a0508361e9c48f82a910be0bdc86481d0810b1e4408d405b801605d405f803110ce0424020836700b604ac0478021022a1eec071808525b20cc411b81c708a20d8a047c00b022a02fc02d812b006205d4020836710ce1eec07181090662205c11b836308a2071c010405b80620104005817510ce045405f87bb01c60424198805b00420d9c042821125b102162e1911922e654a4b1983f90fce0a9c99d405b86ce073c1df881702960c9c10f82c908a232e461d825506c6281c1168e11050a052408e93b50baa56e428680e08083002c4338115017e1eec0718041021100c6005842f0062016c09d8109004230947da81e51ca9016e005842f0062038c02d804480f71d6c0bf915b0899016e3ad8867021207d406d851110f639540104031801600c409d8115017e0acc09588670f7610bc374812901c604940848331046e08cc1b18471010a03c406b85d9046e1eec02d8a071c0e08c46fd87a90f4e1b2c19e807a80b71eec1ee805b115a06e44ae89f91c0e130a042c00b022a042406087912faa046a03dc62d0f4e1eec3e6883f10be016c4ab8a071c0e08e4791890a80c30ccc205837280b7037c03c83dd11610106149887a8063002c07183310212045409480bf0206094c43387bb024a123401880bf022a040c39d81290b3204940848a07140a28247088cfb1d1208141c787a9041e1e9c53240318e7616643dd80df00f20f7414a825511320d1c4e687a70f5233ec1c787cc8017002c07e832900b500a65a48b730196278c40885eb0e5e0c4457d97b104bd002e023800b00ee002c104803102a22a5c4f0817105fe016c01480fd01ea010400d8466808306c40754031801603d4235800b0412016c07e802901ea1d4440889e102e21d6c36a80351b563b7c097804106ce039403d8030805b0a64001400b808e002c42280610016023c01681e700b600a407e875b02ee) (q (ReplayFast.packedGroup 6 0x1c0848123004e219c044862506ca035406980c902fa28ac4ff88a3005e004408a800b0d020fc405e812b022e013c18b8ca1026500c60058001004e219c00886d5005e00c40948681135d00c600080110016009c433802f0daa0224003812301c6042430f83650192074c2e2402f800221ec003812301c604240658949022a114c803812b005200440058001004e219c1f5875b000e33a401a80532f62005c08c804d15064a7a014c00b0002009c4338109000e041ca6b8020804f211c0008115000e048c07181250212002c3808181085e0cc453e89e50dd2247c708823d1292251c67d8cbf070e1ea41e482c105d61e9c0b78aa4802305d4000c04700022cc4008875116450046003800116422cc40138b03062e0cec59b881113c232fc1e489ed11460754512854306a60c5416081e909320ba4008402780160004003833b04021d6c5988b37164220444f08cbf079227b445181d5144a150c7a48353062a0b040f487b31b0a00cc1579343030e00460868073132900060008077004e001c0f7807d0002002c008817100620222013c0010662001c0f7820900fa002c07a8751102227b445189e1183e278c4988d5b03c61ba4380812f08420bb41ff91c51b720aec0b340118016000400381ef041201f407a87511022278460f8cbf03c6211c22f8e2104aa486c11687b303da0c149c48e5505fd0006013800703de01f40058029000200443a8831116f22d9c1f585e315da02f40cd4011800200a400580270022105400381ef00fa20441d089e30f2200bc0448625088601545c1402f8c32002c5c5802b290a189413140018052009c008800703de01f4374800b0e0200bc3a88b6714620cc422f8000805f004400381ef00fa1ba400587011022278c4f68d5b1146366411e4029987e009e00381ef00fa002c014803f00620104013800703de004420a8b790ea20cc40174041805200fc013800703de01f40058bcd006300c4724833f09ea30b426485c08053009c005800703de01f4008802b0052010439783110ea20fac59d80530196114c08c804d124e49ac14640418022001c0f79289082a00be1d0901b0d7100a600381ef001600a409c402b979a29645bc8b4f0ea22642013c00703de01f400580110dd21c04013803f00560c44129802f0ea228c4198845f060627944fa81d9123e04f44a3823c805f211c0088415000e07bc03e86e900161c0452692ed13ca0cc453e8303123e3844017922307be02bc4a3810f033100ae4238011000e07bc408802b1a7e425a01fc00703de01f40058011082a01ec6f98311065e54a41d086b909ea186489f4027800e07bc01f80270ea2036c59d4027a512001c423905d002210540f788110d7234fc01389e4807f036c5a4402b8022105400381ef10220e844f189e113da18ac6ad8cbf11461ea445b81db079201ca008c00716be00443a88b508023001c5af800b03de01f436a881113c6032c59c801102ee1e445b28b5d029e090c3ea804b1f4e0714bdd4011800e07bc40889e319f62d7c516801116a606e40658b3913c2307c65f8d3f001602245b28079040e065c4588b570aca2d443c885e1088209c45754011800e07bc40889e301962ce45af807d002205dc5b2800716be00c4a094011800e07bc03e800b1022278c0658b3916be33ec4f08c1f197e28b40448b6500f2081c0cb80dd16ad002e003800b011211240088109024605f408a80bf066200ac078862508220d9436586cd0f4e1ea419e402b80160044084802b007e00c4010403f8b62002c224801106620424003817d024607bc044887b0196114c08189271292125c93f818b01f233a4094861f0bce2af41b28371143644f2015c175002300440158076802300ac020800703de002c2248089082a00fc0088bb8807f002c2248041082a00ac00381ef00fa1ba404480610e724bd43d383a113c627a44f089ed0c4a18ac6ad8c67183e228c51a87a901060c04198803f00e20ebc19582371c250186020802b0016112420a800703de02245268b85037e18942f1833113f20e841b284111c22034436586cd0e0622341c08d1b11a61174080402b80c20824020800b0892064c97a89e918ce0cc404489e3075e1ce414b800703de01f403583ff082604bc01883d703da01d4015406b800e07bc03080410326002c224833104124bd44f08c1f08b627a46338739052e1ae448a80f500d60f5c1be802b1e4602c4542406b800e07bc03080410326002c224833104124bd44f08c1f08b602244f183af1262356c14b807d0ed600c4097842105da01ac057823b07d101c617b838280c340ec00584490662010420a800703de0e8480d83ee8083001c0f7807d0dd2002c224808903c62d6c5af8a2d0e722fe419887a713c603344be87a910be255c0208b53072a07442ef80d102f1010600381e316b62d7c0f78bf913c6002c22480cb0f222d7459c807d006312240038107030500ae4f48c670326002c22483d706fa0d7c384807080232e0431283690741002e003800b02120494071812302fa045405f886702ea1eec0f781810662004453e83030f220a4c12a8f8d13ea16d4116811b10f631ec30c81ff01e2034c4c78fc280375b641f3400b800e07bc03e86e9001605c459b8bbf179a29645b2873925ea105419889e913c227b448a83a11d9a03347448c67183e) (ReplayFast.packedGroup 6 0x214032c0010d160192046cc3f0f22095a045c98d04d10216020876280fb0284000406b8f4e1e745e0401b8faa006a020c011007e000400881f70029009e0008033004e00b47c08040805b00044d28ad9087e171a013c0010daa1be49bd979f0436039c1e985c280233dc401380150faa00440d2881113c633ec1aa89310dba01f41ac4029946a00a2006c001247e170c00685c08023005436e8011014e31940134011802a00b48b580111f561d8a008c1a51022278460f8cbf00221dac03d916913c2307c035402d800200541d986dd004e20340168c5d026d009e0d2881113c2307c65f80110ed601ec3d08a41004d01ee00a8701179a02145a4401b80021b7462e878714b60bec1824011834a20444f18cfb00220d544f08cbf00360052015c02b16c9006e30c8089025a06941ac808b00f60eec00d408b8002022436e80ff18ba0d4452d81210711004600080150dba064400080150dba0044a26808903760b54280401180021b740088033101a03dc19a4085867211a41f682eb05f9020e9fe800080fb45ac41a87a10f0e55d4148833902cd01ee3d0832c80eb0d0c0004029971600a459e406b931a044c80b40338dba01b41ea8276805326345c24027a2d61e844c68bb4802b00541e880270066005407a846b00021a040768ce917ca48fc2e6933509a6192c8e4966509f6087406080a4802b005481d8027011201ac40889e319f600a43129612805301ac00a8c3f21d22d4a00ac033004e010c03d802700d601d40449509002a1ce466a401590221e9c4f1897d19f61ea46fc86250b4a16bc014879110be2be45db83390172005203dc06b050601d6013803300e3073c43a868125465db42af406b8066009c0358071207620444f18cfb00ea00046749799267601b41b0807b088e186453781cc80f7284c0004075800201c4607806b207620444f18cfb006648fc0308619088d01c6013806b013e20444f08c1f00660d643d08b491c562d7a035c0271b4a00ce019804480cf2d247318b5e809b00049db822107662fc41734033844a009c01987630002004c04440338ec6000401380331eae278c67d8089009a0ed401640338002009c044903b1022278c67d8033015201361aa861f180d00ce00080a900020ee40138763005b0004076923f17ca09942b08f712486523c9d440278066009c0c98171060e11fa013c033004e2efc52c8b4f16ca2f3439c8990804f00cc82e801d004e29145a28bb920762642013c03320ba007401386e907f62d24526903b005900ce019848f02e100ce0138033177e29645a7804d179a2fe439c89e30f4e33ec4ba87a9290a1dac0338b8b0c4a169453a802912d2217c19c83af05c20744366813f016e15c49924067a90a0d44023806180025e640608c82809b00cc5a78bbf179a2fe44f18cfb004e01345c5802914b21ea43d3883f067227a46338b7900c22c74190844a80c30d441dd8061075a0c3ca42406180020d4421c95071cb64724030839b290901861dd84e504260edca08404d80020d441d5923f00990156a9a80008083000427b84f50dea0102019d03b0065014e1668b16806700cc4088edf13c101361dd83ab2232170c2e680910a29011e16b8000806709a401980268083472407394a0807f00041da82b68067000412897992676088c21b849f051d00b61fd88111cc627844f6802d197e228c52182c70aaa2a72016c45906a500a631a840f0719009e0168027032604bc0b88161005206dc36087330d320ce440889e313c20a842d28469067232fc60f917907da0b0417589948063177c1d3402f86ae176c1ad4027804e00b40c9817102c21b04399812f052e1a6440889e313d227846338cbf183e3c6c033833922f2021c17582a10476067a016cbd720f220444f08edf06e9009e0148027246a00bc0168374805f48d47ab89e31aa636044f08c1f13d2319c67d802f00622efc5d48a9f163a093c36083390f5609843d68dfb188a20fc2ba8464806348d47ab89e31aa636044f08c1f197e27a4633803117565c64588403199f61eb40188b9f08ae1eac130920f06720fb43368aa480631eb42369719161d00be00092351eae278c6a98d8113c232fc4f48c67168a2d3c5828b41168648e411b87ad01be0f749df85cf0f6618c41d082b107fa10648e48b3927f64ffa014c193025e05c40b0818d06121ccc40889e313c232fc60f8255241e17a401d4027804e0dd45eb8001080a123482e88111cc6278c4f089ed06a618646a98cbf1146360424a8497058e155441f82e30341009e1ba8029004e2f5c016c81113c232fc0168bb51ae22e72016c81113c6354c6c089e1197e0d441378b9f0cd2115a014c00116b62d645b293cb145a1ccc91f83390c3200a420783a0804f2f5c7b8800107660d443b5881113c6354c6c089e1183e32fc498802717562e7478d83dd241e0ce4043901708d222c411d840d11b6241c016402780021dac40889e1183e32fc2d887ad004e0ff420782e5101a0cbc0148b9f08ae1eac907866d07da2302014c8110f5a278460f8cbf13d2319c175815c804f20444f18cfb0f5a278460f8cbf13d2319c49883a10aaa1e84013826108da218422b89c70cda0ce41f687d31e95009e31b81651ac1004600080ed247e0f4c1ea82d280170f541d1830e800f0d34000c0470052000401880f101c6)))) (q (q (ReplayFast.packedGroup 6 0x4fb4007869902161894314862b072a20d451a8b851616091c73987a9062e27b443188a311ca02aa00cc003001e0074032809100e201ec07080ed01621bf427994ab01a232040464017812202241dd812d002e0eb401280a501c2021461c80ad2f96047c07282a30baa1bf426980d0802f0eec048802307c6006435b86b3029a155c2bc80a501c201bc00b8127010a0a7c05e82d8803b007400780030122027406f85c30b8a192c056893b05160922007c7630056004c007402b800600bc0798f70801f0274001800f0056024e1ea83d3015a0214037400f80060274017800f02a6024a007c0b9087a003a049c1ab0491023e1bb808e805f1d8c017800301ce027400985c30b8a03041e980ef018900be0178015020e000c048809d001a170c2e293ed0ac209246038f57014a02b40c189e112760d4465f885b24de365c3728092800303a400040f7a4060002051c0a30001004e009800081eb0c4c00040f3ac0e0002077c82f000103b63a7800081d7314400040e7981e0002072ca190001038e6ab800081c34b1400040df843a000205ac0b500010376368800081b7121400040d99cd2000206bc0e7000103560fe800081a34bfc00040cda3920002065c2f300010326bcc8000818b5e7c00040c383ee000205ed6cf000102e61858000816f515400040b19cc20002057d4a1000102b6a6e800081534eac0004007800e2592053c00708450296919800080bb017400040a1ae7e000204fcf17000102760768000812f305c000409586de0002048c3410001023e00380d8811710b40004087884a0002042c2230001020610d800080f70884000407387660002038c3b9000101ae1da800080cf00041a086d702f65ebc18940578bbe015a032c00101da2f9440b84f72bd5017e22f8b5280b307040c781890585015e003881113c232fc4f1897519f625f469f80150216000c1e785a50c4a16bc51582cb00820774177804d05820ef454e89870aa6153c2de8195015a4062026c81113c633ec17789e1197e077451582cb0b4a18944be85af12ea000c1e78461284a36340d34041800e278c67d8a2b05961694312897d0b5e278465f89751a7e000c1e78b5b0082100423b8d8d00b219cc4588939083d010600382cb00060f3c5a98b5b146e169423b8d8d080205b40b186730b7a07cc018c281116100ae91f800080470eec1f340158002000c00a80f52b5611aa00ac001000610941a080232832005402781cf076a56ac098808d0002041421283412832013c1da92c500665b9406040238002000cad58023006206da011c001000656ac00ec0311e9d005600081850007000c00e8063005600040118c0f003a0054001402b800600749f640238006010400ec01d1b4a008c2eb8002804700ac00e80710ec50076001802327da000400e93fd0006008c020c01105120104144874524d101063d08358803b000c011905d07320072014c739267d008e0118029000601042ef839d161101061ce8b0a806f000421c806f04460dbc0798143039630ec7ef95a0806700040e786d12e7e1b5c07497e90169008e01480031f7600fc0008029000648fc5f291710ac210e49218023093e2b5c7b84029805601dc0d18003005200ac019838b011a00d600082210e9e073c01a806d0dfa15742b084f305e61ad404a8c3b0556027201ac001044210e472d9605239201bc186837b2b46547c245403382b600ae0148003071600cc015800104423d9c077933b086e0132019cc37000100ae1cf83c48053011400080a906ae17941d34023873a054200dc1510762070a00ac39906b900461cc81e2801b00dc00040038022000c006801501ea000436a81f70bbe17940db818d068a33a401a86810866205c27a96650286088c14e928a802300540068003000203d42ef81b7068a45c40a7831a80070034097801502e2082407a80030612004407a875102e23a6407a8751102246ec12a87b319da03d44f08d3f183e021c80b822d27120544027801b03c60c5c2f581548037000407c818d00aa07da008c06508e9000e006820901ea1d440b8812f052e00540b0881113c627844988cbf183e46ec184833920ce45e47a58087202e0bac16087b31112020445688df11ee2434001805f0bee25840f0816880070ce400181e105320af402b9784801b000400a800d0112010400893fd00360c440359381292a114c19c8811080a398c1a989e313c227b44988c1f114610340b381f11baa3f2c2fa811300460a943e6890517f900360208011002a003404889e319f600ac0148a2b0c26000400a8011001a02444f1802b0052189402093fd0622019c4be85a50b5e022a015c015002200340328762801b000403980330082004400a948500564ff43c8831100ce2d7c30c861f001a055a039c76b005500ee0ee807280570004008801527fa0c4440889e1183e32fc69f89e3006601040fb810b20ba00ac03d8389053633b492f87f10ce6055401d8b388067000400a8011006601049fe83111022278c67d84470c32000491f81f68067000400a8011006600b427a80c4808302140208015011e3eac046407180e2068a048c0010daa20443978cdf0621023e0008041002200549fe83111022023c014826902e60004008801527fa0c4440889e30c4a25f42d285af13c2307c65f807b131a58da047c011002a) (ReplayFast.packedGroup 5 0x44005800d00c5002e001800d013e3eea003c011001a030c00580072909002e003881113c232fc008800306da57f404f80190016178c699400b8022000c003881113c232fc1b695fd013e27a46338451001602641b58091005203240368085015e030406d80c48017000c0068087013e038c04b8039029a002c0d9970f00ea02dc1f0802500de0f1c011400b82223bba003c007148e002c096800706a20044006800300c200a403d808b21622fc41bf80a88017001c001801106a2027c0308a46800f20444f688a313c232fc0058007069e19cc338800f187e1e9c1ae8015079200b41fd804d00bd003e005881113c232fc003834f0ce219cc33489ed1146004400787a7005600541e4805b005b509418a88c0805720444f08cbf069e19c43398669002243745ab8b5b145a1ea404d825300c1003e36b800325da2e8c7a480290f664aba003c00b1022278465f89e312ea33ec4be801100060f3c246809f001e00ac31285a5145616bc61f87a71dca001c0b681630bbe524c2de932507f601e42388030805720444f08cbf170a2e0451a914d1dca0fec03c8471005622b2007c0110006027c00680610089002e40889e1183e32fc00585b1001e30fc2d8800d27aa2364a49400b801e002c5c28b8100be0fea005c0110dae000c048800b055a00b40528f34805b1b5c16f400f8006004403f800e80572c2c0068aef1022278460f89e918ce54e46908f230e221b2c44880fb23a9002e00181fb002200340058093246e00b2014c0c9267500761fe83a0803327a4633800d16022bdc2228af8802f00341e840158c5610641d04011801a0f142f583a6801f0114006c00f0412003413d903b0ea6020c0a8400d801e0044006800300ee01940094011801e00340018091011200446f981928023003c00a82b502e2004423f400d801e00340a88015002220444f688a313d2319c0b08209000609243d187a5002e114415a801d0032064a00ecc250095006636081b51bf5005e00a800f03c6082418b829700060f3c8279209014d00360078015000602440068076801f003c00e8003012237ca007c019001e00a4029400f8032000c007801d0182028400b80eb0d02598200bc003002a003c00e8065187e00649f6881113c2307c65f80170bbe2d4c5c088d91715005e0018015001e007400b810b00ca00649f6802b074220444f48d17005e16944f1897d0b5e27b4451897505961a6402b87a70082106442f88631156239402480592f4600ec5df8ded163900ee40889e1197e00ea020c01500822d9202bc003001e007403286e900ae2f32017c2cb16a628d45c28b0b1702106416e402b802a)) (q (ReplayFast.packedGroup 4 0x66001800f0016001c00480210dae01ec37e84e10f4e1ea43c880bf02061cec00880f1001a048c43381810f7609545038a0512fe381c67d89751e460bbc3e6885f12d2242c46580190c4a178404785bc8033000c00380110012008436b807b0dfa52ac3c291950b16068c00894ab001201ec03883e7001e000c05f88670f76003430c856100ba06ba00ac0d9028d004600380030042000c0038009001a004403381468023002436b807b17e20334406400d800e000c0108009001a004406080a11afa033406e86d7189e4b32008c6d701b1003600880090006040c0238043000600340784009801e000c00440118006001c010800302ea040c00880c101ba013c00a80f10bb204a40d1801780d600ca00ac003007e00a41e040118006027c039804701e21764094803503ad003e0018114801b1764094400580060012005c0030249001e0848003801a000c0618010800740ec00680110186003400781c3019e003c0018011001a0244003880d0016036c051400b8022000c045800d0052105a003c00f0326003400180070022027c0a8801b0412002c0f683d70d9237ec63389e904cd003e00681a3001e003403180030022024440680ef01b6171c05186190039003e0068003000e077c022400b88f2021c04886d71e3a03d2003c017000e) (q (ReplayFast.packedGroup 3 0x35c0634001800200340618008800300340098015002e004402780090dba073c035805500020414bc680370032007c04080f7019a02546d194ab0aba57d43c482ab18750066006806d020a5e3400880b5220a14d41254017801a00440278009002e030a00ac00d001200fc0614013800600240948015020617642f380f10026034a00ac015001a00246f980cd007a0e6c0658069066e06a200ac00d004e0022008c00f000e003400187a1010602ea006c0070006002400680210dae005400380030012008436b801101e201ec37e94ab00320224312878b052203640018007001a048c43d81bd080a114c47e890102cd) (ReplayFast.packedGroup 2 0xa003400080911be60022000c00d001201f400780070016000c43d8009002204ac43381bd08d200040918393080a0c5c93d823305ea252c4a489470522384467d8931197e4c0c6ea91ed1ac20b0417580f9045a04d40598c1101aa014407884c7019a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  intro h27 h44 h54 h58 h59 h64 h91 h100 h105 h107 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2925 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z847,Z3880,Z847,Z847⟩,Z1483,Z2301⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3312 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3961,Z995,Z995⟩,Z1576,(R u107 Z2414 107)⟩,⟨⟨(R Z496 u43 43),Z3514,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u100 100),Z2594⟩,⟨⟨(R u70 Z677 70),Z3726,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4117,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u71 Z1997 71),Z2742⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3110 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z3905,Z886,Z886⟩,Z1505,Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3337,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,Z3977,Z1034,Z1034⟩,Z1616,(R u44 Z2446 44)⟩,⟨⟨Z558,Z3568,Z558,Z558⟩,⟨Z1190,Z4050,Z1190,Z1190⟩,(R u44 Z1810 44),Z2636⟩,⟨⟨(R u71 Z720 71),Z3771,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1386,Z4142,Z1386,Z1386⟩,(R (R Z2062 u100 100) u120 120),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3208 u118 118) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3925,Z925,Z925⟩,Z1525,Z2360⟩,⟨⟨(R u65 Z405 65),Z3388,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3997,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1637,(R u57 Z2490 57)⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1249 121),Z4082,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,⟨Z1419,(R Z4158 u120 120),Z1419,Z1419⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3258 u123 123) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3941,Z964,Z964⟩,Z1543,Z2380⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1693,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z638 6),Z3653,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1298,Z4099,Z1298,Z1298⟩,(R u70 Z1949 70),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1456,(R u44 Z2238 44),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3884,Z863,Z863⟩,Z1487,Z2311⟩,⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3965,Z1000,Z1000⟩,(R Z1585 u91 91),(R u107 Z2419 107)⟩,⟨⟨(R Z521 u91 91),Z3521,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,(R Z4036 u100 100),Z1163,Z1163⟩,Z1758,Z2610⟩,⟨⟨(R u7 Z688 7),Z3742,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4121,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u71 Z2003 71),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3117 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3911,Z895,Z895⟩,Z1510,Z2337⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨Z1041,Z3981,Z1041,Z1041⟩,Z1622,Z2465⟩,⟨⟨Z574,Z3575,Z574,Z574⟩,⟨(R Z1212 u120 120),Z4055,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1869,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1390,Z4146,Z1390,Z1390⟩,(R u57 Z2074 57),(R u54 Z2768 54)⟩⟩,⟨⟨⟨Z163,Z3227,Z163,Z163⟩,⟨(R Z945 u91 91),Z3929,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1530,Z2365⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4001,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R u1 Z1647 1),(R u57 Z2499 57)⟩,⟨⟨Z612,Z3615,Z612,Z612⟩,⟨(R u121 Z1261 121),(R Z4086 u120 120),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2660⟩,⟨⟨Z777,Z3825,Z777,Z777⟩,⟨(R Z1423 u91 91),(R Z4162 u120 120),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R (R Z2169 u108 108) u122 122),Z2819⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3263 u123 123) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z974,Z3945,Z974,Z974⟩,(R u27 Z1547 27),Z2385⟩,⟨⟨Z459,Z3479,Z459,Z459⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,Z2541⟩,⟨⟨(R u6 Z647 6),Z3661,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,(R Z4104 u100 100),Z1307,Z1307⟩,(R u7 Z1965 7),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨Z814,Z3862,Z814,Z814⟩,Z1462,(R u44 Z2242 44),(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,Z3896,Z872,Z872⟩,Z1492,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3969,Z1004,Z1004⟩,Z1592,Z2424⟩,⟨⟨(R u44 Z534 44),Z3545,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1174,Z4041,Z1174,Z1174⟩,(R u107 Z1786 107),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3754,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1378 27),Z4134,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2017,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3124 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,(R Z3915 u100 100),Z902,Z902⟩,Z1514,Z2345⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z3987,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1626,Z2477⟩,⟨⟨(R Z578 u108 108),Z3591,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4059 u120 120),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1881,Z2648⟩,⟨⟨Z735,Z3786,Z735,Z735⟩,⟨Z1395,Z4150,Z1395,Z1395⟩,Z2117,(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3234 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u91 91),Z3933,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1534,Z2369⟩,⟨⟨Z431,Z3422,Z431,Z431⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1659 1),(R u57 Z2506 57)⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,⟨Z1283,(R Z4090 u100 100),Z1283,Z1283⟩,(R u54 (R u6 Z1921 6) 54),Z2664⟩,⟨⟨Z786,Z3829,Z786,Z786⟩,⟨Z1431,Z4166,Z1431,Z1431⟩,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z2824⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3296,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3951,Z979,Z979⟩,(R u27 Z1553 27),Z2396⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨Z1132,Z4023,Z1132,Z1132⟩,Z1724,Z2571⟩,⟨⟨(R u6 Z653 6),Z3689,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),(R Z4108 u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1973 7),(R u54 Z2706 54)⟩,⟨⟨(R u65 Z828 65),Z3868,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1471,Z2277,(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,Z3901,Z878,Z878⟩,Z1497,Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3328,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3973,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),Z2435⟩,⟨⟨(R u44 Z545 44),Z3550,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨Z1184,Z4045,Z1184,Z1184⟩,Z1803,Z2626⟩,⟨⟨(R u7 Z704 7),Z3759,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1382 27),Z4138,(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2028,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3200,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3921,Z911,Z911⟩,Z1519,Z2356⟩,⟨⟨Z391,Z3382,Z391,Z391⟩,⟨Z1057,(R Z3991 u100 100),Z1057,Z1057⟩,Z1633,Z2485⟩,⟨⟨Z590,Z3599,Z590,Z590⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4077,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1889,Z2652⟩,⟨⟨Z751,Z3792,Z751,Z751⟩,⟨Z1415,(R Z4154 u120 120),Z1415,Z1415⟩,(R u44 Z2128 44),Z2810⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3245,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z954,Z3937,Z954,Z954⟩,Z1538,Z2376⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨(R Z1105 u118 118),Z4009,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u65 Z1679 65),(R u121 Z2522 121)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4095,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1451,(R u44 Z2234 44),Z2845⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3303,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z990,(R Z3955 u100 100),Z990,Z990⟩,Z1564,Z2410⟩,⟨⟨Z474,Z3508,Z474,Z474⟩,⟨(R u71 Z1146 71),Z4027,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1741 u100 100),(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3703,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1327 27),(R Z4112 u100 100),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u71 Z1988 71),Z2713⟩,⟨⟨(R u65 Z835 65),Z3876,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1479 u125 125),Z2294,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2926 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z854,Z3881,Z854,Z854⟩,Z1484,Z2302⟩,⟨⟨(R u71 Z301 71),(R Z3314 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z996,Z3962,Z996,Z996⟩,(R Z1581 u91 91),(R u107 Z2415 107)⟩,⟨⟨(R u107 Z504 107),Z3515,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,Z2598⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4118,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u71 Z1999 71),Z2745⟩⟩,⟨⟨⟨Z35,(R u57 Z3111 57),Z35,Z35⟩,⟨Z889,Z3906,Z889,Z889⟩,Z1506,Z2334⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3339,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3978,Z1035,Z1035⟩,Z1617,(R u44 Z2448 44)⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨Z1191,(R Z4051 u100 100),Z1191,Z1191⟩,Z1822,Z2639⟩,⟨⟨(R u71 Z721 71),Z3773,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1387,(R Z4143 u120 120),Z1387,Z1387⟩,(R (R Z2063 u100 100) u120 120),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,Z3926,Z928,Z928⟩,Z1526,Z2361⟩,⟨⟨(R u65 Z408 65),Z3390,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1071 6),Z3998,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1638,(R u57 Z2493 57)⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,⟨Z1420,Z4159,Z1420,Z1420⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2815⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3259 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z966,Z3942,Z966,Z966⟩,Z1544,Z2381⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1696,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z641 6),Z3654,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1300,Z4100,Z1300,Z1300⟩,(R Z1952 u118 118),(R Z2695 u120 120)⟩,⟨⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1457,(R u44 Z2239 44),(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2943 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z3885,Z866,Z866⟩,Z1488,Z2317⟩,⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3966,Z1001,Z1001⟩,(R Z1586 u91 91),(R u107 Z2420 107)⟩,⟨⟨Z527,Z3522,Z527,Z527⟩,⟨Z1168,Z4037,Z1168,Z1168⟩,(R Z1768 u43 43),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3746,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,Z4122,Z1375,Z1375⟩,(R u71 Z2004 71),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3118 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3912,Z896,Z896⟩,Z1511,Z2339⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3982,Z1043,Z1043⟩,Z1623,Z2469⟩,⟨⟨(R Z575 u108 108),Z3577,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1213 u120 120),Z4056,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R Z1875 u5 5),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1391,Z4147,Z1391,Z1391⟩,(R u57 Z2081 57),(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z188,Z3231,Z188,Z188⟩,⟨Z947,Z3930,Z947,Z947⟩,Z1531,Z2366⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4002,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u1 Z1649 1),(R u57 Z2502 57)⟩,⟨⟨Z613,Z3616,Z613,Z613⟩,⟨(R Z1263 u91 91),Z4087,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1909 6),Z2661⟩,⟨⟨Z778,Z3826,Z778,Z778⟩,⟨(R Z1424 u91 91),(R Z4163 u120 120),(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u107 Z2214 107),Z2820⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3291,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3946,Z975,Z975⟩,Z1549,Z2386⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4019,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R u54 Z2548 54)⟩,⟨⟨(R u6 Z648 6),Z3663,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,(R Z4105 u100 100),Z1309,Z1309⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨(R u65 Z821 65),Z3863,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1465,(R u44 Z2243 44),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,Z3897,Z873,Z873⟩,Z1493,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3323,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3970,Z1013,Z1013⟩,Z1595,(R u107 Z2425 107)⟩,⟨⟨(R u44 Z537 44),Z3546,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1176,Z4042,Z1176,Z1176⟩,(R u107 Z1789 107),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1379 27),Z4135,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2019,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z903 27),(R Z3916 u100 100),(R u27 Z903 27),(R u27 Z903 27)⟩,Z1516,Z2346⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3988,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,(R Z2482 u108 108)⟩,⟨⟨(R Z579 u108 108),Z3593,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,Z2649⟩,⟨⟨Z739,Z3787,Z739,Z739⟩,⟨Z1412,Z4151,Z1412,Z1412⟩,(R u44 Z2121 44),Z2806⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3235 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z3934,Z951,Z951⟩,(R u27 Z1535 27),Z2371⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨(R u70 Z1095 70),Z4006,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1670 65),Z2511⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4091,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),Z2665⟩,⟨⟨Z787,Z3830,Z787,Z787⟩,⟨Z1434,Z4167,Z1434,Z1434⟩,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z2829⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3297,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,Z3952,Z981,Z981⟩,Z1558,Z2398⟩,⟨⟨Z469,Z3498,Z469,Z469⟩,⟨(R u71 Z1139 71),Z4024,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2577⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1319 u122 122),(R (R Z4109 u100 100) u120 120),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1976 7),(R u54 Z2707 54)⟩,⟨⟨(R u65 Z830 65),Z3873,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1476 u125 125),Z2280,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z3902,Z880,Z880⟩,Z1499,Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3331,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3974,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1613 u64 64),(R u44 Z2436 44)⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨Z1186,Z4046,Z1186,Z1186⟩,(R u44 Z1804 44),Z2627⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1383 27),Z4139,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2033,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z913 27),Z3922,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1520,Z2357⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),(R Z3992 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,(R Z2486 u108 108)⟩,⟨⟨Z592,Z3602,Z592,Z592⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4078 u100 100),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1890,Z2653⟩,⟨⟨Z755,Z3803,Z755,Z755⟩,⟨Z1416,Z4155,Z1416,Z1416⟩,(R u44 Z2130 44),Z2811⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3246,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z955,Z3938,Z955,Z955⟩,(R u27 Z1539 27),Z2377⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,(R u65 Z1682 65),(R u121 Z2523 121)⟩,⟨⟨(R Z631 u69 69),Z3644,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),Z4096,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2677⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1453,(R u44 Z2235 44),Z2846⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3306,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z991,(R Z3956 u100 100),Z991,Z991⟩,Z1569,Z2411⟩,⟨⟨(R u27 Z477 27),Z3509,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1148 71),(R Z4028 u120 120),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1742 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3706,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1336 27),Z4114,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u71 Z1991 71),Z2726⟩,⟨⟨(R u65 Z837 65),Z3877,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1480 u125 125),Z2297,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u57 Z2927 57),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z3882,Z856,Z856⟩,Z1485,Z2304⟩,⟨⟨(R u71 Z302 71),(R Z3315 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3963,Z998,Z998⟩,(R Z1582 u91 91),Z2416⟩,⟨⟨(R u107 Z507 107),Z3517,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),Z4034,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,Z2601⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4119 u120 120),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u71 Z2000 71),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3112 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3907,Z892,Z892⟩,Z1508,Z2335⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3341,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3979,Z1037,Z1037⟩,Z1619,(R Z2459 u64 64)⟩,⟨⟨Z561,Z3572,Z561,Z561⟩,⟨Z1194,Z4052,Z1194,Z1194⟩,Z1852,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1388,Z4144,Z1388,Z1388⟩,(R u57 Z2070 57),(R u54 Z2766 54)⟩⟩,⟨⟨⟨Z161,(R (R Z3210 u118 118) u122 122),Z161,Z161⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1528,Z2362⟩,⟨⟨(R u65 Z411 65),Z3403,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3999,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1639,(R u57 Z2496 57)⟩,⟨⟨Z609,Z3613,Z609,Z609⟩,⟨(R u121 Z1252 121),Z4084,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1902 u69 69),Z2658⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,⟨Z1421,Z4160,Z1421,Z1421⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2817⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3260 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3943,Z972,Z972⟩,(R u27 Z1545 27),Z2382⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z642 6),Z3656,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1301,Z4101,Z1301,Z1301⟩,Z1958,(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u1 Z808 1),Z3860,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1459,(R u44 Z2240 44),(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z3886,Z868,Z868⟩,Z1490,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3967,Z1002,Z1002⟩,Z1587,(R u107 Z2421 107)⟩,⟨⟨Z528,Z3524,Z528,Z528⟩,⟨Z1170,Z4039,Z1170,Z1170⟩,(R u107 Z1783 107),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3749,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u27 Z1376 27),Z4132,(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2005,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3122 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3913,Z898,Z898⟩,Z1512,Z2341⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3983,Z1045,Z1045⟩,Z1624,Z2471⟩,⟨⟨(R Z576 u108 108),Z3579,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1214 u120 120),Z4057,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1879,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3783,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1392,Z4148,Z1392,Z1392⟩,(R u57 Z2083 57),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3232 u59 59) u64 64),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z948 u91 91),(R Z3931 u120 120),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1532,Z2367⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u70 Z1086 70),Z4003,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3617,Z616,Z616⟩,⟨Z1269,Z4088,Z1269,Z1269⟩,(R u6 Z1914 6),Z2662⟩,⟨⟨Z781,Z3827,Z781,Z781⟩,⟨(R Z1426 u91 91),(R Z4164 u120 120),(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3293,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z976,Z3947,Z976,Z976⟩,Z1550,Z2390⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨(R u7 Z1129 7),(R Z4020 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,(R Z2565 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3665,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,(R Z4106 u100 100),Z1312,Z1312⟩,(R u7 Z1968 7),(R u54 Z2703 54)⟩,⟨⟨(R u65 Z824 65),Z3864,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1466,(R u44 (R Z2247 u43 43) 44),(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z3898,Z875,Z875⟩,Z1494,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3325,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,(R Z3971 u120 120),Z1019,Z1019⟩,(R Z1609 u64 64),(R u107 Z2427 107)⟩,⟨⟨(R u44 Z540 44),Z3547,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1178,Z4043,Z1178,Z1178⟩,(R Z1795 u100 100),Z2621⟩,⟨⟨(R u7 Z701 7),Z3757,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1380 27),(R Z4136 u120 120),(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2023,(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u54 Z3178 54),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z3917,Z905,Z905⟩,Z1517,Z2348⟩,⟨⟨(R u1 Z383 1),Z3378,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1055 u69 69),Z3989,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1629,(R Z2483 u108 108)⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2650⟩,⟨⟨Z745,Z3789,Z745,Z745⟩,⟨Z1413,Z4152,Z1413,Z1413⟩,Z2124,Z2807⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3236 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1536,Z2372⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨(R u70 Z1097 70),(R Z4007 u120 120),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1673 65),(R u121 Z2516 121)⟩,⟨⟨Z625,Z3633,Z625,Z625⟩,⟨(R Z1292 u58 58),Z4093,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u54 (R u6 Z1925 6) 54),Z2666⟩,⟨⟨Z789,Z3832,Z789,Z789⟩,Z1449,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2843⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3300,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3953,Z984,Z984⟩,Z1562,(R Z2404 u43 43)⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4025,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2583⟩,⟨⟨(R u70 Z664 70),Z3697,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1320 u122 122),(R Z4110 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1977 7),(R u54 Z2710 54)⟩,⟨⟨(R u65 Z832 65),Z3874,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1477 u125 125),Z2283,(R u54 Z2871 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3104 u108 108) u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z3903,Z882,Z882⟩,Z1500,Z2331⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3333,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3975,Z1031,Z1031⟩,Z1614,(R u44 Z2440 44)⟩,⟨⟨Z555,Z3564,Z555,Z555⟩,⟨Z1187,Z4047,Z1187,Z1187⟩,Z1806,Z2630⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u27 Z1384 27),Z4140,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2039,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z916 27),Z3923,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1522,Z2358⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1065 6),Z3993,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1635,(R Z2487 u108 108)⟩,⟨⟨Z596,Z3603,Z596,Z596⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4079,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1892,Z2654⟩,⟨⟨Z758,Z3806,Z758,Z758⟩,⟨Z1417,Z4156,Z1417,Z1417⟩,(R Z2142 u58 58),Z2812⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3247,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3939,Z958,Z958⟩,(R u27 Z1540 27),Z2378⟩,⟨⟨Z448,Z3445,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1685 65),(R u121 Z2525 121)⟩,⟨⟨Z633,Z3645,Z633,Z633⟩,⟨Z1296,Z4097,Z1296,Z1296⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨(R u1 Z800 1),Z3841,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1454,(R u44 Z2236 44),Z2847⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3309,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3957,Z992,Z992⟩,Z1570,Z2412⟩,⟨⟨(R u27 Z480 27),Z3510,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1743 u100 100),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R u70 Z674 70),Z3708,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1339 27),Z4115,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1993 71),Z2738⟩,⟨⟨Z840,Z3878,Z840,Z840⟩,Z1481,Z2299,(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2928 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z3883,Z860,Z860⟩,Z1486,Z2306⟩,⟨⟨(R u71 Z303 71),(R Z3316 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3964,Z999,Z999⟩,(R Z1583 u91 91),Z2418⟩,⟨⟨(R u107 Z513 107),Z3519,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4035,Z1158,Z1158⟩,Z1752,Z2607⟩,⟨⟨Z686,Z3737,Z686,Z686⟩,⟨(R (R u27 Z1347 27) u59 59),Z4120,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2002 71),(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3116 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3908,Z894,Z894⟩,Z1509,Z2336⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3351,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3980,Z1039,Z1039⟩,Z1620,Z2464⟩,⟨⟨Z565,Z3574,Z565,Z565⟩,⟨Z1200,Z4054,Z1200,Z1200⟩,Z1860,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1389,Z4145,Z1389,Z1389⟩,(R u57 Z2072 57),(R u54 Z2767 54)⟩⟩,⟨⟨⟨Z162,Z3211,Z162,Z162⟩,⟨Z937,Z3928,Z937,Z937⟩,Z1529,Z2363⟩,⟨⟨(R Z417 u105 105),Z3412,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1074 6),Z4000,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨Z610,Z3614,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4085,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1904 u69 69),Z2659⟩,⟨⟨Z775,Z3824,Z775,Z775⟩,⟨(R Z1422 u91 91),Z4161,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R (R Z2168 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3262 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z973,Z3944,Z973,Z973⟩,(R u27 Z1546 27),Z2384⟩,⟨⟨Z457,Z3473,Z457,Z457⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2537⟩,⟨⟨(R u6 Z644 6),Z3658,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1303,(R Z4102 u100 100),Z1303,Z1303⟩,(R u7 Z1962 7),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1460,(R u44 Z2241 44),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z870,Z3895,Z870,Z870⟩,Z1491,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3968,Z1003,Z1003⟩,Z1589,Z2422⟩,⟨⟨(R u44 Z531 44),Z3539,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1172,Z4040,Z1172,Z1172⟩,Z1784,(R Z2618 u59 59)⟩,⟨⟨(R u7 Z695 7),Z3750,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1377 27),Z4133,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2011,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3123 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z900 27),Z3914,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1513,Z2343⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z3984,Z1048,Z1048⟩,Z1625,Z2475⟩,⟨⟨(R Z577 u108 108),Z3589,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1216,Z4058,Z1216,Z1216⟩,Z1880,Z2647⟩,⟨⟨(R u71 Z732 71),Z3784,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1393,(R Z4149 u120 120),Z1393,Z1393⟩,(R Z2086 u43 43),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z3233 u59 59) u64 64),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z949 u91 91),(R Z3932 u120 120),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1533,Z2368⟩,⟨⟨Z427,Z3418,Z427,Z427⟩,⟨(R u70 Z1089 70),Z4004,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1655 1),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3618,Z618,Z618⟩,⟨Z1277,Z4089,Z1277,Z1277⟩,(R u54 (R u6 Z1915 6) 54),Z2663⟩,⟨⟨Z784,Z3828,Z784,Z784⟩,⟨Z1428,Z4165,Z1428,Z1428⟩,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2823⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3294,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z977,Z3948,Z977,Z977⟩,(R u27 Z1552 27),Z2392⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨(R u7 Z1130 7),Z4021,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2570⟩,⟨⟨(R u6 Z651 6),Z3670,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),(R Z4107 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1971 7),(R u54 Z2704 54)⟩,⟨⟨(R u65 Z826 65),Z3866,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1468,Z2276,(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3100 u122 122) u123 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z3900,Z876,Z876⟩,Z1496,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z315,Z3327,Z315,Z315⟩,⟨Z1022,(R Z3972 u120 120),Z1022,Z1022⟩,(R Z1610 u64 64),Z2432⟩,⟨⟨(R u44 Z543 44),Z3548,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1181,(R Z4044 u120 120),Z1181,Z1181⟩,(R u44 Z1801 44),Z2623⟩,⟨⟨(R u7 Z703 7),Z3758,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1381 27),Z4137,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2025,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z907 27),Z3918,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1518,Z2351⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3990,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1631,(R Z2484 u108 108)⟩,⟨⟨Z583,Z3598,Z583,Z583⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,Z2651⟩,⟨⟨Z749,Z3791,Z749,Z749⟩,⟨Z1414,Z4153,Z1414,Z1414⟩,Z2126,Z2808⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3237 u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z953,Z3936,Z953,Z953⟩,Z1537,Z2374⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨(R u70 Z1100 70),(R Z4008 u120 120),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1676 65),(R u121 Z2519 121)⟩,⟨⟨(R Z627 u69 69),Z3635,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4094,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2667⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,Z1450,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2844⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3302,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z3954,Z986,Z986⟩,Z1563,(R u107 Z2409 107)⟩,⟨⟨Z473,Z3505,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4026,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R u70 Z667 70),Z3701,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1321 u122 122),(R Z4111 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1978 7),Z2712⟩,⟨⟨(R u65 Z834 65),Z3875,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1478 u125 125),Z2289,(R u54 Z2872 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3106 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z3904,Z884,Z884⟩,Z1502,Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3335,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,Z3976,Z1032,Z1032⟩,Z1615,(R u44 Z2442 44)⟩,⟨⟨Z556,Z3566,Z556,Z556⟩,⟨Z1189,Z4049,Z1189,Z1189⟩,(R u44 Z1808 44),Z2632⟩,⟨⟨(R u71 Z717 71),Z3764,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u27 Z1385 27),Z4141,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R (R Z2060 u100 100) u120 120),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z921,Z3924,Z921,Z921⟩,Z1523,Z2359⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3994,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1636,Z2488⟩,⟨⟨Z599,Z3608,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4081,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,Z2655⟩,⟨⟨Z760,Z3810,Z760,Z760⟩,⟨Z1418,Z4157,Z1418,Z1418⟩,Z2161,Z2813⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z962,Z3940,Z962,Z962⟩,(R u27 Z1541 27),Z2379⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1687 u105 105),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z635 6),Z3651,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1297,(R Z4098 u120 120),Z1297,Z1297⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,(R u44 Z2237 44),Z2849⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3311 u120 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z3958,Z993,Z993⟩,Z1575,(R u107 Z2413 107)⟩,⟨⟨(R u27 Z486 27),Z3512,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3710,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1343 27),Z4116,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u71 Z1994 71),Z2739⟩,⟨⟨Z845,Z3879,Z845,Z845⟩,Z1482,Z2300,(R u57 Z2924 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
