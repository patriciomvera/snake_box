import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136904768684216) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 117657945423896) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 8389369885)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443753096) (lf 1892579)) (node (node (lf 102814874558611) (lf 3473717) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 7583965257) (lf 136905372803273)) (node (node (lf 10805805208) (lf 3375461) (lf 10805805208) (lf 10805805208)) (lf 68723570810925) (lf 119311441748119) (lf 16175194319))) (node (node (node (lf 13423149193) (lf 14020088513050138345532) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402121) (lf 126455112319016) (lf 128104447402121) (lf 128104447402121)) (lf 56630687883331) (lf 1826911)) (node (node (lf 47830433718291) (lf 3211535) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 131956025983066) (lf 1450033) (lf 1450033)) (lf 5436448843) (lf 128108474425541)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 5839151171) (lf 16040878251)) (node (node (lf 15235080355) (lf 3162479) (lf 15235080355) (lf 15235080355)) (lf 1564735) (lf 136903762043033) (lf 62129856946257))) (node (node (node (lf 1204243) (lf 1720444884832075838) (lf 1204243) (lf 1204243)) (node (lf 11611234467) (lf 139650057355316) (lf 11611234467) (lf 11611234467)) (lf 1035941177416278210) (lf 69825364418591)) (node (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 1612349146651181094)) (node (node (lf 14832345237) (lf 3178833) (lf 14832345237) (lf 14832345237)) (lf 34638710399027) (lf 51132995625029) (lf 13429734148748914294828)) (node (node (lf 99517145063587) (lf 3539315) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 104576584825608357357895706) (lf 141303419314353))) (node (node (node (lf 12013723795) (lf 141304358969585) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 1867876) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 193520355475536)) (node (node (lf 7969714099905612644488) (lf 3309863) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538930286613) (lf 14027448519) (lf 132506789404901)) (node (node (lf 12819112095) (lf 3359067) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 119311307415701) (lf 139104396091565)) (node (node (lf 56628003282983) (lf 3473789) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 990912328639266970) (lf 1859763)))) (node (node (node (node (lf 1335443) (lf 8389615675) (lf 1335443) (lf 1335443)) (node (lf 89462576903014139050622984) (lf 131951596797976) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125908377247941) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 113813212455107) (lf 1859747)) (node (node (lf 120407194820755) (lf 3391803) (lf 120407194820755) (lf 120407194820755)) (lf 12819308711) (lf 132505178595529) (lf 9150666052579048063176)) (node (node (lf 6644080675) (lf 3506533) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 122609976631447) (lf 132507192058031))) (node (node (node (lf 147339658756124) (lf 141304224522429) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12027736550504854511682) (lf 6376087583)) (node (node (lf 1252047977422446610) (lf 3326223) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1369155862660497452) (lf 126459138850916) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 6241787981) (lf 130307766132901)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (lf 12416622761) (lf 102157552558725185994768402) (lf 130857723248810)) (node (node (lf 1351717) (lf 3309935) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 136903761928345) (lf 1657386792661942320))) (node (node (node (lf 5570207763) (lf 14093884496544365527102) (lf 5570207763) (lf 5570207763)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (lf 1646665) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 3440925) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 1695823) (lf 128108608643239)) (node (node (lf 2214846491) (lf 3375445) (lf 2214846491) (lf 2214846491)) (lf 34638576115739) (lf 1531274456545771588) (lf 16980517101)) (node (node (lf 125906229436579) (lf 3424633) (lf 125906229436579) (lf 125906229436579)) (lf 6644392003) (lf 122610379350219) (lf 8892402629997261095088))) (node (node (node (lf 7748434236364146507923) (lf 141304291852528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 2064508) (lf 11879686309) (lf 11879686309)) (lf 119311039013061) (lf 193520221159456)) (node (node (lf 7969822190145161560200) (lf 3457321) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 14966972619) (lf 136905372803303)) (node (node (lf 14966579355) (lf 3539291) (lf 14966579355) (lf 14966579355)) (lf 102816351084699) (lf 990910679573217428) (lf 1957999)) (node (node (lf 96218610196643) (lf 3383707) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 6241869901) (lf 3080313)))) (node (node (node (node (lf 1122313) (lf 13946306041455445753914) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1026937276964839618) (lf 139103053766813)) (node (node (lf 117110136316053) (lf 3227913) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 125358687682646) (lf 16040468655) (lf 16040468655)) (lf 13758980291) (lf 55531981545509)) (node (node (lf 981871590655615122) (lf 3178813) (lf 981871590655615122) (lf 981871590655615122)) (lf 12013854871) (lf 131955422773448) (lf 9150666052579047833768)) (node (node (lf 6644129827) (lf 3457383) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 972895731106496662) (lf 16040911055))) (node (node (node (lf 13691617436) (lf 140754468700348) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123400) (lf 116560312827956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211393167559) (lf 8523604047)) (node (node (lf 10671562903) (lf 3227925) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 1062977070778040484)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 14295916691) (lf 1941613)) (node (node (lf 55528894275619) (lf 3441009) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866527) (lf 1117012018962432152) (lf 132507192107217))) (node (node (node (lf 3422773267) (lf 140203773386943) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 131953878499386) (lf 3020251173) (lf 3020251173)) (lf 1477220814650114056) (lf 1144036915530088654)) (node (node (lf 10330428900450345582600) (lf 3277089) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1466531) (lf 7449747535) (lf 131407143526599)) (node (node (lf 2080595991) (lf 3490133) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550600218) (lf 1531274456545656852) (lf 15906676941)) (node (node (lf 125906229502117) (lf 3539321) (lf 125906229502117) (lf 125906229502117)) (lf 15235326147) (lf 121510733373595) (lf 1007715))) (node (node (node (lf 46731190509587) (lf 3195139) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 32437673615379) (lf 3260715) (lf 32437673615379) (lf 32437673615379)) (lf 103915996995733) (lf 16040845519) (lf 136904835915945)) (node (node (lf 8191210140627843104918) (lf 3408225) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 846779546229620890) (lf 1761367) (lf 69826572574799)) (node (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 11953868503918762827842) (lf 68725718605909) (lf 25233924152)))) (node (node (node (node (lf 145140367032329) (lf 1711436586065690716) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (lf 47833655337027) (lf 995415378645057692)) (node (node (lf 954862087250813074) (lf 3260685) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12819226791) (lf 138552827412566) (lf 12819226791) (lf 12819226791)) (lf 14698537163) (lf 1603336999258325028)) (node (node (lf 1286173) (lf 3309887) (lf 1286173) (lf 1286173)) (lf 101167016493206) (lf 6107603027) (lf 15906660555)) (node (node (lf 12013838499) (lf 3195245) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913260) (lf 136903762043093) (lf 140203773452495))) (node (node (node (lf 1433759) (lf 69827243663455) (lf 1433759) (lf 1433759)) (node (lf 1342104577880981547) (lf 126455917625396) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 127007486173379) (lf 52232909938719)) (node (node (lf 118208171532435) (lf 3227927) (lf 118208171532435) (lf 118208171532435)) (node (lf 131953275027624) (lf 139653412798566) (lf 131953275027624) (lf 131953275027624)) (lf 15906480331) (lf 1892455)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 14698569923) (lf 68727060930637)) (node (node (lf 55528894341157) (lf 3359091) (lf 55528894341157) (lf 55528894341157)) (lf 1597507) (lf 51133398278171) (lf 141303419347177))) (node (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 1638472) (lf 7315267629) (lf 7315267629)) (lf 119310502125765) (lf 1144036915261587614)) (node (node (lf 119309428007063) (lf 3227941) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 6375989319) (lf 1071984270166999206)) (node (node (lf 6375596055) (lf 3424599) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 121510330785941) (lf 139104396091621)) (node (node (lf 1026919682631049378) (lf 3375485) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 14161633475) (lf 120410684874907) (lf 811059))) (node (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 136352864600136) (lf 3288719403) (lf 3288719403)) (lf 7969930299079227113608) (lf 15504023779)) (node (node (lf 10404368998033204142098) (lf 3309873) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 5436465225) (lf 132506789388457)) (node (node (lf 1297054836638056472) (lf 3514795) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064504349) (lf 1540282755446358038) (lf 13503521126143398363182)) (node (node (lf 15503515811) (lf 102264782405656) (lf 15503515811) (lf 15503515811)) (lf 117111478853827) (lf 6241820749) (lf 136904835801273))))) (node (node (node (node (node (lf 548883) (lf 1153058409375531192) (lf 548883) (lf 548883)) (node (lf 31339370061863) (lf 119856968712216) (lf 31339370061863) (lf 31339370061863)) (lf 117111747322053) (lf 68725718556749)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 125358553464916) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 15504007363)) (node (node (lf 120407060603027) (lf 3506485) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163456660) (lf 12396716465226540220488) (lf 136905372803241)) (node (node (lf 1335331) (lf 3391845) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 122610110881991) (lf 16175194287))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 56630687948871) (lf 6376087639)) (node (node (lf 47830836387863) (lf 3244303) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 136354072559706) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 5839151123) (lf 16040681643)) (node (node (lf 12013887651) (lf 3211631) (lf 12013887651) (lf 12013887651)) (lf 69823216705583) (lf 136903762026697) (lf 1657386792662171728))) (node (node (node (lf 1543675923) (lf 1720444884831944766) (lf 1543675923) (lf 1543675923)) (node (lf 12550774955) (lf 1523770) (lf 12550774955) (lf 12550774955)) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 18143619768341) (lf 3195163) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 1612345298024710182)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 51132995624981) (lf 13429788193594314162220)) (node (node (lf 125905424130211) (lf 3252619) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 104576584816600607743361050) (lf 141303419117745))) (node (node (node (lf 14161207443) (lf 141304224751857) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 1884262) (lf 11611234469) (lf 11611234469)) (lf 128107668906183) (lf 193520355475488)) (node (node (lf 7969822190145161576596) (lf 3326247) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661720085) (lf 14966989007) (lf 136904835916005)) (node (node (lf 14966595743) (lf 3391835) (lf 14966595743) (lf 14966595743)) (lf 105015911276715) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 56628003266595) (lf 3506557) (lf 56628003266595) (lf 56628003266595)) (lf 55530236715075) (lf 999919527894007962) (lf 1728691)))) (node (node (node (node (lf 1597587) (lf 8523833435) (lf 1597587) (lf 1597587)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 954875284611965122) (lf 139103053766869)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 120410416455883) (lf 1876069)) (node (node (lf 120409073901723) (lf 3440955) (lf 120409073901723) (lf 120409073901723)) (lf 12819308695) (lf 132505178579145) (lf 9150666052579048063144)) (node (node (lf 2886000675) (lf 3359079) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 122609976533143) (lf 140203907735759))) (node (node (node (lf 1417373) (lf 139104127525053) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 102266661453876) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113812943986883) (lf 6376054863)) (node (node (lf 87421443301523) (lf 3522835) (lf 87421443301523) (lf 87421443301523)) (node (lf 1369155862660481064) (lf 131956697071716) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 7315529805) (lf 128108474179749)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (lf 12416622745) (lf 14430150867) (lf 130857723052202)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 1117012018962530504) (lf 1657386792527724592))) (node (node (node (lf 1812127763) (lf 141304358887647) (lf 1812127763) (lf 1812127763)) (node (lf 12550758563) (lf 119859250413626) (lf 12550758563) (lf 12550758563)) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 10330428900450345598996) (lf 3178785) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12148170915) (lf 5436465227) (lf 131407277777095)) (node (node (lf 2214846487) (lf 3391829) (lf 2214846487) (lf 2214846487)) (lf 94902964506261946789871642) (lf 1531274456545771540) (lf 16175177933)) (node (node (lf 99517413531813) (lf 3449251) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 122610379350171) (lf 9445818464107209818288))) (node (node (node (lf 1220629) (lf 141304157634800) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 2080894) (lf 12685025453) (lf 12685025453)) (lf 128107132035269) (lf 1859683)) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 16040714443) (lf 132506789404873)) (node (node (lf 12819095703) (lf 3342685) (lf 12819095703) (lf 12819095703)) (lf 855787295844221098) (lf 972894631594852500) (lf 69826572574823)) (node (node (lf 11342766243) (lf 3408255) (lf 11342766243) (lf 11342766243)) (lf 55530505183301) (lf 8389369947) (lf 25233924152)))) (node (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 1026937276964864197) (lf 139103053717709)) (node (node (lf 117110136348821) (lf 3178765) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 126458199326806) (lf 11745452199) (lf 11745452199)) (lf 14698520779) (lf 59930162274341)) (node (node (lf 981886983952629915) (lf 3277117) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819161239) (lf 131955422757064) (lf 9150666052578913616040)) (node (node (lf 87650737709102135901454371) (lf 3506535) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 999917878962077846) (lf 16040911023))) (node (node (node (lf 385055) (lf 139104060407996) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 117659824472116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486189767) (lf 8523603999)) (node (node (lf 118208171548823) (lf 3277077) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 14698602707) (lf 68727060930661)) (node (node (lf 29140078370853) (lf 3457393) (lf 29140078370853) (lf 29140078370853)) (lf 17114325167) (lf 1117012018828214424) (lf 141303419363561))) (node (node (node (lf 5570256915) (lf 140754603065566) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 136351925076026) (lf 7315234859) (lf 7315234859)) (lf 1477224663142154248) (lf 1004422578034032798)) (node (node (lf 119307280507029) (lf 3359011) (lf 119307280507029) (lf 119307280507029)) (lf 1466515) (lf 5302214727) (lf 131407143526567)) (node (node (lf 4228112411) (lf 3539285) (lf 4228112411) (lf 4228112411)) (lf 94905178115550791936065562) (lf 119311307530437) (lf 15906676909)) (node (node (lf 810742502202319010) (lf 3187075) (lf 810742502202319010) (lf 810742502202319010)) (lf 13624729795) (lf 122610245066955) (lf 1007699))) (node (node (node (lf 46732801122323) (lf 3219847) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 119311039013001) (lf 6913024067)) (node (node (lf 50031738740763) (lf 3309867) (lf 50031738740763) (lf 50031738740763)) (lf 99517816152213) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 1318945) (lf 3440993) (lf 1318945) (lf 1318945)) (lf 855786745484361882) (lf 52232641470535) (lf 69826572574767)) (node (node (lf 15503532199) (lf 3539327) (lf 15503532199) (lf 15503532199)) (lf 11953940561512800755778) (lf 51133398294557) (lf 141303956185305)))) (node (node (node (node (lf 110512261243017) (lf 1711436586065690684) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222823) (lf 117659019165736) (lf 101716705222823) (lf 101716705222823)) (lf 47834058006599) (lf 1135028616763703452)) (node (node (lf 954862087519248530) (lf 3293453) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16040452263) (lf 139652339056726) (lf 16040452263) (lf 16040452263)) (lf 14698504387) (lf 13134568224772871192612)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (lf 104465954029718) (lf 5704933443) (lf 15906660523)) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (lf 1135011022429913244) (lf 119311441764505) (lf 140203773452463))) (node (node (node (lf 1695903) (lf 69827243532351) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 131953475846196) (lf 102816082665643) (lf 102816082665643)) (lf 127008023044291) (lf 69825364451407)) (node (node (lf 14429642899) (lf 3277079) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 136355548954736) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 61029808365639)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 14698569875) (lf 68727060930605)) (node (node (lf 10773132750418941878306) (lf 3391859) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 4765294659) (lf 104576584825608357357961290) (lf 141303419347153))) (node (node (node (lf 12013707411) (lf 140203706269886) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 1736788) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 6376104017)) (node (node (lf 119307280490633) (lf 3309861) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834789) (lf 7449731143) (lf 1044962122311188646)) (node (node (lf 6375858207) (lf 3473751) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 117112149942421) (lf 132507057823949)) (node (node (lf 1026919682631073957) (lf 3391869) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 15235375299) (lf 999920078253867210) (lf 679987))) (node (node (node (lf 46732801187861) (lf 3293443) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 1876195)) (node (node (lf 87421711769747) (lf 3375413) (lf 87421711769747) (lf 87421711769747)) (lf 846777897163571364) (lf 7583965263) (lf 136904835899593)) (node (node (lf 88521357631641) (lf 3195235) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860085) (lf 1540278906820018198) (lf 13503584177088541343790)) (node (node (lf 15503581351) (lf 1245208) (lf 15503581351) (lf 15503581351)) (lf 125907571876035) (lf 8389369941) (lf 140754200363224))))) (node (node (node (node (node (lf 548899) (lf 8523849851) (lf 548899) (lf 548899)) (node (lf 31339370061861) (lf 125354526933016) (lf 31339370061861) (lf 31339370061861)) (lf 125907840344261) (lf 68725718556701)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 126458065109076) (lf 4228243495) (lf 4228243495)) (lf 50033081278531) (lf 15504007331)) (node (node (lf 120409073885339) (lf 3522869) (lf 120409073885339) (lf 120409073885339)) (lf 12416606375) (lf 114912858317001) (lf 132506789159081)) (node (node (lf 2617548835) (lf 3424613) (lf 2617548835) (lf 2617548835)) (lf 11658617006051033448476) (lf 122610110881943) (lf 140203907735783))) (node (node (node (lf 630813) (lf 141304224653533) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 136350717116456) (lf 128105521160357) (lf 128105521160357)) (lf 12027664488512367419458) (lf 6376087631)) (node (node (lf 47830836371475) (lf 3260687) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695672361) (lf 138553095848026) (lf 62125695672361) (lf 62125695672361)) (lf 7315497035) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 6107586627) (lf 15235375275)) (node (node (lf 15235113123) (lf 3244399) (lf 15235113123) (lf 15235113123)) (lf 69823216705567) (lf 119311307448473) (lf 1657386792662171696))) (node (node (node (lf 1812111379) (lf 14093884496544365527102) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 1035945575865450695) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3244315) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 1612349146650951718)) (node (node (lf 8117414157133615939732) (lf 3195219) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487979) (lf 46734814781461) (lf 13429788191944442740780)) (node (node (lf 99517413499043) (lf 3375481) (lf 99517413499043) (lf 99517413499043)) (lf 5570617411) (lf 104576584825607806998102042) (lf 9445818464107210014928))) (node (node (node (lf 12013756563) (lf 141304291885304) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 1966192) (lf 12684992683) (lf 12684992683)) (lf 119310502125705) (lf 1585318752055590944)) (node (node (lf 7969822186296669536392) (lf 3408169) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782372) (lf 16040730831) (lf 128108608659657)) (node (node (lf 10671579287) (lf 3440987) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 990910679573217476) (lf 139104127590573)) (node (node (lf 1324083581899038754) (lf 3539325) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 46734412128323) (lf 1810525) (lf 15168323762)))) (node (node (node (node (lf 1597603) (lf 8523833403) (lf 1597603) (lf 1597603)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1026932878649893058) (lf 121510733455517)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 13893214411) (lf 59930162520133)) (node (node (lf 120409073868947) (lf 3506491) (lf 120409073868947) (lf 120409073868947)) (lf 12416508055) (lf 114912791199944) (lf 8855486620552901755048)) (node (node (lf 3422871587) (lf 3408231) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 999917878962176198) (lf 140203907735727))) (node (node (node (lf 1679517) (lf 140754468831452) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 1474612) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118210990497987) (lf 8523604055)) (node (node (lf 10268893331) (lf 3178773) (lf 10268893331) (lf 10268893331)) (node (lf 97318524526761) (lf 136354743648356) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 130307497435301)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (lf 16711622837) (lf 14698586323) (lf 129757540335786)) (node (node (lf 55528088969251) (lf 3375473) (lf 55528088969251) (lf 55528088969251)) (lf 17114325179) (lf 977398781112287384) (lf 132507192107241))) (node (node (node (lf 3422740499) (lf 141304358887615) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142154308) (lf 140202699579599)) (node (node (lf 10330428896601853558792) (lf 3211553) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12148170899) (lf 5436465223) (lf 131407277777063)) (node (node (lf 4228128799) (lf 3424597) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 1531270608053633044) (lf 16175177901)) (node (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 121510733439179) (lf 9445818464106941382832))) (node (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 116561655005256) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 50029859676187) (lf 3195179) (lf 50029859676187) (lf 50029859676187)) (lf 11363464596172608667668) (lf 14966972615) (lf 132506789404841)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (lf 855787295844221082) (lf 990909030104334484) (lf 62129856897103)) (node (node (lf 127004935774371) (lf 3441023) (lf 127004935774371) (lf 127004935774371)) (lf 55531042054213) (lf 6241869853) (lf 25233924152)))) (node (node (node (node (lf 145138219417609) (lf 68727732019261) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716168335525) (lf 1376296) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 139103053717661)) (node (node (lf 810733705035423890) (lf 3195149) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 131955757547606) (lf 12819226795) (lf 12819226795)) (lf 120410416439491) (lf 1603340847750594628)) (node (node (lf 981886983818403986) (lf 3309885) (lf 981886983818403986) (lf 981886983818403986)) (lf 104465954128038) (lf 1728595) (lf 16040960203)) (node (node (lf 11208532131) (lf 3539303) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 999917328870719638) (lf 17114718415))) (node (node (node (lf 647199) (lf 1153060608667254972) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 119858847760436) (lf 1400875) (lf 1400875)) (lf 127008023060679) (lf 52232909938767)) (node (node (lf 14429659287) (lf 3162391) (lf 14429659287) (lf 14429659287)) (node (lf 97318457409704) (lf 136354877866086) (lf 97318457409704) (lf 97318457409704)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 14430134467) (lf 62129722662989)) (node (node (lf 55528357437477) (lf 3482023) (lf 55528357437477) (lf 55528357437477)) (lf 17114325151) (lf 1794139) (lf 141303419363537))) (node (node (node (lf 82814444134824463330082835) (lf 140754603065534) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 138550948364346) (lf 3288703013) (lf 3288703013)) (lf 1477224663142137864) (lf 1144036915530088606)) (node (node (lf 101715094462601) (lf 3522851) (lf 101715094462601) (lf 101715094462601)) (lf 12550824099) (lf 6375989323) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3359063) (lf 6375596059) (lf 6375596059)) (lf 94905178124557991190806554) (lf 119311307530389) (lf 16980484301)) (node (node (lf 1026915284316102818) (lf 3219847) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14161600707) (lf 122610245066907) (lf 1007667))) (node (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128107668906121) (lf 6913024035)) (node (node (lf 50031738707987) (lf 3178801) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447589) (lf 1712209) (lf 136905372803301)) (node (node (lf 2214846489) (lf 3473761) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 1540282755446358086) (lf 69826438291535)) (node (node (lf 11745419427) (lf 92369177608216) (lf 11745419427) (lf 11745419427)) (lf 11953940565911115702338) (lf 68725718605901) (lf 141303956185273)))) (node (node (node (node (lf 11275534473) (lf 1711436586065559612) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335497) (lf 119858042454056) (lf 101716168335497) (lf 101716168335497)) (lf 56630151028807) (lf 1135028616763637916)) (node (node (lf 954862087519273109) (lf 3326221) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (lf 104465551376534) (lf 5704933395) (lf 15906463915)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 1135011022429847708) (lf 136903762043081) (lf 9372026984762097385646))) (node (node (node (lf 1695919) (lf 69826438225983) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 136351522422836) (lf 11745468587) (lf 11745468587)) (lf 127008023109831) (lf 69825364451359)) (node (node (lf 14429708439) (lf 3326231) (lf 14429708439) (lf 14429708439)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 61029808365607)) (node (node (lf 14832378013) (lf 3260747) (lf 14832378013) (lf 14832378013)) (lf 1116994424494424216) (lf 8043744303020015894674) (lf 68726792429645)) (node (node (lf 10773348923201055662114) (lf 3424627) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 5033730115) (lf 104575551798932480008470554) (lf 141303419347121))) (node (node (node (lf 14161191059) (lf 141304359002361) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 1753174) (lf 7315234853) (lf 7315234853)) (lf 110514274869385) (lf 6376103969)) (node (node (lf 119309428007061) (lf 3162407) (lf 119309428007061) (lf 119309428007061)) (lf 33538661834773) (lf 7449862223) (lf 1071984270166769830)) (node (node (lf 10805829787) (lf 3490135) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 121510599237829) (lf 132507057823917)) (node (node (lf 1368103) (lf 3416479) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 999920078253867162) (lf 1666398938913718322))) (node (node (node (lf 10182836931263069331474) (lf 3326211) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 139651399532616) (lf 4228259887) (lf 4228259887)) (lf 8560262138234951729288) (lf 15369789635)) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163571348) (lf 5436448841) (lf 136904835899561)) (node (node (lf 10805821596) (lf 3228003) (lf 10805821596) (lf 10805821596)) (lf 68723570860077) (lf 1540282755446259734) (lf 16175194343)) (node (node (lf 1035923583082487970) (lf 109961363914776) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 117111747289283) (lf 6241820701) (lf 140754200363192))))) (node (node (node (node (node (lf 141841429446674) (lf 8389615707) (lf 141841429446674) (lf 141841429446674)) (node (lf 31339370061833) (lf 126454038577176) (lf 31339370061833) (lf 31339370061833)) (lf 125908377215173) (lf 105181121517887267174711324)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 1486230763086635074) (lf 1859779)) (node (node (lf 102815008776339) (lf 3359035) (lf 102815008776339) (lf 102815008776339)) (lf 12416606359) (lf 132505178595533) (lf 136904835670185)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (lf 11658900734477227884572) (lf 122609976631495) (lf 132507192058063))) (node (node (node (lf 630829) (lf 141304224653501) (lf 630829) (lf 630829)) (node (lf 128104447385737) (lf 138549740404776) (lf 128104447385737) (lf 128104447385737)) (lf 12027736546106405347394) (lf 8523604059)) (node (node (lf 1252017190694215698) (lf 3293455) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1369121227842879528) (lf 139652607492186) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 5436448837) (lf 130307766132933)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 6107586579) (lf 130857723248842)) (node (node (lf 8338730055520019054755) (lf 3285391) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1432179320012783646) (lf 136903762026649) (lf 13577312605488510795824))) (node (node (node (lf 3422724115) (lf 1720444884026638398) (lf 3422724115) (lf 3422724115)) (node (lf 11745452195) (lf 116560715481146) (lf 11745452195) (lf 11745452195)) (lf 1035945575865442498) (lf 122610245099679)) (node (node (lf 31338296188951) (lf 3277083) (lf 31338296188951) (lf 31338296188951)) (lf 1482931) (lf 8707854109071898132676) (lf 131407277777123)) (node (node (lf 1302559) (lf 3227987) (lf 1302559) (lf 1302559)) (lf 33539064487963) (lf 51132995510293) (lf 16175177957)) (node (node (lf 125905692565667) (lf 3408249) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 122610379350227) (lf 9445818464107210014896))) (node (node (node (lf 14161240211) (lf 141304291885296) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 2031736) (lf 15906218155) (lf 15906218155)) (lf 128106595147913) (lf 193520355377184)) (node (node (lf 7969822190145161576584) (lf 3424553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 13893198023) (lf 128108608659625)) (node (node (lf 12819095707) (lf 3490139) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 8117540287063797563540) (lf 9298240007367613317292)) (node (node (lf 1324114368627269666) (lf 3359103) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 55531042021443) (lf 6241869909) (lf 2039929)))) (node (node (node (node (lf 13020446866) (lf 8255135803) (lf 13020446866) (lf 13020446866)) (node (lf 10920724719606218145800) (lf 139648178307096) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1026937276696404162) (lf 139103053766861)) (node (node (lf 117108525703317) (lf 3211529) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 837756402579759250) (lf 3522875) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819259543) (lf 131955422773452) (lf 9150634525732254580904)) (node (node (lf 6644097059) (lf 3424615) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 999917878962176150) (lf 17114718439))) (node (node (node (lf 1679533) (lf 140754468831420) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 109963242962996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007083520195) (lf 6376054815)) (node (node (lf 118207768879251) (lf 3195157) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 138553766936676) (lf 132503030849709) (lf 132503030849709)) (lf 7315497029) (lf 1062977070778040516)) (node (node (lf 85837127663781805736280084) (lf 3375433) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416524441) (lf 14295916739) (lf 130857051963562)) (node (node (lf 29140078338083) (lf 3408241) (lf 29140078338083) (lf 29140078338083)) (lf 140200551866543) (lf 1117012018962530456) (lf 141303419363565))) (node (node (node (lf 5570224147) (lf 141304358756543) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 12101424440460528091144) (lf 140202699579551)) (node (node (lf 10330428900450345598984) (lf 3244321) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1532083) (lf 6376005711) (lf 128108608413863)) (node (node (lf 6375612447) (lf 3473749) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665754) (lf 12544200348022960848916) (lf 16980484325)) (node (node (lf 125906229469349) (lf 3506553) (lf 125906229469349) (lf 125906229469349)) (lf 14161584323) (lf 121510733439131) (lf 9445818463007429755056))) (node (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 119310502109321) (lf 6778806339)) (node (node (lf 50031738724379) (lf 3244331) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 16040714439) (lf 136904835915977)) (node (node (lf 14966841503) (lf 3375457) (lf 14966841503) (lf 14966841503)) (lf 855787295844155546) (lf 990910679573102740) (lf 62129856897071)) (node (node (lf 11745435815) (lf 3473791) (lf 11745435815) (lf 11745435815)) (lf 55531042086981) (lf 51133398294605) (lf 25233924152)))) (node (node (node (node (lf 145140366901257) (lf 68726792364093) (lf 145140366901257) (lf 145140366901257)) (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 43435608825923) (lf 1135028616763703500)) (node (node (lf 954848893111279762) (lf 3244301) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 136353804124246) (lf 16040452267) (lf 16040452267)) (lf 13893198019) (lf 1603340847750594596)) (node (node (lf 981886983952621714) (lf 3277119) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465954128022) (lf 5839167571) (lf 16040960171)) (node (node (lf 11476967587) (lf 3178861) (lf 11476967587) (lf 11476967587)) (lf 851282596235411612) (lf 119311441764553) (lf 17114718383))) (node (node (node (lf 148439304618014) (lf 2089087) (lf 148439304618014) (lf 148439304618014)) (node (lf 1342097980676988962) (lf 125356405981236) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 118211393151171) (lf 69825364451415)) (node (node (lf 10671546515) (lf 3211543) (lf 10671546515) (lf 10671546515)) (node (lf 131953275027628) (lf 138553901154406) (lf 131953275027628) (lf 131953275027628)) (lf 14832738507) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 14430134419) (lf 62129722662957)) (node (node (lf 55528894308389) (lf 3506545) (lf 55528894308389) (lf 55528894308389)) (lf 1144019321196232862) (lf 52233044189267) (lf 141303419363505))) (node (node (node (lf 10134659219) (lf 140754602934462) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 139650460008506) (lf 4094042157) (lf 4094042157)) (lf 114912455614661) (lf 1144036915530023070)) (node (node (lf 119307280507017) (lf 3178789) (lf 119307280507017) (lf 119307280507017)) (lf 12550824083) (lf 7449731147) (lf 1071984270166999238)) (node (node (lf 4228112407) (lf 3408215) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 121510330785989) (lf 16980484269)) (node (node (lf 1026919682362613922) (lf 3342715) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 15235342531) (lf 122610245001371) (lf 811091))) (node (node (node (lf 46731190542357) (lf 3260675) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 131954818023496) (lf 1433647) (lf 1433647)) (lf 8560262142083443769540) (lf 13060754226330580041762)) (node (node (lf 10404224882845128286226) (lf 3211569) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 5436465229) (lf 132506789388489)) (node (node (lf 2214830105) (lf 3490145) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 12617996332616565440534) (lf 69826438291503)) (node (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 112713432342723) (lf 68725718605853) (lf 141303956054201)))) (node (node (node (node (lf 13423018121) (lf 14020088513050138345532) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 56630687899719) (lf 1135028616360984732)) (node (node (lf 1237015) (lf 3162383) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 126458467762266) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 130307766132963)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 6107619411) (lf 16040878283)) (node (node (lf 12013854883) (lf 3342701) (lf 12013854883) (lf 12013854883)) (lf 1135011022027194524) (lf 119311441666201) (lf 1974385))) (node (node (node (lf 13825851550) (lf 1720444884832075870) (lf 13825851550) (lf 13825851550)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 963883583378350274) (lf 69825364418639)) (node (node (lf 963857191877664914) (lf 3490073) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 1612349146651181126)) (node (node (lf 12684861589) (lf 3342667) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 1744981) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 3506547) (lf 95119098552483) (lf 95119098552483)) (lf 5570601027) (lf 104576584825608357357961242) (lf 141303419314385))) (node (node (node (lf 10403111059) (lf 141304359002353) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 1785946) (lf 7315365933) (lf 7315365933)) (lf 119311039013063) (lf 6241787937)) (node (node (lf 6789122479188201341064) (lf 3211559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 14027448523) (lf 1071983720075411622)) (node (node (lf 10805829783) (lf 3539287) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 121510599237781) (lf 139104396091597)) (node (node (lf 56627600613411) (lf 3441021) (lf 56627600613411) (lf 56627600613411)) (lf 1613893) (lf 999920078253801626) (lf 1859795))) (node (node (node (lf 10182981046451145187346) (lf 3350935) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443769480) (lf 15369789603)) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (lf 828761849185206420) (lf 7583965261) (lf 128108474212521)) (node (node (lf 10805821592) (lf 3309923) (lf 10805821592) (lf 10805821592)) (lf 68723570860061) (lf 12617996332616565440534) (lf 17114734831)) (node (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 125907840311491) (lf 8389369933) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18b441f48218a2e17ec2a58c1910412b5e56b898499bb0cb466dc2c705f5336628087a299af14043d54cd5883e1b0a669c7690d8133461f58694999f0f8c20c8450999b17f4665c51b0a3a2bba664c6e910c61ff2663c00711be21c64ea887095eb2bd401b4cc580ea0b9a5e6c0791799330e0ee86c0998306a43988b4e997f1bcc36b4893912600a256ccad9139132f628b8cbb80f2152a65cc3ed0d2921be160886d90de21b265bc41f0ae932d63f480791967273c5cb854a996301e41734caf87da1a544c38548979314cc5e44cad806e1de4453896d135132ae4e9893687370f3425a841087330e6c01583989953065418682fe994f14b42ee4ca5906220bc30a8be6994707cc1184ca1897e12ec3574c9f83ee1b6264ecb390939326e260840a993313042084c978f121f3264ac6790d65324e190801301a1324654d85991519323e2c7845f0b292c063088b0098a710cc36b48fd98a623f25d7c59b175d32360ee820c99172cc43f44c8983d60c624a5c7e3062d22064a58881190f271c3f44c85901a320e605884299032f7c3f44935936a24d263fc1cb18fb0b1c17f4c7b8e621aba63cc2c9161931de0ee86de98eb07e418c4c738c46198a638cb8b138d31be137803098db20c4635c82f18d318445744c6786661ffa632c3390ffd318e19c87fc98c31a0436b4c5f9716154262ec1dd0631316e40c8c599702276262bc5a1100131563bf8b3a98a727744724c518c5a3034627cb630ae931364e5895898972c542ba4c4993d22552584cb09107d311e0ee8b58988b1c0c4334917806e0e9c45289a7122d310e0ee86c49883107c35f4c3f8a5a1f9261ec67b0fc930ee0e786f90cf61d1c3584bed916a274c46548a9899e2fb243fc03710fe22a261cc37b069d30de2808666986b262c4f4892e98671f843944c31821a178a617c94b13ba25c2616c7db0a9930ae1e5844098530cb44004c27871a20ca612c75b0061308e3ba883e91cf272c4734c2182de0a641db4c1f972a2d4260ec4070d5d2f9e3af8be698372b5c47f4c1995ae253260bc76b182b19b435f4c138cda1b0a608c66d0ed61b02607c1f30db12c761678b1c981b18b44214c0b93ce302644589c50fd1301e3268c058f32214a601c4350dad30060f98b9897ff20fc5fecb8112dd2e9642a8ba510ad2fee265848697f30a6401f4883910625ca584cb0913cd2fde37487fa97eb105435f4bf3865a1ffa443c887139e1fb25f8c63117df199c5f6c4d1107d2fae4ee88fc97d32e7441f498393ba260a5f3c761006122fe4bc88be970b1fac3b58b8497cb1c043fd4be3880615925f0c7eb17bf220c4e448c193a623025eec70717112f6e42184dd10812f66164836c914300dc07c88a1118727544614bd78e662d3a5eac57509b620fa5e9c38d06d92f4659686c0979f10240184bcd8a2e1532474c2c7065a0c5a442c88511d12f2e3ee88fb13d226e25e4c643178f12642f14bc587fa15925e1c76500612f0644589e7107d2efe3c28854977b10ec2ca4bbb8fde2ee640e8bb7938e2ed64ee89da976716644004bb18b321ffa5d7c52b0b212eb6440898c9757189c4214ba98c8e16525d3cb2f05c9241624d85e2911322244824ba58c9e2e8e3c6803e9743252c4408b9f938e1fb25cecb830fd92e6e3f789c713ba23f41744b99858e0ca418c4b97910e25425cac54d130f261c4da894e97270ba45c8c951171f25e44814b8d92622e2e4ee894a97130cdc4004b87963624025c2c841170727145c0c9e913cd2dfe35f8b7d96aa27125bdcb310fdd2de64e489cb13612dde322859490f321e407c4b758bd620725b9c41d0d7d2dc6336869896df0d34483c88b120d2db644589c50fdd2dae21a8b5a96d31b8c3fd4b678e9e20ba5b2c5a30ff52d8e4ac89cb13d92d8621a86da96bf228c495c9c312552d7628f8635084615d25adc52b0b2e1642597c7ef11e32cbc47e4879918e21e4478823696b30b1c196831896af0af41bd82e496ab27a44c54b53898200c25a8c3ed0d312d3e3368696969b050c30e84b7098a1cb259cc4b716712d2e29585990b1d2d2635986b109861d740184b478d661ac4261840a968b13bc59e4b438f3613bc01f4b4184961cba59fc77d0e5d2cf614e803e967721844294b39897220b21afc7e306be177259bc3b1075e00fa59ac67f0fc92cce3c5885f10a52cc64c18b2f93ba271a596c9b513212cae035854a965306a435a4b278762193c42d4b258a621f92591c14306d92c861b6816f0bb92c7e08685dc963b0eb41b64b1b910a261a58cc7d3162f0fb42a44b1596122552589c3ad10b12c461d6885a961f0b3c1b64b0d8d021f92585c0730a952c264458948960f1ad435786fd03a52c1644589550ae92c0e0ee831c95db001c0dc8aec9603183c0184aff87222ba257ec7290e5e09cc25c803095f70eb41b54af9859e0daa57bc85d10ad2bd64508895805221ce439889490db21b40034af38d0e126c3964af180f62bbe0038aed805221b44e9889295d7227c4e9894095d31d5c3aa803095cf126432485da95cb1f845664ae3886a1632570c42b15bf12541ee4add800e00dc43889d511412b6e450803695b3206456bc88313bd2b563ee87eb137227a44e24ad387a20f343934ad1865e039a567c0b50b212b360f986da9597070417f4ac9812215aa563c1330061) (q (ReplayFast.packedGroup 6 0x3882754c1430c3e3a9e017839e9d4b12642ed4ea3887a1b7a750c4990e4d3a7e3e384e50f9d3a7622587a29d37126434087910e4d3a6624c84f29d173a2c3f64e978e2e1ac274acb9d1b993a4e38e85e091ff272c47f4e91839a1ac2747c9a90ef13a363a88727096a1aba745c9db138d3a2609b836c9d0f05a41b64e858a3e29fa741c06d01953a063a5874d006139fe574882e9cfb090c1b5489f913e00da73dc48d0e4d38ce20f8e329cf3130435a4e7788a611541dd83f49ceb1804739c383103939c631988429cdf01d41c182e69cdb04ac173489b805225b444d4e6b8c6e147c2ba4e698fae1a52733cc811361399639886b49cc717ac54049e78a02279c6e64e2d926a114a4ddce2d0f4526d6402881a90e321c40034873854e00a443988f6932327344da8991138e27744dd866d0d7e1f741e28424986730cc1b549239386248a490c9d51241398638387fc90071c1c2d488029cbf0164099809a9cbb065c0ec4e5b8036037a72cc01b0b52039a72bc8070bd6206272ac5e50cc5276e4ee89db1035394e3c7885a9ca31c1c2ce880295d7140c57580369c9f092c1b54e4d85920daa725c3df0d3139261fd86ae9c8f191442d4e458542390e0ee82289c8314cc3f24e3f82e6199a5becb7d0fd138ce71986be9c7b1bf43fe4d578f46262e6ab898a9c771c1c6954e398e0e200271bc49707b938d628f8a809c671f5c2bd4e318a161f22717c7a51c5b206c715cbb5135d38a620286ae9c4f0dcc1b5813515f930963a787288ebb1d74612492793a6249a712c78f1509388e34b869d0cde0fc2710c1f30629387e0fc831c9c3b14b43058831194e386e2ed8273026a386659c80309c2f19e421986da9c2b05ac0b78b4a9c27107c3f48d0b0af936ee4ef89730c0236ec40e4ce58d0a3392683c2cf0fca0dac1b883ab1a0d38461d58b449c1f1f545d34e0d8c2a184c0184e0b899a15d2704c02d005e0e5a4a5c333016a252c07384671c0e1ffa4a5c13902fa058c0b0894b0b1d381e2c885930fc60c5c18c884f184138160b783b69c071fac5be86c29c030bfc17d813f012d37ee25f850c995f19b46574def8e0633c25d2cdef10c22e941d98dfa9bff26ec3ee4dfd889619826fdcdef1bed37e60e186b09bef0ed401f4df58f1a0ebc42a4df38e0637c619887fc9bdf19345994ded8f1a0ecc42a4deb948e29145258de98a322c5a5f2c59d17c9379e37a86b69bcb09ac1cb4de38a5616642b44de1807e0ed432788569bb706dc6ed8d369bbf05ac2ca4ddd826a17825d6c7dd175a1afa44fc9d3113d376e5c382e49a331f7468c8574981321ac42949a193a626824aacc0912a9376615e82e4930f15244c386989baf0fb46eac44d171a15226e9c7370d2d374642e88529b9f21843fd4dcd900a337a6e5c805103137260ee86c29b8f0b1c17e4dc58b9a1f924a6c9cb129a15226e1c73307da20646e0cc190a9136fe4e5894c86d30da43f24985939626126dccdb913dd36f639285e29ab320143998c171ab22062499c9cb126535be2cb8d6e9b7704943314db9965a1afa6dbc72506e536d6169810e9b671e3c4294db18cda1ccc65c4daf859e1f926d6c7690e5136ae1f685509b5306dc1744da7883e36962ba86bf1b472cb44ad4b6d96da262a6d0cc171a46210a6cfcc171a4620fa56cc73315b125664ac89de9b3b0dd45dc4d9b87420c526ccc415189d25664e589590ae9365e28f8cb6936726d44d94d95883e364e280844c9b230b243f24d8f87be36363f48c710a91362e16687e49b131bdc60e4d878c4e202c6a44d858a5616325c7c679039e1b9c359495192a22e3c1734d83883e30526c0c76b083e313c41f453d8012003429e48a3914600da56ccad90fd12dfe5bf87e89aff2edc3f44d7d8946121a6bdc6e10d5d24de4e98937090d35e601b88a5134e22ec0534d778eb2338a6bac3c3090d35ce16387e49ae30c943f6497792f225da6b7c52b15c535b63bf885a9ad72edc4114d698d5e1b2c1ee4d678e661a526b2c09f0af9358e404837b103935861d688549abf31244b74d5d8ed620fa6adc7eb0e662b626accb5513b1279e3d189e71aaf27a44d64d558f3a1c9a6a9c09101d1354662c881c9a9f2b643f54d4d97c2277a6a5c76b1a93302c41f4d478cc620746a2cbb512e1350e19980e696831a245a04d4181d616fa69fc731105d33ee20a8cfa9a7301ac69c4d3d81160c0269dc0b5175d34e61ef856a9a6f06dc5a74d358e420dca699c5a118c934c610087a49a5f1cc434a4b5f96be00da696cd2711061fa2695c59d100134a603c82e89a4f14043304bad975a26ea692cb090a95348e4f6898f9396263a690ccb30fdd347e34087269a3b02d40734d1b883e222e280857512aa222c4b7866081b3037406c80689a33255c4ee89ba962b145c20f83ed0aea2c542a44d17858e272633c87e49107220c4e44d158742210a689c375103934460db82ec9a1f06dc5b84d0d92aa222c4b786629a1731244e24d09974233ba683c0670221221e2bc888712b93416445809f12aa15e2681c7690f9134061ba82e499ff145c2a44cfd83361f9267dc7690d7d33e61988ca299ef14ec0874cf5882a11ea679c331063133c619b87fc99df145c2a54ced82ea199a675cc8b0d2d33a6598869699cf07e436f4ce583f21b6a671c85f105d338642f882c99bf) (ReplayFast.packedGroup 6 0x25742ba85e70b76134c7a44f2790ae3c5c7a98a4714ae29345158a4b1492179c78d851902362e2c4ae8deb0a9233bc2df85bb08920f9c03d8073118a251462489f112de210c41f8663029a135c1448d759e4e03da462c5750af23d2c0a8896101ee0afc43a88c48237291c52585191e36179c4ab897113d615d42bc86610cc6210c41f84cd02960a2443f8899125a250c463811b0b7e25946df8deb0a9235d422483ef0ed6140a08dc14b0096046c07b4d75948e292c28c85e71bd6152422483e7084d15de07780f312ae25c433086630942132c0bc8bed119615dc6558d749ecf0ccc3fe4f539ec63d4c5164f6589a63d2c4b082c31e753d2e33686711e953d8e406880f154d3d4e7a98a5a9ec3134c7a5848707d6129434e4f539ea629827afc4d31ebb0fcc48f892710da19d42134f5b87463ca27acc5750af2134c225866112de2e044218f57874635e27a9ca5f1ea628527aac2d103f93d4e78b8f2d14b93d167a2869c9e9b1cc44164f2d8a320af42f38f4d12ae25c42ba85790cc2198c266814b1e5a0c845f685bf12ca36fc7a488d297db052c07780f502f22fb40534f2d899a06dc28c8f530cde19c47a4894912a6247444485bf0b76376407780f509423cb27a4c6710cde19b42a48cef07da01cc7a44f53836e146415e88d311aa1f744b28b97111216fc2dd8cef1bb203bc250807906ee3d460bc8f4f90fa23427a6c5e70a320af45c5895d12c2152467785bf0b7619b4337867107da0fbc03d807900e603cc7a58575189225bc3308663099624f60bc8487127a23427a5c4d31e93109c003892c9e8f0af45c589611e821524336831f07da2a4c53786ef0ff93d163988f438bca20b27a0c2bd17162fac4b082e91bb219bc338807b00e60ddc43688931e7f17e479ec3ef0a913cee243893b90ea24ea79cca350c4628ca79bca810c4629fa79ac66d0c463cce3c78a929e633ca45014f2f9e2e2b0c5588a2914ae2a6c5468aa7148206dc28f87e9101e179c19182bd138e36345c58beb12ba25841f783e70a960b942df8671008a0474796c37715dd3cae46581789e5314642f386610cc622a444c88d102f2046c09185bf0a9636fc4b24f2791862b6a792c323146228d42f385190fd2361c4e389c5139e2e2c4ae8c49170225dc2df884301e60e8c5188a351466179c28c85750a96198c2df857909b6048c02280c315b622bc03e4f239272121a790c51f0af13c7e3318bf10bf22bd278eca15064628b278dc80d1016292a78bcf171e33189c3168a8e9e2f2a6c3118aa69e2b08f43954f138ad60f2c2c84f118bd62a8a787c64d1e1b193c01f4f0b89c613b423f4f098496389a783c4ff09f62bd2782c46908da1f22781c32700260842780c75d00623bfe20486b49dfb0a5c14d81a69df707dc36f4ef984963a043944ef79d021c9a77ac03d09d23bce397897b04993bc637586d69ddf138c2884eed89da111a775c169021d3ba633d89d51d9d3b9e280801308a51b2e32884f10cae00e40b6879d0d961642772c4f10f3a3b8e01c86589dc31a2432ac2cb0fc9194632a803b0ca13b7e3d987b90e4d3b76404880514ad3b6e2978ed98d0e1f9276bc16d017d3b561fc84789da71a0c36b4ed185fa0c0c16581d49d9f14b433d8401093615b4393897b0bc21d445634ecd8bd62a72765c5eb151d3b2600681a3093a1cba763c6871d7f1a24007496d9d7a25b475f88189d8b3b0c30e85649d8715ac0a08564964b0b3459249d58c122752760c0bb062d3afe40d837b0bd628d275ec8071012292a75dc2610e513ae61e683fd1d59274e00482cd13a53ade4048d6310321ccc51b4eb586f6202439989d71836206a756c72712f61d9a6ffc2d1001d27a639489dd8d6a25e60cb897893af06dc5ab49d58b9218344bd803093a7022c4e5c2ff05fa09bc0ea49c38a5a126c24985c9081a15924b6c96d1496201c40c49c18b4626fe377880088bb1694400852b016a252c5ad80e508ba15aa4dec2d113730b4c00749a78cf614b4200899989360f724bfc5a312fb1bec400497b8e4e099c397497984c6074a4b6c5eb1495259e0da8b4e92370a2c7564029923600a2003c91b000d22f648d88bc91c7246c471403792da00da43dc96d10f522664d3889890fb269c43e4877934e21da49ec9a7127922ae4e188aa914b270c4524875938621d246cc9c311b122e64e188b89163270c45848919386224233bc9d50ced14a64ea852892c727544cc493993aa24e2476c9d511d922be4ea88ae91d7274c47548dd93a6237245ac9d31169234e4e588d292c327746ff495d93ba258a484c9dd121123264f488c8913b27a444e491d93d225820c9c91d0325015648e8054921f2474487494792f2259a4a2c97912b920464eb88108fbb27043ee48d5937e1f72469c9bd0fb923264dc87dc8cef25ec33b48ab92fa19da453c97f0ced14a64a28528914b251c294419391aa064a44ec8d3032504be464812e80ab22ac02a4037914e00da44cc8a5006d00a644e8028912f225c014487d913200a2003c87d000d21ee43d800690ef21dc003487590ea001a6b4c6831ad1380e3368e029d1b19ec7464ca985a232a2401c33b1005385e3728e169c3f0b4470f4e59867639625e9c2c917a52cfe3408b3e9d6720144204eb18df634aa72ec2631cb93abe37e88009d5b098415b4eab859e))) (q (q (ReplayFast.packedGroup 6 0x1abc7ca8bf70aba20b27cac6f50eb21abc1ef8a631f2a107c2ba895b128a24d44f8844d107e13d43b487c49c5b147c71689ed13de27c462689b312ee15d42bc84151f2a140420d841f1a4e199c53185ed0bd2052c7c887690f520a8c7cdc2a515e93e5652c84070df61d3c3574e2d907e1da43b58a630dc63e443fe87fb082a0ccc2d1857514b227ec4ad8501002638b24a3c51f057a14fc68c89611192235420a895712e227ac47d89470af2210c41f8e8f0ed206a47c88f951f33298c7cbc76b14c93e563ac86f51f2719ec3584f918cf21b8c36b4f85823628b45358a5d1f0a28527c4c5a508ed3e1678b8f891f0a27b47becbdf1ef93e3e297840107b93e167b18f8512ba2fac3458a6714be14fc7c6c32310860e8c1d2883f0fae1fb44e289cf189225dc2ba8579078e1aec26d8e8f114606ac4554f89857a3d8c7c48a25143a3e2e28f8c8792c2321a7c4c2bd1ec63e144b08f878a3e297a7c2c9c71ef93dfe33c86ae9ef31384286411b82362982251c2a30f51046e328833f0236128c52e8a2d1ec63de47bf8a5e9f070e941d18af49eff0af428f88c9138a3dfc3f48a249f031f8418b4f7f857a147c46489c51efb3dec5334f77857a147c4b089eb108623544a38945119223ec4b78f771a313dee19187ec9ef33c5c7b18a6b14be28543eb853f036e299c19187ed138e27144e78beb12ba31245c089770aea15e474788429eef3a3c2bc44a39e2e128c52e4f758186198a251c4a314bd3dce37487fc9ee31ffc19989fa9edf12842434f6593f63d862d38c668947128c5164f4d81ea2bba251ca151ec6128c7a682bd0a3e3d944b089eb1ec13d960db893b1ec3210c535493b8ce219bc336851f13da27ac4c28c4d12ba15d42df85bb01ea24ec7b04f4d857a147c7b288c912c226044f588431e993d962f28a6914d619c433781b7057a147c60689ed13d623fc62689090af220c41ba82eb1bb20d3c021832101e622de4388577916e029a251c1b7057a147c29f8f630946232446a89611a3226044b788fb128a251c4f585791d1e15dc7a6cf4d158915de0db82bd0a3e16fc2dd866306860bac06185769e9b06dc2f28f4c9ea722c444b4f4d9e9a1a5a747c157074620fc26d8899113e22cc4688f530b7e198c0778e8e9ea70af42f685e911260ddc1758dd900860c8403f44a394d219c433781b7057a147c29f8f6309462fac4ae8f530b7e03bc07a834305d63764190807f10da22b27a9c5e5036e20c41ba8dd91e6f0c7c19087ff0b4e27ea747c34302f20c846ec44a38cde19b428f8f6312ae25c44f585750af2055c2518661099a29ac1d1883f1e4e00dc6938e8e8947147c4ab85790aea3d8c2f6815713d619bc33684a31e4e2ae453e8f358b463cbe37787fa9e4f0e8c41f84db16be109a251c41513d625c420d8a6b0ce219bc336866b074620fc3b48a6302ae1b5c3748a6511322b6c28088d110e2199c050817882373c9c1d0811b1486128c79b8f531e6a3da479c8f2f151e145c7a34f2f8a32188c54b8f2f14353cd679a880f1eca2a927a9ca910c462a7279acf39057a3db454c8a8f1ba214642f38f35119225247a94f6d8c46297a251c4a31ed3203c52f4f659ba23d7e14e84cb8f2a37da251c4a309962a0c5568a1f146e2a4454e8f5d86460af428b85e70fda271c4e289cf171625846248f2d92ee15d4712cf330cc1132e2658a19150229fc5188a890a3e0af419187ed138e258471288528997132c54b8a1b151e28cc19181b70a323cb2265c517099628f451a87e9138e27145c58c490aea3d942bc44cb8a2e132c7a3ca1d15463cbe0db83231e5b1fb47a089c689970af428b85e71e5a289426588c911aa25bc4e28945128e198c6b8857917da16fa265cf2d1e8e214a251cf2f15062abc51b8a91153a37442f382bd0a2e3d7c5c5895d12c2152c2a485bb079201cc2518f690aea31244b7866109963d727b5c3f3000e24927b4c5e70a92128c2a580730792134c7ae4f5f8a2e0af42f3895712e215d433084cd1ebe232446a8949128e15242dd83bb0896129c49bc3f3126e247a7afc5e70cc213341e38f33129224742df85bb01ea12847aecf5d0cea3cea7aec78f15513cce1e384cd0a961524039844b094e3d72797cf2f14b538963368e249e5f3cbc54c8a8f1466374428c82bd0bce3d4c4a488c90cda3cca7a9c54b0a9201e41f68a011bd629ba797ca5f145a179c28b82bd1e5a289c6e88f4711aa2e5c7974f478cda1e3c5104f2f8a2e152c2a4807907da27d450b8deb8b52319a462c54705d5046e78b811b1ec63d1c797884313da27ac6df8c4d17be37ac7a98f5f0a3e15d42bc8f65143223145444f6592ba179c2a585bb1eca15227afca97118a286a7a9caad118a287a792c2bd12c137ae50e8aa3118b3c943f6411b9e2e291c52b8a4d1456292c52485e71e36210c08d851913da2e2c4ae8c4d1bd633fc67785bf0b7611241f3807b00e623127a3ca5b1ec63c5c7a98a911536286c5478a33108606dc28c85e71e8e27aa7a9cf6314be145c7a98a371562179c15e884313da27ac4f88dbf189a234c4ae89770a9233bc2ba83c70b761984251844b00e63d7a7a9c5171ea6290442185e713da27ac6df8c4d12ba152467785750af216ec7b2c3ed07de0f9c0218f649ea73d4c4218f2d14513d4e15e851713da27ac6df8c4d11a6) (ReplayFast.packedGroup 6 0x1ac27f9cff314b5400639a84ff0f453f760db866d1a6e1ddc7ee4fff82f219927f9ca151fe63ff61918a669fe7285419f8ff29ff706dc5978dd89fe7182c418882d04e61cc42968a67072e04fc2b683df0fda1d3c4e38a6113063fc60db869c9f9727b47d4cbe114cd3d8e78e8be09c3b046c70e8a6892d72af43b58ab68c0f00a44b586069c3b387452d48a18506228270dc831105a386c2ee4f4791fe31b66ec837518d9387619f8ddd8c1620b43a7860b106220b4139852d1c3a377409f80311672178402c8eea9bbb09cc296860b0ad215b42d184c3081a00c41e68ddc8237046c516494d8efa1b5a08dc11b14d523963a786b48237239408d8f63142a25341918fa90c4e18cc3188a81154a3d1c54e87ed138e27144e78b8b17d62e044bb8ff115b6228c44f88cb1fe63fdc7fc8cbb0a92152c03d8895094e3f2a7fcc5fd0bf222527fbc3231f630af47d84ff395020c8c15e851b0a3a21d40d582e91bb201ec03c854306ee05e444a866909fa13fc5388aa10dee3e9a7d4ca150646296c3f689c5139e2e044bb883f1fe63d1c54e8fa915493d1e19187ed138e2fac4c187e7057a06dc7a38ff585d215163eb85450d313fce42183a3074a3cc4794494d929a29a269fc5a11ee125367b18d3f17ee25327f8c3a31f5221027f6c1ab0366332a4a6ca5f129a299a7a1c5910b1e10ec21b8657007207f24a6cf63107e1da442183a3074a0af452d85190bce25347988f710b423d0c5024f318bce146415e832100f232ec4a48953123a22242df834305cd25360db8fed0b4216747f78f3113fa25cc1f6894c9fdf0c845c94fed8ffe0c7c7b88b9380f22e4c65d4d3f93e225dc4f5895d13da36fc15e833f1a7e2a2455185190bce189c4698cbb0b7e16ec33580ef01ea03cc2418bfb155a3d0c3a7882f105a1cb40a18265052e186412684c1032e1ad25fdc3c90ce221c400388cd127e05e433284a117f534fe5fb8d3f14bd3fae2f28d269fd31b8c64a4fe78a3614744364fe58bf23f0269fc9f112ee27b46df8d3f14b614642f38cbb1ee216842ce8661140a27f42808fa70dea28227f1cd2714113f8653086e314c534fe4f68dbf1a7e0c7c19087ff0b4216744ff89fd162f14642f38b169a7f06dc4f688ff1bb20dd469f89eb14b61f5c7a04fdf9a4e29b269fc9ed130a34fc34b4fdb8b42319a472c8e514593f16293887491cb29ac7e2811b142a23945308323057a1fac4e38fdb14d13f7634c8adb095e22527edc1b706462fac17283751fb320bc418861515d13c4e3a18029133d239653088e517ef189c52f48e59ec623945348a671ec6298c0db82bd0ae216647e98f2f17ee1ffc52c8a650a023c4c49889eb108620fc1d283a30ee23dc400988a308a611544958fd7877610a2789c31f0b3214ac5f58d3905d219ac0358de30ad6184c20683cb1e263614365830d0dbd23965348a670cda1ae40db82bd0a5616647e987ff063e34e447289eb108620fc611888b074a0e8c3b587011ee229640098749113e084441688f51c1a093c1544fd59e3a1faa7e9c5990ff534e64c18beb0d3234e41744fd18a56166c7e7c0b50b1d3f3629289609f9705e43344fc983c2077c56e4fc78b3615927e2c94714d13f0e2f48fc189fa19827dac9ed17be3ed27dfcd6f16d6300c278816d0cad3ef61ef8fbb8d661abc13881d29f7332842864fb7956a3dec5104fb58fd2299a7d9c0b5062d3ec61bb81b305c93ebe33085e91ced3eb6493891e928f1d3c4a38f5d9c1a20b27adc5270a4a03cc56e4f2d94b2140453249478eca19ec417826f04ca1ad4394872d080213ac64e488b9f3220fa08dc11b128e222c5344e258a2e27b44f88dbf189a3cb4469488b8d163c5c7b1888b1c4a2b0c5148a9b151a2a9c7ae8a409c4b222c78b8f631c4a29fc54b8a1b151e28cc28c85e706461fb44e389c5139e2e2c4ae8b8112ee152c2df884300f203cc7ad4e259ec63c5c4458e249f5730bc2a44b05960a2712712ce25147a28d47d48d869c4b389455187e9138a2e047d54e25857a1a2c7128fab907e3ea63b48f429c4b147c4f689f11b7e31345ef88d312ee15d43f48a890bce38927a1c67b0e9e1c9c416882f16723e82445cf1711162a6c54685171e863e9a445cf171ec6222c53f8a8f0bce3e9c37a86e30df62a545498a6f17ff1dac5ff8d2691173c5c7b1888b1f4f19ec3a7882d105e1abc2608fa1828618627acc7fd066616b2445c6f50df63d645188a351f4228ec51785170bce222a7cecd5f1a4d3d6637d86e30dea3d645408a7115422a7c28b8d809f0b2d8c41f4f598a3e0af437d86f50d163d647c28f9d0ae93e164ab8945171627c441f876b1f0a2a1c7d2c0790bce152a7cec51f083e29b453b85e70ed620fc4f689f11b7e234c4bb8e249f0b251462489f112de210c41f83a507461dac7948a869eb3147c37186f5150a3e7455985e71a4e25cc4b88dbf189a25742a585490b7e16ec03c807301e63d624a3c11b1f0a251c5344fa39b0229ea4a3cf17128e2a6c553851f1e8619ec3a786b1105a20bc1378e0c9e871bd437186fb157e2ae453e841f0aea31244b78d270e9e3d0a4a3c94714593e8637186fb1472107c5174f9f8dea1ac27cec6e30df629d24a3cf1714ba3d8c52f8947142938b64f5883e928f251c3358e2c9f2b13bc21f4e2d8a3e38b453287590dea)) (q (ReplayFast.packedGroup 6 0x15241f783e7112601c4438504f8dd6300a826c89f15b63fe4826901f1a41413603b806f07cb224c1f28870a09719c43378870a09318b47f9411b823629a281acff91976407e28d851d10e102a602580a89927240c45f8b97120224d458d807900260fb481a865f9926197c22a4f57833a093270ec3a51ead31b629985a11f9d26463f689c717d63ec478189cf12ee27145c0880d035640a480f83a5074620f478f411b9322046c70e8c6ca08f01ec0398893112e21b4448904583be005c1064d8f8bca363a636cc6d14d540862d490209a0b145c54d4c6d98da34148228f1d144940fe05a903ea08b34146368ffca08714cc81e85952083190c01f503f8b3e10d42c8503d887a00fa7a3c87f114624b445c80a700e6109c1f6854c9e3f3d1c0bc8f1ea0770af43f689c717d60ba403c80731f623c0c4e78977138a2e044e688851212210442186330c6240c47a0889f15b6223446588f51126230c7fc817901f219a41aa84fd09fe062c00b82a9041140e60f3820aa06f167c7e7503587da15243eb8b50a06309fc143820a914f25842a683c1114d3d063f689c717163d02814c7ed138a2e0442186310c6621044e38beb1e0624245c581ab057a40a44848b8b036606ac0db82bd0bf23fe47f6889b15b625843bb8283114e0f041a682e30a9940a67a490290a361524815c3c112c140a643b8875118e228c07c828306a9407e3f689c717d63c0c4e28b81171620fc42086330c620e8c7a0c89f11462b6c4498ff907ca3d2443a4d0598da16d450a8fcb1a0a188431986310c5a299c52e85330fda271c812883d1e82407c8144f4197d6260c15e81b71fea3d02814c7ed138e2fac7818909057a20bc41683750bca0d3c1a68f49114140963f689c717d63ec478189cf12ee2e2c15e88410746227c4518adb1196224c7fc83e51e9221d40d582e900f227ec0bc80b50cd2163c27e901d8b3e29627a4c51d00e634821f2c51b07ca1522682cfcb057a210c1d283a314ce1fb44e389cf17d625dc7818fb11e3e3d1c0bc80791a0a40a41734f479196233444f8ff91e8b22a43304d0580f20ba40d58f4698db0af450a8c6d063e0c846824d3f92e2349a682c9fb1a7e3dc42d487fd14ba008452c862d0a2e3d144b989ed107e3fbc0db83ed1e921794418882d0e622ba434e813f0276260468280de9e932c546938a630dd229927a2c517130a36fc62688d30aea106c20f8fe1036e0fb47a28f4898db2854636901d057a4094310862d107a40c4815890b18d220c41ba834f01d617742998a5ca0630cfc3b4882f105a3824308839704d60994818876914ca1dac53190338d021ca2818c7c70f961c0428684df0e55409650a901d204a2ba430890310e9e2982818c83106ea376447d8c4912022c6c50a902b13da210c1d28731057a376c531903114ba145c2ba88c90cde3c9c1f6869ca0631cc434e83ed205f2964816c59d1e5d40ae47f8dd920530dd46348830a04b1da419f882f105a0dd42f286111bb20e5c47d8903049e09ac5c08b9712ee210c1d283a3204a27ec69f8f71066616a452e87fd14b233fc1f68feea04b198c330817709ea3c1c3e58a64a03b06cc0d581b7203a18843169025203f1d3c80f8a90a04b06dc0d48769067e20bc4168611072e09ac5308fef204a1ac45328679204f1dac53150258dea1f1a80ec2bd14c23fbc3fe833313f61d3c7a3c82f105a0dd42f28f469fdf29847f086f51f2d3d1e03c82e712062e5c4bb8cbb0aa2198c3308fe702ee129c4494c6d942a31b431086330c6218b480e8f471fdd408e03c8daa9fdf21041d182bd14ba226456d85331a7e22ec70d80790bca2c041748fef049e240c28e8b97117e02a42a880cb019a05dc009889514b20fbc2ce8a6120431bec3fd4f479e8e27b280ecc6d0c5a18c43198621142a06dc0d581b3203a21041d182bd14c229744518adb0a663fe470d8b010eca20bc1ba8d3f00f20b9c4818b971976146c28e8874a03b31b43168621203a297480fcc690a66386a80ec9ed11fe0af44178375203a0b9a636ca15107e27b447f8c6d107e06dc530874f057a27b447f882f105a0dd42f282e71c4a407603c8a5d1a7f34fc4fd501b8b523cba80cc59d0901405e3d287a305463c1a80ac6f50ff9404e34482410e513fce28b85789e070af41bc807b05cd38764068a6a9323046c70e8ff314d114a65458a271582264431686310c66188419187ed139a22147818528a0230b9c08e834e9e072a645138ac106462a2c808876915322a2c296867b0fca0b441698f03001e2adc24d876b0e4e1d1c55e4529944e2b0419187ed138e27145c08a9915163f44506884107462b6c5138ac117d60c8c29682bd0b6a4044174806d0cf61f9416882d3001e0ee424d8f8f10e214a421d89610cea2ada808c52d035219ec3f282d105a6003c200849b1f1e1acc35a843b085a1d1c38849918c5a2a6431886330c42289c560852d06461fb44e38beb1fee27344428983057a2abc0db8ffb06f226443b48fdd156e1a043f28f039ade29ec7e882d105a628340078013087631de63b820c93232a644e28b81139a22144d9884107462b6c44f887f112a23d44968fd120020aa45068f0314f626446b78ab6a01f230c476823706a6403602280f8a00719e43a39002a01719ec3a986b4a01313f4803c01308a9401633c90038dc2) (ReplayFast.packedGroup 6 0x2cbc17340a9a0b2046c05480c5142908262d387fe818b0af41bd833f1dba296c43c83230642031442189ed13d623fc6268909069e0d345da85b5057a0dec19f8edd1ac639d440d85ff04a6299c7b890110411031631688dd018a282a43cd00f10f12dbe8078b6ea107226c841500f857a0dec8075083a0ee23cc83848798b6a0af41bd908313be276447f8907170237647d882e7069e0d34420884303560114141863310f1420e2da8b6f857a0dec6b1881b0bfe2dbc7e0884313da27ac47f89091bb20d3c1a68893035641dc4759071806608da808c89310fa225c46088b320f601fc07c82eb02a206ac2be8579078a21d2807ce7513be276447f8907202139be73a8c1b1cdd22863188633057a0dec7e089df13b223fc4838b8105ce0d3c1a6884100da22827e0c6310c660af41bd8d63103617fc5b7889511362b6c4ce8fc1108227b44f588ff121241dc1a74fc1857a0dec1418773069a1d0448588ff13ad2dbe15e8b6e9f6f3d4c03f4f37857a0dec4e389c5176a2fac4848b811ac639d41a788430bfe18cc83b40a981522852767c9e312ee198a4f9c5ff1f8109460c38251046d013e2be8575009e029a054d059067e046c76e80a913e63cdc52d4ad795ae206a741c0430a4615e20c7c895031e2b6a5f7c67b0d6927ce08d833f1dba41647fe80a8921b06cc1754417919a2b6c0bc84f90ccd0316310862d1fa22a5a054c4170b6a02a4062818b86f60af447f82e71cde37640d58fb107460e940c589d913c6241c5c089771f6e0e8c1d282bd06f617fc807418b86f60af447f8e6f13ae3ec46ec83a3074a358c40d85ff20ee224c44d889f133a18c40c58353121e27cc41f87710e81062e47f8e6f0bfe224c47581ab046d031647f837b057a0b9c2da80c513c625dc0c586010246198c310862d211223767b882098b32169c500418b818a278c4bb89d91702241c47f8fb107460e940c5818f8c623d1445485ff1ea2199a0c5c37b11fe37640d582bd05ce3ec476740c586f623fc6ec81ab057a3ec41d183a51ac639d42ff90771126225447588cd02f2227c318823706a62434487897713e62fba054c5b5121625cc4ef89ed210e240447d89031636221445f90711ac617fc1bd881b1cea16d4054883f18920dec40d8d630bfe179473a85b50d7a22a461184db0ee2199c52d852d107e0e8c1d2837b031606cc39f8259031e29742be80c50421063e7f78fd283170af4449889b112e230446e88f9133a0aa43a081b7031e29742be85750142031429080f9041221d40c58352831f16642b283df0416063c34c46bd87460e9444c8adb118e1af2054c3a3074a0af4318862d0cba226456d88c711762254129835301f202a474150718b6a421c480888511f6277c6b185ff0bca0dec40d8e7513da242c1d183a520e2420c837883f0d7b358c2ff837b103639d41d282bd112a06cc129873f04b20d4c07c80530002000c46486770d7a082a841c3a3074a0af41bd86210c6218b456d9083211327fc6368a7ea10f277c8404417882e3ea67d489dea10b101c35b500f9e8a3b3e8078ada882f358c73a85e50bfe3b3c47f8933189a2f7c20b506d951214b42b44417857a3ec443e88b306f60b9c035889513ae0e8c1d287ed15122ab42968adb0c6215a42b683df080e29e427c906d00da004c83e8417089d41b6544807f14160124021859b0af22a5a7dbd07720d93b3e2da908111122744480888513da242c1bd881b1ac617fc2f28e750fda2a242969085107e1da47db873f155a19ec7679039937a1f927dbc9ed107e1da4485873107460e942da82bd112a2b6c6118fb70d021ca411a903906a542161d183a5057a0dec310863115b6420e44a825306a603ac65350819216358c2ff8e7507460e9415e837b1bb23ec483b81ab20db226c8368352a0f30e8c1d29078a0ff101c2b2507d9bb23ec40d58aeea0f7148c0258578a0f31fb44e38beb1f62225456d863120dd079e2008564831f063c0f35039912a226c43e88df11ee2b6c4ce88c718461dc407c82a90e8200040db9038a0ef0af47d882e710fa011483ac8c701f141be4f68973119a41bc56d5073965e3fda838c9ed12e6231c4608899119618c4837c8a902f2199a82cd05914d541960a68662a0b3046c19f8edd20b24192836c8f3046d41ae15e89df13b223fc4698907069e0d340c88237004606cc07c906980e60baa830c2bd06f6226444f88c720c2358c40d86030c0a224c5b7cfb104a62dbc47d5061857a277c4ec88ff120e41841a7506798da2972832c5fb1ac627645c088430c6218cc420837b057a241c1a68283069e277c47f8dbf0b6a2c2c44c8adb118e03e403d82eb0a96061c80f506380f60baa830c2bd1e060b9c03980f8a0b70bac2a581ab203d2c2e28e8b0aa0b30cfc08d8edd20b641625eac63f17a9417e26d8574a0bb18fc6278c22a0b728542fd8d6313c625dc4ec8b8113be23fc1d183a5057a0dec82b832113f641740db82eb00e626147a2905b15b541767ed8f6714ba3fbc6e6505ba09615144695059a0b228942fd8d7f1ac541667fe90578bf6358c4f1897713b22e044ef88ff1b7e0e8c1d282bd06f637647818fb105ce06ac03983e587ca3d163188f4487cb227c1f28ada8237046c51650558d021b7a829ca3b0ed628e2828c831105e1d945804071913e2b6c7fc901f1a42)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc17383751ecb2ba44194f299e3e04ba736c2bd1cd93c7e31686211afb27ec4c8cfd114b9229e3728c02825f04bc5fb8a151eca296c40688431e62402455185fd0bf2229a1e0c9390a323ca44b989711b7e234c4ae85490b760f046be412f825e264450a8f1f1f52296a808c74f10653ea62fe85f914ce229e03c8321101a210c1d183a5057a35c47e089c717162fac17481b703563ea444d8c231fda229a78fcf1f14b539b61bc8e6ca01f05e478386669e3f17f478f8a669ffb203441f876b10860e9447d8903189223244bb85750cce0f1c2808f269e3f203442183a3074a3f0478f4991932228527f4cff915b526467f48a5b14ce18c42da8fc11ff23cdc4c8412f825e3ff450a8a5b2013203442183a3074a4024533500d83560ba2804c80d1ae23ea44e789771e893ff650a8fe99fd2296a662c2bd06f233127f4c5b51fd23ff4533467791da230c15e81b7035608dc80f903506aa252407c88c9000619da7fec0790642203415e8d71138e2fac81482e89fd30e8c31886331f52299a1f2c80d057a2e2c5f58b0b1f620ba40d583e49f5301e419082bd1ae23f044e38b8b17d60ba40d5904c825f28540978f6594b63d945334f7d8a6602d418b831b1c3e0b4c0fd800f208610ec5d44f65901a210c1d183a51f823ea478fcf7b139e25dc78f412f94b604bc2da8a6713230c8c4068991207504be7be8f650c5a3ea4505812f152d3ea619187ed11e23c0a097c53300f60de41d08621016a163c2cf80211f5214cc05a859502320c5c16882d30136037c0b9812f01d6178c1e9800e9ecb25cc7b28a671f830c8c8394f658c5a3d9452e4fa9863e20f431886330c4220348128a669ecb0e8c31886330c423cdc44f8895119605e433484fd13f614cc05a901d0b1d3d0e1be881b04a60d32251c77309453cde1d283a315b525b645484db08a524f639f89668097012c51643c58112051208dc84307460e9440e88190cc23d141be84ab15e90336259850c809729ac50a80cd0096046c1918321127a0cfc76e844f1546280c7a1896d11420f1249ec0cd0642012c08d893d1eca3cda7a1cf6114053cde7fe80cc9cc714ac05a831b062e0b441698f43001d24f619f8edd1142358c4ef89d913c624745c0897714be189c41f8a5b0c4e36fc1d282bd0a32234c2dd85bf09ae0f2407785490cc61984253893c92db3f6c78b48a18bf6398a066c0cd1429114633c8c1c819b012c19f811b1dba0334807844f1e6e1fb4551845111f622245c089e51f82210a228c44f201e0af41bd833f1bb23ec40d584511406228442189eb176a24244b68d63069e0d34258908288a3113c22889d9170230347ed8a8e88a3113c5b740cd819a22244f2818b9ac617ac52f40cd819a11441d183a5057a0dec6ec8fb105ce06ac0c585eb0c4e358c4ec89e3123a2e044bb8fa91cde01b45f04fa99ac6278c4bb89d917023cae7a28663113e048c795418ba10e3d840c58a0288a311442f58fa91ac53246295856a97c3189c7a2866115b6225443884a10a4a16ea32fc13d01d111465518d4d165e2f8484040cd857a0dec066844f150217ec6b189d9120e2e041a6884110862f6c141863320c1113e2f58627078b358c62c8842819b415c52d40a9890e00a449f404ba0b202a45148a8d00960c8c1908fe91585012e82c80a9151a14b451485b5057a046c1bd833f1dba0f1480784511586113c48088fb1206222458d8935120e22fc4f2834f069a358c40d82530bfe21f4463804b1ec2283c32f85a314fa004c06780cd02ea4032025c151009603e2227ca8d08a22b0c19f8edd201e0af41bd8dd91f620b9c4eb81ab1562113c4ef89d91266241c1a7834d201232448415009951a3fa67b08a0e889f0dec15e82e700d60cfc76e900f1ac617942ff8de30ad215b454d85a70b460f7c5078a7d00da004c83e85210832113c7d8889b11e637640d582bd069e0d34838907688a32cbc2288d4d1ac511461bd82bd05ce01ac7d88a8d1ff62ac419f8edd201e17942ff8be10ada225c485840711620d3c3f68a7d20ee01144e78151029201fc45f8013019d0f1682c80a9151a14b451485b5057a046c1bd833f1dba0f14561901113be276447f8933120e376417389d715623d845078c911cde0af447f8a291bb206ac7d8845111360d4c47988fc992301ac0d48a8d201232442d18a7d002613f47f483df08a93fa6229841f1fd22ae2804c56b07be101c8048a7ca0232a34514852d078a2b0c2da837b067e3b746b18e75103617fc39890111202240c58d8885126a22fc846824f0e761cfc55f8ab10cf61bd435881d3211f06643f2508d951a22547b08a0f0cbe32442d18a7d002642248458285041f09f4107508b95b613e420d8452a113055c0a680ce8cbf17942b48565211201ac1ef8a7d0026197a844c56507be41fc7978ab11a1e2ae2808c5e5057a37647d882e70356226c03588f31bc615a42b68a9b0b4e168c1ef8a0f14fa01b4009907d0a42106447e845106a6113e4858933189a113c32d857488a3054c83b43c59a9a0cfc76e8d631cea17942ff8b2f06f62a347fd8ab1057a2f84485833f1dba37647d882e70356225c44d806b116223cc2b683df080e1fb453e89c7139a24d4808807f20fa004c22883c7078a2582808c04506a623f6140823691bb06cc7d8825911fa084243cc12b018b) (ReplayFast.packedGroup 6 0x423484882eb06ea20cc39886a71f1b3fc453046078b6a14fc15e8321198a3ec47c685990b46297452c862d0a02349c30387a29f1b0c84305852d0ad201ac17482e7036e0dd48088a609afb012c09788630a5a182c19f8a651afa1dac2d3833314c615a440089c11f1a1b8c047808513863c7e77585e09afb41cc532490d825e012c78f89ed13de23fc4d9908314d20c8418f83a5074214b415e833f10c6182c4fd8a650b4e15a40358d7d121a4244175837506f220cc849c731202d424618f8205036e1ea4530850112fe2962486c2bd06ee24326bec7691af9420e025812f1e3e27bc4d989ed126623fc53483a3074a14b415e88630c16299484189fb0b4e0ccc2b48565100201ac846c2e705d20dd40db88330d4e2982841c52d0c163ec415e833f018233147839073202e1cc4419837505ce01ac2b4856d0b460f7c8038a58a0ef168c83f50738c1614b43b490729e3f0e84406833f21063c7c83b8a69107e1da44318a65066635f63b58d7d14c5420e406833f018241dc310862d14d2297430590799bc640ec6535077a0ee182c5345077907e1da42968a6910c62994839c76b14c61a047c687e505a60b440078ef5093617840b4903b1bc61962294c5290bb504be025812f10262192838c7470d5d41be4388f36a0c31ad482cc9790e5941364bc86b0a04b17f403d8cee9fdb3fb42a084ff0cc140762a8854d0bf23fb2807c53b1f6b0b4c3f24f4f8a02401a70ec5ed1c3939de3318661029605e427f8f4e9b530c8429f89f112ee27b449988ff002614047e190070cc2225c1ef85e5124615b473b806b1b5104be7da812e9fff140469381270ccd181e25886069ffb26a40074fc185a22cd270ec0ef0b7d04be0978a6692d3147c4b4880d10860e941d1883f0ee2226446881790a3e3cdc49c88af057a38747fe802706ee06cc175807f000603d4741848712ae25742e24969857a04642f6837901de2ba42df872912d208d448783529c3b147c1d283a31132234479b880d201e22544b989710bd231344ae85bf0af203d470e4d7d8d0214b43058f7d1f1a1f9416982d11afa003a7c6c6810a5a182c3f2904d0bb504be025812f10c93d6e0b480689cc740ec2f0412f825e28526becef509361964294c1690bc104be0259025025d12867838ffe8687166c731412f809604bc2948d7d0686128452f8323101a210c1d183a51ef6271c4e78bdf17d625dc80e90790bd23c9e3318f4517e305e444c88d0894314b425049a985a222d634487e489432034421832307460e947bd89c7138a273c5ef8beb189225dc80e90790942226446881790953199c2548662894320fc26484db17e205e446588b5009e29743238f8c86870c8c4068843074635c47e089c7139a273c5f5895d126a25dc66290251352297c7938f37112a17a433084a10b7617041a18f5b03563762793c651107e1324611865702da3c9c52c8b6b14c53c9e009896c935314b440688431ae2273c4bb8323138e2fac66289cd126a260c7e083a3074a20fc79386470c863e3479b88951352296427e900720af12b433049a98c1614b42cb907f13513e363b48c231f1a298c34087490fca1c9c826c2d320130b447eec49b001d3e3655986810fca0b4c168800f087600fc794c1fb0dbd3c9e3058d71139e25dc4e28c49138e2fac191880d108620fc15e8a5d1e4e136c5f8857d01860b9c1748375036e20cc3a4901115553c9e305852d1ae20c8c4e38beb198a273449a8fc101823cdc44a8f2714b216c427e856507be401a793c60b0a5a0c8c6b889c717d633144c18fc107460e9415e89a9080e15b403582e71d1f0dd48084d7d864620342948843025e14fc15e804b1e523c9c6be8a5f0fda147c4e389c5139e25845f5895d189225dc7c685750af206dc7474f2786462034421883f1ae23f044e389cd139e2fac49a8977198a297c7938a59002625b47e18f829e4f203442180c1074214fc2248f2714ba14ac2cb8d850b1e10c421680bd0176003c168833d007e3ea60fa83149e4f35c44e28c49138e25745f5880d10860e9441f82bd0a3e25842ba8f8d0cde1aec7934f2986460af4296860b194e3ca46b889c717d63ea48128fdc9ff731845494fdd901a210c060903b0ada35c44e789770646271c5f58cc5138a31244e6893513063f041d183a5107e0af480485b114ba101c4d484db17e215f406182e705d20dd40db88330e922aaa4d4c03713523fec5558fdd0ef13fee191874914c220cc1ba8ffaa07704cc02c8094a01320342cb8a59002640244b68f829e530c8c406884307460e9441f82bd13f61fb47e089c7139a273c5ef8beb126a25dc7d485a514b2407483c906f1e5213f44658661113e12b426d844ca03b203442183a3074a0af41bc8e6d1e560b9a794c89502f213f4333452994ce189c097853f101a3ca42948aa49e53285479483250fda271c313812f101a3f0480e88412076297a7ebc01308a63f5c22a503b9212188440682bd0c16329c0758355069e0dd441982830c42182c29685db194e18c43198adb11da08dc24d8ae9030640a6081800ea03b3f0419287ed138e2fac4e689350c4e297c1928cc50c420af47d4862d14ba165c80e50258f3e21a280ec6210c16329c296863114b23e0c804c0c1002613f42298455082a0f7c2ca856d017604cc04a4fa98a5a182c2b48ca700d6)) (q (ReplayFast.packedGroup 6 0xc141738b5713ae01ac0d48a610ad2183433d8b48860b203447d8bc10ed216d4406890111f6222444289071702279435e8c23060a298a4b6c2a50e761e92481cd631a8a1982462c5eb1ac522ae4ef89d913c623fc48e8b8112ee0b9c5ab8fb100da06ac5f04677933a1d0222ecc49125d105e1bd8d631cea206c2ff873f11250f9637188008783203448589df2102240447d8885126a25b435e40f381e62852100c0e501ce04e40be40f3825e012c10080f314d1081e28b8574840b14043b587a2840702dc18b40f390c6080c532880d057a296c52f86270a32179c10289ed13d627c46df88d312ba25dc65d866b1c3a16ec2df8d27090603d40798a5917f629843a786fb209a1cb2102c5e70c4e203415e8843107e0e941d18f310ee20f0456d420387ca11745328a5b13f6080c310862d20cd080e4fd89f112ee27bc4d989ed131e313449988ff11ce26144f5880d057a19dc20b831f1156080c52c85011a4e1ea43d185e5040e0814398883308aa0dd44624203863e11242d482030942200427d8a630df62984608866d1b42077c4b085170a36407c4948424915727ec3b887730ed6298c250802114b2140469386670bfa05cc5f8814b1fe6297405a85a101cd12862d489be882f27c44bb89ef136627ac48489ed189a23fc40682bd1f623c0c25088ab14b2140469386670f521e8c2f28ff905461cc420b883302920dd41a748ab93da23fc7d889ef1366263c4738985057a22aa250c9fb0ee21dcc250890300422964280866702e6052c7f98a5d15c702d42d08d4292071dac53188d18b521bbc45dc333100119de4fd880d057a0e841d283a306662b8c33b88bb09f6140456d8a590b52200437d86ef14c2298c608866d03be407c4b048bb93f6080c52c8d270f5217f41528902840716a440086fb0dde1ea45308a630406304233bc9fb0ee21dac44c887f14c622ec468892d1efa297428b804f0cee25841e3c3c7084d2b8e1d183a5057a3ec478184a10ee222ac52c8d2712073fe420b48ab93f60ccc22485a910021bec3778a6114c606dc3369001182e0ba434c83bb208d128656d88991ff22344250445d94ca1174310862d20ce27ea22ec80d057a210c41f83a1074a0e8c22e87710ed6296c4fd8a5914c6227c45183331efa232c45c8a5d0a2e19dc4b98dbf189a234c7f9804f014e0f1c0008f47115519de28086671ffe05e21f2c2bd064229941f289ed13de27c46df88ff136625dc7d88cc514b601e417481a9035606dc80e903514c20f7c33b86330c622b6c3b982a31206296449dc5010f51240e37d90930d6d19de03c832111fe36fc174901d036e298417383751fda32ec2f2901087cb0c842da880d12060f944218c0d10822f6c31987730ed619dc47f89331f62331452d8a59113e224c783893a8cef20344858a5b14b221fc56d80130a0224b433b8901126a401c22983e1085119de03c8321057a3c0c7d8867705d125a639388dd904a176a1f2c3a50746296c52c850111ba18c441e8f3712d2140403c832112e626c43d482a51ff219a40bb83e5112a24c449d48dd8a02004c190880d107e1dc479b88dd12d323fc499834312770fa480348dd8a0225cc4d88d271ff20a9446e87aa9207203415e845d1086303442086210ed6297453185330c0f1674571445d901a296c22e86210c6218b441e8f3714ba14cc2ce858f0b1a02ec20a842d086a003c531818305a2407c3f2866b1759117641f87690ed6298c34086ef0db21b5c0fc842f08a3403c00742018c0e08045344343864233147d88894840304bc02584510686218c4f68a6513e225dc4f789b3101a0af419f8a5f13f6169c313898f11fe0ccc400896908ba008452c85010f521e8c481873100d6080449d82ea84030ccc0db82011fc21b1420f841514ba02d4703445d8b4e0ccc40089c108ba1bec5318a5d14c2147c33688d292d3169c19988010ed63fbc53181b71382008452c8501120601ac04782eb15d224ee1ba8feb1065240e71f80e88687012c097886314ca114429f880d14be27ec3138843107e0e843b4876b0666298c1a1868112d22972228c04b025e218c0608321120627b44f888ff12ee33147d88a5f003a31dc52f862714ca0c844f688ff1f62331415e89f112ee27bc4d9893308a2296400985011b52199c7e184530f5214ac0ba88950546297420d8ada88a327ac190880d057a168c22886ef0df63e34531445194ca27bc4d989ed131e26144f58321101a0af449d873108a2298c7bb8f8d94c206dc33689610a2a34e27bbc4070d5e11f43358bf492771e8c27a848107be101c7c6445194be189c19089ed11fe14fc406845114c206dc6ec83750d0220cc7df85e514ba24ec7bb4c778c4e218c53287690ee21dcc3b58a63060a270452c85010cce3f0c0ba8af4924313842874903920620345fb884292070c84431853f101a0e941d18a5f14ca189c41f87690ee21dac79b8a6312421a0418289c114b2004c84185011202240c442893512ee114c7d78415036e31da841c0130ed6298c3b48627064233147d888951e0e3f0c4b98933200e114c1f584151fde1b5a182c6810fea1b64182907383f235f63f28edb121b14c4007460794d22434296812f101a0af402588630c1635f442089ed13de27c44c288ff136625dc532860713f6169c2b4856500d60f7c2d383331002) (ReplayFast.packedGroup 6 0x1ca2889c2490e5d444612483af06e5106e31f841b0ae9342e6858cb6a21f1bc4400495180f2254465e4c9380f2324a182c3051035443680f8adaa2171cf47f884ad1031442602280f69e630e0479851079a1615ea882c60b220714b42b651018c4e202c42185bf074243fe075836c92270e1c43e8912a1fb180c40c50658c5e419287dc87d12260e1287cc5950b2e1102738c80d074a39c287bc32511e143d6096812919dd43ce3b88631107d43c63b48846a1df0d741264e5582e63952876c6231a4d43ae12487288d1b2ed43468818a09f1df4827468d971625843468548a1d306dc674cce90fd5439e0b7816906dd235e7f388d703754396337867110d9324e0db8c9305d1438e1178233051a0ada826c1b707da2d4417487d7209943862d090df86761ffa86ec0e901ca436e0af817c9a37145c68d50d98e921c9a86bc6cd0635435636180a31f91434e1f783e715dd434646489d8a19f13a42f050cd82c605f2865c7530ea200c2864c339218f024417e50c58af6368e6d186c2a1870f542708446a18310842118adca17f0e4c1ca803096a720bc4168393072a2d4a85ec82f105a1ac40a18c6ea17737743058831105a0e3c1c884c3006142e628c8fa4a16f04142f04ddb8e8e376a85ac3cb088d42ce09b8370a1630db41328372a15f1e8c5bc87eaa15b073c35849af930626ba855c32d16b20c5402b83ab017d42a60e790a78ea61d4417d82ff214b04fc01850a38ce20afc4694aed83622bb24a6c681129935661c0873f103534c633882bf12c1262e40287330cda1dac698883f13161afc6ac898f136226b632d87a293171dac4028d311082262c41f866d0e6626b44d889af130a2ed45a786951032206c256812d04b6428a74ec32d062926b6402876b1a6220fc26c89ad1082262c0ad866d0e661e8c43f892d1d3a1a5458d89e10cb6206274ec4d9077618b42124d318ed619b4402873313da27ac4f78985131e2ed44d98b4f0d2a3044698881910361e9412d84ad04f604b443949ad8ed619b44028733135a20fc4f689ef130a26cc74e8694935b1dac3998cd90ed619b44028733136226bc4d68985176a2e045a786951032206c420825b07d604b44c590a3912a42724c5c76b0e660a1413e8c1113161e92850c37b0be22e461738b910a95427e326879910b5427626c815b15b5426e0f98331045d2f3e2b4856b02862f3a84cc6ff003611f2779c7e11de5425e2018b6ea12b18ec61150938efa1b62848c59109da30aa846c4ef185535ee2048d7aa11714642df508780ae0252478c0791ae223c417350839afe206a0c4c1890379221e28b88868cef226c33b50818bea17dc7c14b0593b224742dd49e58fd6145c582490f921e279283ecb9711a941ae22d83cb0819419e1e984e7087d418e4c7905b989a3faa826cb910a99411e20f8a6ca06b20341d18bc38ee62102154c76317850836108820d04f60aa280ec029128517be2e285bb01ea03bc2f78aee9fdb0fbc39a8ff0914f19e44534feb883e3efe35f87d70ae93ebe37488009f5318041bf881c9f1b0b447d44f7d87ea248c44b4f7792e636ec4f988929e8f0df4798c73b10353cae6268dbf1fe6030c6774d3198221ccc6988b4e9cf327b44f88dbf189a25dc6778f751fe539be37186b0988710546214e3f8a6640da70ec67503be1b02703c3110fc9376e82687289b7315946d4c3cd1b4312d42064d438bba32c681d856c97832f04516445d88ba113263bc661029e19a25fdc67b1cf22fea60dc4ff095e1e8a5fdc67b0d6a1ac43d986f715a6102a5f0c5190a912f060258a6a8833106447d4bad880e2dbe29585970ac9275e3368ab8889f14b430585688323064411b44178b5225f2097c7390f4503ce0308dfe80972854079837b025e203415e804b082e113c52d85fb1ac627644838b81069e210c5ed884102aa0af44ec8907069a0a0c1a789df11fe00dc44c8adb11e6231c835851d203e03e40d59062937f1ac435a86fb081525fe60d8d62882f0dec40682bd074a0e8c52d85fb1ac6277c4ec89e31b7e23fc5c08977082e27ec7a28f3720b63cac31086270c5a419c52f49018e02200220bc32119610c1660d82e6809703cc409812f0096219c18286210c4e18b420b48ab8a5614b478b441794be297429685991fa236145a589fb20f202ec19085e50c1a358c04a89df0ad623fc1e589d716ae003c53081a90cfe1bd45a4430586f6203415e8305082e113c42189ed13d623fc5da89fb14be358c2d3852d0bca2dbc2b4831f00d60bac0db88010d7b1bd4530441786f6203415e83a5074627ec2d3833310021bd4374870114c2298c52c81b70cda0f0444f841713be261447f88d30d320bac1ef806b0a2a15aa1e0c775083a36e46114305901a0c84182844f108627ac5da8b6e860b203415e83211cde0dec1d283a3060a297c2f588ab1ac50d0e203856a860b0c841bd880d057a16d418283c1107e27b44f588ff176a0b9c4eb8d6300d629842f2897f1bc629641a18a5c8783203415e83211cde0dec35e88010b32168c52e8a590782277c4f188ff189a25dc1738fb113e601b47c1907d09b623ee29085748783004c190834311f623fc5c083c08687358c2ff880d00260e8c1d28321210e0d0c499908a8d7b0dec15e86e91fde298c6ed873f0eea1cf47c143058a5a0dec15e87f70fea))) (q (q (ReplayFast.packedGroup 6 0x314c01f504d80be4132964ca2503e62ad2963ca8b158a412454c52c583a61ad2961c333082d479604f91e4a58300240e48e00a57f0f3c295840aa57b18b420f844d1f7e24ba95dc2d50fc94ae629587e4a56f44ec8d652b58c4e17ac33052b3971633fa958c06d05d149065e19240a55f0f6424e52ad859e0eb418a52ab8afa2d8c60652a9858e02d41958318a54f002404a4fe98ede3fa2952c2c71c0230b400491d8a54717ec6a68dcaa54306a4359430590120dec182529f8c62308a94ec09125370cd417f529986520bea94bc37b10354a5619d8800a5270b3c61e419f833e1f92657c66d195d4a460cb81d497eb2fd423c528f8b4a15a2946c0910ad94a2e1258728a5131f4434a528786ea420a942c09106012dde2998b769cd32e2c4c18e68a50707ac18a5281865a1ff293fc707090149f60f286c2a4f700240ca8e00a4f30fb42fd91f2a4ef19c40c28696998f331c0f2527580d60dd417e52738eee3acc1429256a4e313ec3b890aea4df12bc489526d863206640ec526b8a5a35ca6cecd9d0fd149a60d48ceaa4cf002c04a52659a46211a734ce690a91498e6a88840a4c317ec6e5525f8fee0c5a92ec5a71f5d496e25884ab0cd1496605d8068a4af19b4360525583b6069a929c627107d49461638e9ca49f0c54926c19503a9492e1678e40a4931cdc4495247846608c40ca81d8a48b0f4c22052438e9220b2920c7730f512ca63988b28a47f418c4f6523d8bee17d444a4eb988023ae291dc79d0e5148e6004810ea46f210c0ab8578a46b181440e52338c060fa42a4523187be153a917c0eb17b13d5618b8f55063548b620a9054a457145c6c652298e621c9a913c68d07e5489629c87e4a447028c3208578a0bf137482f4bd598922e045ea4b1f8a762c7a910c1c90601487e4f689eb1b7e2ed48f4854898f70f7c63d521d9832447a5f0c5f117c1133e26784dd0f45486e1638300a433126c2ed5217849a1cba566c6e7159948561e787e4a4270fb4903521184ba3c4a616c2ff00ae3802478c32511e201e4616520f82ea198a906c3d70881482e1eb8446a4130c7410f8316a40f1fa45988698a40b38744365203821a0dc2900c8b100f934565c08d149a17147c68587e8a3ff02142d841238246407680e8502a3e71ccc8f98694a3fb263c35f51fb965a27bc6e64da78a2e369a8fcc3d1082147de08685e0935f14041f687a3135e1a528facc49196d32be2fd83ed195e1a543e991f39636278440c51f187a210328f7c3d12321403615f900ca3db1f4c41f41e78a5e079a8f5c3df0d5d47a61ef8c7b1031479e39887c8a3cb25542bc4d159a2a0c728f1c0910ad1478623f90b50901477e01b91dd91c207928edc75107fe1c9c27783dca3571b9c8d54e4d871a39326d0cad31b41476618c9135062d475e0058096a3ab092c39651cd85fe0bec09f91cca3a70b2417d91d187120e2c01851cf859619fc17f82fb0d621acc09f84c3239b09cc01851cb8c5a20fc2ba84db084d2f0e13e8bc2a393206440e873906fe224a86acb5518923efc2ba857d0eea1f5c290852321a93efe5aa8c491f7d471e19b83390039470629591c0a38b19fc35a51c38a76191c08485dca38316642b251bf898a050c0184fc58a4a3f128dec2c9218d46ee4ae880b0b76422c42184d702a6011408e82891132228c56d88c710ea412c07b82c312c146e640586270fd2271c4e289cf1b0e36344ae8b8112ee0fbc1f6908b10863d14330815305122baa8dbc38f105d35d62e285bb02a604846ba51b5906220b41c88be6a3672ba41ca8830a36307c436c51af8e7a33428d6c9f30cc2198c27c812515e946ae3768766a3531b6436b842f234f07e400750cf8a5a433c65351a5985e33ba8d1c0631dad468627f85f922f9467e2fe8662a33b1f8c18a831902d602fa861c481218611f28cdc05d0131466609f8094a32f11b464d519585fe0174700516b837245aa47dc3bb11f5464e0a1813706dd4646261840ca31f202c31b883ea31b12d424e50ef84ca43ba8c5c26b056d462609a810ea30f098c126518587da36328c1c1370221460617e8301066e07528bfc32903a945f6316866095db0fbc1f38aeca2ef19b48bc917722f645f28bbcb4f12ce45da8becfc915b6082c12c8894a2f7078481886c0a2f306d48bbc1ad15dd45d60d882bf05d131c6638854c972b01e45ca5173817a0c5a4bfc97f16ad45c6340879321d545be3c78854a2db217c42a516b9ab20e04707504d82ca02fa5cac3ed172a41328b4c41f22cf147c3118574a2cb191c2c75163888216528b0c09f0639457e05186391fe5457605e831ca2b70e0c03a82eca2b320dc5e051578c7e308a8aacc4d209144560fe829b2229454628f9150a09b06dc82687d916a1454e27a847aa2a318dc2bc514f901618dc421514d90be215a8a5c51f0c4615e28a4c5fb19fd426e378909aa28f145c4b051458ce6450e33a8874a283176c89fc4f10e4d44f63ca864910b544ee0a6814f108544e614782b6a26f216c3d98856a26b0a640fe5133853607f2898c32d05fd44be4d98cd8a25b0b044b0512b82da07f418e512991be0792472c67b11c9449e33484cf0a0544961c68300a24717c4890c8071039447e28c85f10a9501560398054a23b1dfc4354c918b36324288dc24906e5446646c81bca22f136435f51158526) (ReplayFast.packedGroup 6 0x20bc4168613217d3eae2f383ed1f564c2a9e9c3b326854f46058817086a30d541a882c3058a0dfc1be8aeea79f070c35953cd8ea21b8c7c886d926a2067439753cb976a2dd29e4c1c105f548f6418882d21031d7c85f4f958db23e5436d4bdb9a4e29ba31ec1c90d6918ee40789c7138a2ed45c090350c7a2f6c3b8863b107d2f6e1d28f47101e420444f91c88c7b27145c09035138e2ed47a3880f10862f6c31e889f15b648f48e453c7803a11e29e2c52b14b9091e123803ea787194c42d53c18fc607141c98300a77f1b7c36c86e5087d4ef63cd8854a77707e40f587109dff4eec1c983951dfd4eee3f18301276e15641548832a7730dc40b38110a76f1f8c0498300a76b1b9462953b390664ec61c893af871e00c29d6c831105a0e441544c258fbe309277fc7df00620aa477f53a990be4ea4652838f1c194eae1b9816506394ea642f91b4a74f04440188167071e08fc1b553a586ce4d6a9d1c7810f0600fa5bac5b51d7a2dd29d0c085251d4e7e12f90faa73b0dc41b5918382ce460a9cdc51715a94e660dc8b4f04be0b929cbc4330db934761978d1ca72b1d2439553938c1a182401853918fc614bc29882ff0382003a9c7c091027604f486387e30ad14e3613781d8a7170cbc7d953898cfa19fc007538784e20c029c2c6492707192c01f53818fbe130c262856ca6ff073c85686b326fb130c8e6537b973a453a9bcc26f26ef050c1ce537584e609c418153738fd2273c4bb89c51702271c5da862d0a2e17ec6e688051cea198c65a8f45108644ec1448bf0a6e31bbc23d84770b5200729b7c85510a6301c0b7932ea6db2ba4394536b87220e3c1ad80311602124c2ef52d786321b6c96b86d89c5738ac3d1536989d64d9629985e316ee176c9b1c13725f13a1e0b78e86883b107427c845288bb11742bd52658ed6499460853618c1217829aacf6924d314ec8bfc539001d3da67b48ac5100e2a9a7b4c80510162a927adcabd100a2afa10ad1b31eb61d3c4158ae90eae04dc0a0821505924d541b88301049645fa10acf6923664d6478d8a571eb62ba430a81411056131410a800d0d120b2c77083010a7a065c970849d0e5e1e5c01f83b526c508567b491b326b23c6c52b92df1ed246cc7ad8ae926b23c6c52b874f149a05043ab882b0e621f4410a885510a605bc01f84e91de64604180926914a508567b491b31eb62ba49ac8f1b14ae050441587950f1e00fc1da885702da0b1c18e830105fa08540fe4f5b9ed246cc9ac882f072642fc1c684b71e36295c9b0936526ce1f84343885710aa003c2788797007e3d6c0b682f7062d4d9e3968727052e09329b2d3611ed220bc1c691b326b23c6c52b90bf096e0e4c70686890e5a1c9c14b8795007e4d8e42b8ee10c9e14f29b0cf69105e0e348d993591e36295c1c990bf096e3d7c9ae4f69a3664d647b4535d8e4e4d74395535f8efe3bdc395885526bb1a249adc29504994d66307861126af42fc73f51b3a36620b29aac38d1cfe20c49a9c14105f941fe203907f0d5e1acc76184c523db09c40184993965a27bc4c989450ed618b48f68cb69eb71f843ef816d1eb54d4627383d309392d863798b60a69f02ec18e534d83863bf29a5c2d726930b540075347887e4d1600580bea6871e6c42d51b99b0e179c28c876b23714be60b292f8a68319b465c533382de4cca99fc6e10db14cf62f88dcaa6770fb422653398dca1b6299bc10506e14cd6218858ca5ab1c1496a533382ce1772998c3b5265f0ecc01f51098b8616ec0aa9108a65b0224034532b8f16214a994c1dd24ad4c9e05c800ea64b277c6df8cfea64705ac03453218bf618b458a8517100a27b44f589f11b7e31345da897719fe33bc2ba8dcb103a45f41f7812908461cfc80e44df89be033298fc7230bc54c7628b8dc2a63702ac0075319978228aa98bc98b14754c5613082b4a62707ec36c531184de0daa987cb81123a210c41f85bb0512135c656530d893610fa985c6230cc14c265318a6514c2296c52e866d0bf61ccc983c51721a22062982ca4d036e284a981c5e30bb604dc08753018056187a97fca510e66293297ec81925f7202452152f980be043a97bc85725ae214a6c9c3ed1b2536c651d8a31147236c451752f58cda1a52979c51b03622bc2978c62f1f914bbe25985e30bb604dc25e861e8967137c259850ea5db0e6c2f185db25d704dc260861ea5d307bc18a52e782fa05fc09c801b01c94b9609f839ea5c70cc41b9819d03f94b7e1d992dea5c319343ca8852a5bf1e5c42a52dd8a2e107c1f6850108ba32da96dc47d08fe12ec20852d994ea49e455952d782d62d1296ac01b04614b4e14d803ea5a302f42c752cf914220622f7c80f0bdd3cce3eb8f32a3b707fc8ac4c938642324a850c5192141012e16c804a9d831a1c8ed461b85a63b0230bc617005a186a0c7c805031d17be28c85eea59b07fc5e050a1857a42827a1c8091e852fee3a38bfa809720dc02551db8912476a855c2cf215543a619190e89d730f4475c4ec98fc23b227d4c8091f5135ee3ad8d7a9e8f20247a34f4b87923d2a77ac4f11de94a5e4049296a12b202c84a4efb8d0a3bea8eac68923a949163c7905495f70b3c57d419184a606427c7c67d1f1d3d5e1498f56a3df139c92246a58d4a47ba877c1a321dd461e0cb9186a59711f4270848098a7)) (q (ReplayFast.packedGroup 6 0x53625adcfcb2a5253bc296803d053a548c5698da1001e11b422d856929ee015c6538b5b07661962a95caad158653d656094f5156954a61cd94db2a4600fc93485db1dea13c48fc9527805e4d72a92c02f26cd548e14e8f1526b9548601f84e923ed547e1679224a3ef14ec8fb4d3d859a34f2a8ec51309e5546e25a83cd08155466527876b14a1545e5298ac3009628f2a8aca49009628caa89cbc114ad544643287cb0e11543e9828a2aaa1b36a42ed550b8b320cc43ff55098176003aa83c3cb087d541602f80beaa0753fc3e587f310c9540619a82fca9ff11ac25d850ca9fb1f0438281d7073209d2a7dc10d001d53e632492690bb553de02c94dea9eb262c55d54f3981653a2a56c02d005e0e72a53c45b0796103a7e5d4ad1f9653bca53803ea9e3160c21f54ef82de059c65354ed8616219c3ff54a78d12539a7e5d4ad001a3f2ca53867f0d562cdca76803f021605bc2ef84930496102c39486e50dee1e72a76c2d50532539612281a6a9970ec401f54a7a94e3f2e00680091f961f7c3508411073600b478f85da9f9752b4a65845b08da0f7ca7286e50df61bdca73803f02de539c01f816702d6164c2ee85150fc64cc43ce8729033a05ac1d0831910d20c7c41694af29d63f2ca7454eb9dba203452a54e990862104a5b876b2971539e14e82950e515396a56800d08220e6ca6d802d0012043c2ef93310bc214cc32c54cb801a103c205867f0d5600b425a94cb29b705bc0b385dea997002401f8bf9021e0a542f087e3034d52b6a5694cb29b611b401d852d0012433ca6f8568a9c75374a70cbc114ae2934527898b14a1537e099810ea9b7532ca6d852d1f8153765e08a54a9b700eca5694cb001a0024206802d021e433a66aca9b1572335453e54d988da15a2a6bc695149930e615e8c38833f067c36f54cb8932532a638cc710fd1026e07280e70272026aa6aca870a2e2a52a69ca8714762f3450454d18a661632a65d4ad007a00eca6583b6a99f292428b8a46a99b11b422d858ca99752b401d800d00121924a63810f005a102c22d846b0f2a13caa64c5fb1505531e32485dea95f2b0c56294af1519530ea618ab6a98b2b0c9038ab0a9872ad45428a3926e62a4aa60c2fb06020cac04b53c9866e4f22a5fc33705f552f6562862d153152ee3168a90a97318b454954b7957e18b454a54b5857209d2a59cab3083e29daa58ca9b22922a32a57c5fb1b1952b624c91d4a95718b454b54a98d0a1f92a53c39b23a95296434882ca94707ac0d354a185f60c0419a8096a93f2064a4ec5fb14b5526e1c88030a93311a4a4bc4bb08155256082813f06e1524e3988818a92300c42498ef6a91f0b24394874b1d024cde8e89336a91b05ac0b28372a91718346f15489956e17c454f4b6d96da495a90cc5392431521e3998ceaa5e72d44585855125e61522a42c3930ec220ba892c2c92249520e2b6806b01895206305874f105951fe3e587c50516098437c82b4a8fb33fc2a48519151d51ee37c937ea8f30b1446454778fc20bfaa3ac6790dce51ce0e18b4698f726cc49a87a318f61132a38c59b192202442b484c11c1a42fca37c1cb060551b64478014a8d74f142cd91e2992302446484f4d8cf21b9c36c40ef81de3d32a34c1350225519e42f9080a76b19e49da5465815a0cf2a31c99f0e895116058833ca887500ca12c64d26de213c4258f0d0c9e1934a1281fb288a1f841689442a88b07ec18e94450b163beaa12c2d3007e07ec9a7536f8f1e4dbaa01d4252806518aa12d431284a0ecc1da903ca84b50c4169885b0daa4d3aa01d42510b64d0ca238e1f2892500c007542587660ed44269425207a003c341945106261b7aa31cc0728c34cc442b545f821600faa2ec8c101ed45b63c6916ca66b165c99a545b83de0c72a2cc56b1d860252a2bcf0f28ab07bc18d54538de610bc5725451807e10dca01544f876a02dc18e53978f324e5aa26c3b5289702c418d50a180f2290c8508a68a89310ec0075447817a501aa22d15d269e501ca0b9443a876003a8aec3b522b90386197802101c1510621e943f875250f61d5803ea5430f7c9504acd8cf22b3269ccd39138d50ee21d86dea8732daca1bc0bb282d3b566b7859709c63b52a1ac28f0f9550ce278816f167950c605d85370b2950be3c98791007d50b63c387898f1200faa15c7cd0f8a09b415a48d991b2225aa14c49b26cd509e16383291c4150960fc8685007e1e64751542383f640f42ca542190d6215aa0fd3c50ad15076118822f04d20adaa0dc79510b55066163832925d1505e3428683001d50567008097282700ac0ea5411976a395aa07c6d9281b07ec629540b83920bfaa04c1fb07660c52a03c7990f3600faa02c1d1239a1ad2a01cf0f0a6a1652a00c0df026205f29ffc78305621f229fec2cd0596003a9fdc5171a3106963958727034a0932883c517220e1fa29fbcdf510aa1e2c01f482b90564fda9fcc08d05f94fde17e808d17cd4fd60f98318a7e717c42e153f18f821ee413a53ef8a32179c69053eba7d617729f6c52d194e4fae2ed810527d3124c01853e78fbe1cbc4bd8f56a7cb14ec00753e398c631942d4870ca7c30ccc198801c9b0b16646c24e7d871e39f29efc7070b464f761988800a7b70ca416391cca7b346740f5800ea103329484093d4a7af168c3808dcea7ab) (ReplayFast.packedGroup 6 0x2934a878a4f1e3a1fac5988b70abaf024c04595c5ab8a00c2aeac5910fca02ec75f55d38bb656dc2f055d19b521c3c3be8d1eab9f10441cd802d005e176c2f081691b6a4be49d1872b2b9b3d5c18e54fda9fa1304835840d08d63a641ab8c992726572e3bf91370c96172478a803eab93177456380592b8b404c00755c3a9ee0c02a7ec9bd06ae44dc325877f10aa570c236870515ce1f9434495c52b82100c2b4803129ee1784ae3872529f9571e045800eab830e6c01f872b0bc20a4cae055c5805a10442b4808f0126022419e95b8ab870d5c3bf8da9081a1c9c39585e1005a00bc3f08f572b834be418e55bf996e293aadeca99156e32dc53d55bb8fc60c7418a832b234556e618a800f03ea00faadbc16929ed56d62108574ab6756cc38783292ae6086418d55b38fca1b2418e48499a462122ad8c6430c8e186c01f8f8d001d56b66d4840d0982176aa9fc1b7147d53d63058c98a86b0ac45adc1ef053d132e6938a5886af132ca7a943509962d6c26095a92a7e1a8435586e30dfa26fc296939306ae564aa9fcb5b098250d4ad484cb20d61044206852d272611ac37782432b5a564c344953f2b5f1264a1f553f8e560a74a9f84f1186330c400755ad875e0ec4ad5ce99007d41068208d8486af0ebc15c83570fc956a637a87010819566e14a828f04e9563e121872ca86b132ca1a94f587a2547aa62c4f3007d50d62658b5b0982563c9c994c5286a567ca7a86a10dce564aa7acb5b2b1e531426094352b3e465c265906b081a1bcca7a4d6795622afc6b38ac4a9eb182c1d083a92b3629acad494f5155956a63f489c5170253a4ad3c80514d1567e37c8705081950d6a1a958f2b3e132aad2d34b0fc9567e29682cf2b3e568e35087e4ab3f0b3c586870aa86b2d6cac7860b0996567c35094c527262194a1a83ab04861cb4a7fc499007d50d601e94ff2869567e5ad84c1081a11aca62958f2726182c2658865286a567aad0c7e10d1255a2acfc3ab0486567601f93a309321caaacdc3ab20825342accd4fb06e13a6632487951d31565e3bf8728ab2b1914a685537859254daac7cb5b2b1e132aac9d4e704865646394872d09321e72ac7cc99252614ec2e6958da3aa003aac2cb01071e560e4349050aae305ac01f553b96020e3c82854c5875a132a1abc36306ae09d2265cb5b0982531435086ab29ce54ecac184caaa770034a9d8fca8997132ca6286ab16b613041ef91972ae214b42e39585193555c65ad84cb298a1a84a73958d2ae205bc4ea84f120821962ac6cb5b232e132ca6286a129ce17941ef8c9b08b61b9437f86f72b0e53446b99566ab17545454d55878b921c9c278879ca32f15748cb5571899653143508b5b2b0e158ca739571076d56266e68a48ab0f1aac26083df1936465cac2c45b0dfe1bdcac0c5e529a255eeab382c72aea21a4abd44cba98a1a845ad95810995560eabe89be921f2024ab5890f1ac556062e488510e4d55fe5298d63147955f6296903897732ee43f444cb96b6132c7e5c5391f95132ea6286a129ce2d6c81c85cd09961c9aabdd3590c3d55de3f28ee12aed3f2e005849b1f9555e630f93fd2ae955de166800eaa9736fc5ef954aaaeb05040a18300aae70ca463e556d8a5a345aaacc44100761384aac5567aa2e2f0452394cf1b1955960d3800eaab7291c546804b14612e865d08cfea9db0cac63e54c596b653142e4952329d9553e0b78649007d552640491f2a9db05bc1db864926615316aad8b5b098241ac1ef954108da11c423595490a5a158c305939307f2559cab99571298a553c80983b729ce548c00794ed2ad95316a62954f853a0edaa62c5e507423a64809956517f20a3ca739523001e415433587e10ba21c2c034830b045206a4a6294eb29e6553aab9c60b0a5a1c04aac9571935255be0b58167001e0b4c034556796b6550423584c120d6559a487c90f069955b63f085d100d155ae1bd8a2caad301a40075567876a0eccaaf95659d3200faab1c8092ac319b48f9555f8f2a00faaa0c4c12a82104aaadcb5b2ab605bc2e486432abb548c01f555b96b61304835955b08da5342aadc5330982104c6d4860d0aba554aaacc3b710ca50d614e9434aaaf219c5f955418a5a36a4aa0840caaab07cc36f55538b26554697c85e2aa9f2ab456091f31575553601e83b6aa971fa45448cff152d552664c8539073655060058fcb9f96178aa98ca8b153248ac5604fcb826e059c0874b5b9f962d6ca9886a129ce550420094ef2a92548400755498a5a329c1b28c3caa8b40441c7839106b200c425a872caa8354c435094e716b63f2caa2816f2a425504aa3c3fb001d5506aa28b5b2a365502a9bd1d1060154c6a9b94ef16b65514aa395211f9654c46d49540aa8f0ea45ad554596b63f2caa1d219163e003aa9bcb5b073654dcaa0d4332a7954fe38086ef0f3954f6393872b0fbe0d9c2f055378bb6177c3ef83670e592d6e5ad86a129ce3f2ca9b953b82de3bd401f553982de00faa9bcb5b0d42539c7e592192a6b54bca99c00f1d4b14ec752803eaa5f059ca94c00f0a7617726d0d51b2a4a102a5adcb5b1f9654a4a77852d2a5a54bc005803f219e13c4a7b94d91b4154be7e5952929de14b4a97953187f2003aa97cda90bc2043c016802b2a4f47c49b34da19b42549c206552d8a5a176c2ee8da929ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a42bb846b0d560f7c236845b080e1bfcab296199782290aab2c2c705f60c7cb1596288cb7196c3d4552baa36102c6d087270e5a275c01680092a5600ec3ce523b8e524b4cab241e988d652b41cc81e90dca345c296840a83d30e6416394ad0aee11ac35586a12c32102c388852d2ae6574c09f808b09320e7413281e9247558661cc82c707be11b422d84072c3258ae29995d4ac33299cb0c87e8ac53299c3f89619938e2e2cb0bca5b14d2452452e49b98fca540c4dc559f869a518e0a980f88aef585c2bb9462a9a700fcb0e800ea8c711ac35586a106ae44f4a3187270ba6216aa31d619007d15de235961f0a5a14ec3f18ce10d420d5c325800f10b6394cacf85330ed214b428a883310261a84345835707be1bfc20290bf2c4e1cb42ec8a67028e00e4a6980c1016205c40bd8a5d0062093c5328fd5138a31244e689b314b631c46c694631ff23fcc7418576a9a70cf47aa809f14ba3f544e28c49139a26cc4e38b8b29a615e452d8d8d28c6196cb11c7a904b21e8aa31d6131b1a17e432d802928c61e8ab0fc3572c3e192cb11942091fb0d4c47e834eac4f1c8c12085df2c4b03fc018559faa36567c3964b8d8a02107c8a48b8d0899578e40495e2ac47192c1ab9136ac4300fc08195fd0061587e1ab9617227a00fc3cb950324d158763f181f50639586e5428a7f196e29b2b0cc7e31dfa49a2b0bc46b2c2b1a8481c55f580f231c2af9c5fb14fd5706a8d912b93ae00fa235d12b08d653d441688692bea11acae087df0a5a0e6c39694f50fc60d5caf941bb91b206eab09cc7102563632afad5c10a5a1044017802d073614ec3ef846b29ea1c9c396952b26cd57c601f8efb001d570623594f5225620b4434846b29ea5704294839b1b5211b42278493106611c485f906b22560d5c32595f10bba1c2c0ae816515a240eaaf7c7e5241257b634495ceab8311aca7a912b06ae57b4384870b08da116cae088330806113c416952d217e53dc09f8869072e433c42582652a064db43f095cf24115706a7a8411073600b42ed85e11b6a57dc324803f0f2e5702af6c46b29ea44ac1ab8e9b2bda57d4389952d08da116caf795f10cb12dee194945488d744ac1ab83df08d61f7c296853b19321044207839b005a00bc393872d13ae4d9c0ce952b00761f8c5bd879d2be7192cacf4b7b8a661f8c3c786f316f656ecacfd5d70bbd54ae087824709e2177a6b3ca832b3e2a2a4ebc727052e1cb2235d12b07be57ccafa846b2a561fa44e389832bca2ac44eb8d66ac1b53ac5f441e9847a07a400755f7993210441cd802d005e178429492f91dd600242c88ee50cb23526395803d049911ae89595f32bea1c241ab846d1a92116c2358e992b2a57dc325960d272658462e4803f2c1f1e5c78a560da25657ccafa870908da116c2358e992b2a352432583572bee100c2b4960d2c1e00c20f4c1e9034d583e1ab803f0f2e2d6e156823d16b55836044803f0f2e582ea81800eabef192c64c8411073600b42f08db52bd54a2654c8a8b147e2f345064d49a25657ccafa95f70e124bb4201845b08da0f7cae485e50ac64e4ca6896092a564a2452a8abd15322adc562880d0ed618b46a45609839655cab03c1bf034d581601c879d2bb957262ed84990ad254b4ae4960380721e72944c7e9138e260c5da9288ac03208c40e880925fd4a26aff8eb7149a1ccc9448ad8abff29446b18a3aabfb1e5c11e8728abf7042400755f98e664a5aafbd12b06ae5082afac6f31d361a04af68da9081a56b439393610f2605a401f55f3a2560d5c1ef87130e16116caf695f32be357c472955f38e161a045bd94fd164a003aabbc6812aed57c63408e9b22de192c42592450e520a4c01f4b7ba9ba2f04a8b8a4d1426543c51592ff0d3a0c8c5bd55ef8d023a6c2c68647007e50bc39486df047a3d5aaf6c6811d363264208839b005e1cb4294824726cd57ae01f81ef062a0c741979504abd31e6c0f886deabcf072c17d55e594c6298453495d993162992ad9c2fd044a0c02acfca8713162a12a7fc86b10a953f616594a8a9830994180512b86ae5304a7a94fd2256567c382802d096a56b42f095d30a5220cc775805f1b6a56cc70454fd8fbe14b4921839b1dbd44aeae886eb08b611b41ab94c129ea338492188330f6653f4201844f217e574cae4813f072e1264809826526da1f84aef8659007244aaa7ed4f508220e6c016802f0bb6178429494fea9830f7ca7e87df0fc614b429d8411081e0e6c01786eb0e0a1c9c39693670efe065caec802d295a5302af1c37b06a5577e2c895cf80ae003aa81c689048e1ca2a7fc7270e563bac02f8689049a164401e8658a9fb53f41ef9503098232642b19393081a567c23586eb29fe573c3b495df0e3e55dcaec55dfabc2003c08485e30c4205b4aef82cd00d1578634482410e59573ea7f88652bba404c3e5800f04c21ca405b95a0a9ff21949d187cb04c20abca7f872aaa0753f4ae7959f0e0a00b401784b5081e56b42f095d30a523bac00493a30e5609342b4803d0562540aaeec0ff02125712aebc16502120c740ce800ea8cb0c7418a9465001d573ea7e95d10dd6116c23683572b9e100c2b489bd2baa575c3b495dcabbf2f045298a5514ae3c7476e8be8abbb299caedc7e9138a2e0466fca6b14ba53ac66f55d787be575caeccbc114a6) (ReplayFast.packedGroup 6 0x1a846d7564984320a7ab22c225255954fea9f8a26ac875904543563183d20d5c29d800f23aa1f8c2ec961584960dcaafbc1c12535574637695d0ab9349cc57a557da3ee5632a95d26918795396a72803ea9eb1dfca484d498e4e275c3ce41e986ae07a4363908f1a9253d441688330fe61fd4431952b1c121044206852d089e1c1c37795d3027e572427480312b623b9432c9013137a05b48ec552b83d2352484794f5105a1fcc41990bf096a54ac29695d3089d54ae6a4908f29ea07a44198395217e12d41c9882d10c61fd43638357081e1c1c377846b11d23a7497c924d0bbe1784b188ee527cd37fe8248a929a93423c0f48dff1a921bbc6d4840d0982558c3fc8da9005a1304235852d06ae0c5c97c93609dd73bf405f4d4983d237fc296908f0d8e352438095a91b5200b401784c12ac616642ed85e10a523bac32c8009007a1e04abe4ee3807a3b8a6a4c1e91bfe423c363952b1b521034016802f098214b4ab185990bb617842948ee51dd619640048d48aafb093439555638a5a574c2b4552b83d21c1c363908f29c61b1c43381e908da2fcaa53c1fb06294a26ae791d89bff423c36381e9081e1c0438386ef29c607a4847840f0dde1c1c380846d0822529c1cd8c990d8e37fc3ef95f70bb537fe1cd802f005a52b4b218dfea11f1a84abe908e9aab275c8a08d54a11f07a437d86e30dea1a843638c9b2a5537fe2358db5060214ecae946c783d20d5c9448dff0dc61bbc6d4840d081e00b4260852d08d6574c3f285690d8e423a944c1e910ba3774416882f09823264580826f0d4226fa6ffc35703d24a24ab18dff0a5a36a420695ad0982192c32495d3007e15a43cb908f8fe621526ffc1e90e0e0d5c94495632c8a58541cc852d1bfe4e4c84783992c1e578415c81fd03ae09d44de87e5062a1c84b23c7f510a9423e2e494b510b6075c38f908e9bff1c1c236852d0ad2574c6ff87e50e3e1a2442a95cf0fea4762b22c861226e2e8e42a864b0c922e8ab0ac52d2c2a36a4206870d005a1304a56833708d6574c17e56158e0e14b4b0a85632c3f0b1c1968c7d0fca066c4e5561588da14b42b48ee12b9e23a2ab1d615251152d62e4885b0f2e1c8ca5a4dff80b637faab0c797007d4a261ab81e907be4a2464c8411081e0e6ca53846d0e021c1caca96472c3e5584526950f149e291c524866d2c895586ab08a8315162a14ab18a86aac355845578ab7144e2a6451f866d036e591628b8986aac32024b1989df1b7e33fc5488a932ac22a52b0fd4ad005a11ac0179645005e1f9429d961f03aa065474e564794b617ec53456458fbe574c180819b2301590e0ea81970e594a261ef835703d21bd437d86a11936546c35589bf005a11ac3f285330a76587c5c68515005e4a24b214b8d948a29545278a4714a22e345245643ac8a1524b215645929e36fc49a89df1b2a2024b19528983d21aac35089bf005a0d5c37a86fb1936546c23587e50a76587c2998515005e0f7c944964394da2a145438a7f083e140422e809f2b9a1cb2944c3df2c7e4a24b20c5fb157958fe2fd8ab6a51317ec53d8a991b2a107c280893108ba2e2c04f928906660c5ab0fc02d295a36d618082fb0672025a235c7e30bc214a46da445b8a6640e20f4c46b03d2116c3508b01207214ec2e6956dabc2003a22dca672c3e11ac22d81e90dca326c37385e52ada58faabcc86b22dd116e0f4846b0d42116c37b957d1935465e76e881c88b7299cb0f81e90bca11ac355845b19361c442b195730fd2271c5da963d14d1116e8cb85e50d560f7c22d84070dfe58ecabc94d10c422f04a898a13149e2944515876b06465832b1fcf1d0fd6271c5da94dd2c7b3b74b195579898255e2b1dca5b24562972b0ac52d2c2958e697d96339ec6207295ed5951c8e13bc2204d95956e2a6455e8d9514f53d8eab58a429e0302c401f45779ec6277a0f4cf0108d615dc0f4882d2c664af2780c46b0aee07a44168f010df221a2b1bc0370cea4772b1ac80d11153c0641688332c661aac35083570e221ecc76f8729096a1264a8d8265217e14b47808f57026a04fc2ee844f14ce3f544e689c5165a31245e08a451426293cb1a859b0b0a0cf418d563594ae188432c8a49028e32dc7f58419083e1f5c29187751f921b0ab19c6f710d158c61638fb3254958be2c7962d89da1102b14c53b29a55816528804b1475575e02f800e975314cc5d455c194aa17ec52354af9a0a52ba77ec16d1df952aea558ac29dfb05942ef4d059a0a2a320f4c46b0d4255f40f44da1a8fe1ca20f4c46b03d21bdc35083572a363684393872d033a1e0412381a32bae3bf418e5565811e15a28a0c499228107a60f4956508d64af635083572afa3a6ca8d8da12b821cb41688e1f2bae3bf60b685de83d355940f4857708d61aac350835707be1c44a95852d08124af42b08efd2c0a58a489fc499227d58a632c803f0b3605fcb145605807600e44de816302da05a43ce8069028a571277ed52b0a5a329c2ed849923de5814b1685b1065e00fc0f7831b00be003c1688efd2a0558b6a18962b9bfe1f9295ec52d0ad2574c24c91ef2c56329c31092bd0b2256c418395d4a57b58b453c8ab515862aec54b85010ed64af2b16ca690fd227145c08edd111629aab15d60529ed58a64eb85d7028a00c411e82ad04e94a661639298aacb)) (q (ReplayFast.packedGroup 6 0x2bdc208436986d21b1c75f84c1082611b483585e507be1044aca963b14cd423e542922b152510461b486c707363afc26084110a72171c5fd85e30c22002c8fc908f021e00ec6a483690d8e0e6c75f84c108222fec58091f915e60994aa5508f86d21b1c1cd8ebf09822fec5808fdda3f2563a5fdc3690d8e205675f84c1082214e42e392ec8d8f171c1ab88150d8e2bdc5fd4dd5acea07f261ac1370bc5205640a908f07f60f2c1e683690b8e3afc2f283df17f64d94aed931f2c762ad45448a79152e107c28085171ba92fee40a908f00163afc3638611079a14e42e385e3021e00ec3508d4906d23afc3638815211e1aac5808bfb15e6099441746c7902a423c1e6853906d2171c3638ebe902b30d440a86ab0d423afc1ab8fdd16020e3c9a486ff296a563a2e7c7e30b9e42c29a4cebf0d420da4260951f08154c7e55d8a8729aa3632975c50114d93f7661a83690b8e3afc26083570c3e04140a1919306da216c3f1931e986b1aac35083691d7e130461a951f137d30d640a8ebf2b0a171c75f84c106ae30d4018810502860db43f182d505ae3f742f14c3586d23afc2609300902b1aac1b485c71d7e130437b951b081614e41e585e3026e042c0188815071e41443df87b32d124fc240ac3690dee546c75f84c10b8e102c29c86c7a5d6178a1b4c5c71d7e13042f2835707be14b42ae860d0ac64e4c30594212d0a215c89b885b0fea1da4ad1906b1b0a0da4363800b079a0fe42f1870d25f2043c0ae80e315e6007c132826104c60c0c11481dd102a2a6453d8ab7155e360c61a8d94902b2984531866d24ae26344c18bb50d2a580440a963286d350842e38ebf0982568c8358d852d0a0d5c42b87f52726158c306855d0a5a0da423883f9295e0434085817d01d254149a4831686d336a48f883690bc55a162e38ebf2d161834296968503d2002c1e683d10bc6043c01d8d48ad0b3afc1ab93932d0a090c579568ba8421bd43808da90b8e3afc260906b1b0a1c0c8f895a90c164e4c2ae85e515a6563c76f876917e6537476e963318b2337ab3cca9914f6310455b55db8efe2b4aa10d5db1d7e171c1ab96790c165082b3cc3572bb6171c89b5041ab1e174482055db9d7e15742e384c12bb659e483594d0ad1308eca625679abb61a84200924b03d1576e75f860b2b464e4c2b185e52d120fe438783d1079a2b4c579958f0ed2098cab994abacf2576ca5556899d7e0d5c0f49685a726090c91f87e10d1253ec85855a39d7e0d5c3508ee5880207a4772923fa7261cb42e894ae9dcb090c9c94c998dc61bbc2094ba384ca1cb22e3cc991d7e17242608ba31dca191432185c7247e1bec37791f91a9148fe2e38ee50c86191464c8ba31d7e172426084130d421b8c6a445c79d7e172c1ab93930b8e0fe491f45c79d7e182c2ae8c991dca19145d185c70982568c83591f10b221f944339684ad0f288c55e8aab14a228ec50481b7064225fab42c3070ffd44ae5228a471a36293a772cee50c96192475f85c909825a14b4391f922555a1e75f8ee50c9619242e486a122555a167728ebf2ccb4e4c32586492c21568e75f85c708025992772cba319323afc26096851602182cad18ee307a23b94b4356859746326475f84c11dca3b8cb4291f92d0f104c3779586ad0b3afc9c995a307f23b945d186210bca2b4c579876904865a0e5358cdf13d627c45da897729d65a0453d8d2715795a06530967f903259f63998a64ab473afc2e58357247d3b965d18c991d7e172435086e31dca1c9a91fc1e92083568cb3390b09747326475f85c909820d5c37a870120d647c42098ba3247e191c4eb9040974721845d1523f9d7e326437a84c10e02104c30593930ac61c0cad486e90b8e18845698af30ed2090cb0f8bc119be2914524923f149d59ee14b82930dbd59d61499674aaf705348d654af859e42c264ccc9907a2003475f85c909820f7c5698af3227e275c3b495c3007e192cb3d94af26ce461c01582650c3e552c6a4967d08261bcc26085e507be55eab3ec86916cd552e76f882ea95f192c31085e504862c04a579531100a20fcaa589ecacf7326475f85c907a2275c89f803f0c962b4c3b48af30c4217949c9860b04863b6c163967994d23b74b1e89df13b22f7c5c087e9107e2b0aad1c2d5047e0dca64ccebf06ae07a416785cb0b8e0dccad1824327263262ae1c6430c8e00fa78fc02d1e3d46268c495c2acef0cf418b4ebf9d7e0f441e69140a75f20cc1fe93aeabd357a43895675851a09d2b39c517196d59be27184f10f95450629c8529228244aab34c9931881598e4308df4ac63599c3f2436986d21cb275fd63103d20d5c75f96712cd259bcb3184b52cbd59a61ab81e91d7e59c4b36835703d23afcb349671a3aa175cb0a566facda36de3f085d71b6d59b68fb800e9c9f0b54727565facc6175cb0a966706e6090c1248031027e003cb2f9520acd73524b34c5d706da599e16b800eaccb4a4c0f456638bc259861b0872cac2b0b54b0a565f82da01a291dc64b05ae043488895209d7f58c40f48357163e176c2ee93eb0932090c75f934906d53afe121810b163e0d7c1378ebf2475597615a87caacb707ac18a8225034d59660f59606acaf3c745f4565582160dcaae8c6eb2ba1594e1c78832aca31a046d7564f89da339e3428ce6ac9b13b427886deac97) (ReplayFast.packedGroup 6 0x3d6c52a820f02b21fa45278a510ed627145c0867b29865622853c6a9214d477e0468302959319cc35f496b8a5a2b22107cf5b02b2083c37f94dd178253ac37f9605225e293c5098a2b0ed60c8cb06862112d538ce88a8e3303ea56428abc5951963118c2c7496bac0a293c3b58a1314560c8c3f589c51702271c5da867b29263734a8a420f8fd23d6c0ac871123be07fc33d94eb225e271c5da94f3041e32c44b585390a76003c0e186b50e62441e94b8a2c996327145c08ab714f62af454c876b22ae48fa107c9c51702210410782bd20a525ae8978f5b02b21c448ef94f3138a2e04a759635138e2ed40ff867b0c4220f48838cb1252e358c39885e50d6a176c2ee81c3039a124c4b5800e996328e45178cb1146553ce4e28b810cf614cc3f289bd093652d486594f3186a176aa79c6212c692ca65f58bb5252e2ca45ab51df83fe19eca75912f14aa29143f48a51149e1dac4e389cd138a2ed45968b81108220fc0ad86212926292420f8c410c7e1b1433a828523bd524e29987e505a20b4c0079107a43252d42f29492996318fc91f496b820600c2107c9c517022104829896b138e2ed45ef837b252e1cc41074ba7aa964e4c65841599eb644bc37b867b0e8e056455c8ac314fa2e9c35a81d103924d9c249849b00624ff40078dad0a76040c0438a8d00d2027ca618a9b083e441a5d3cac514ae1be43a3867b225e290415e837b0d6a2b0c5148a41064606a45d34159a25e05643a3867b0d6a07447ad81c929e5559e33d8d72a9e74d9c24d94aaa98714cc6b954aba4d2362c0074dad8a5a024ca5541599eb61be40ac951692171f944bc819905a62bcc007420f921627b41a68841046a36b20accf5b0e8e1bdc37c912f29d6083c5e08158a47f107c4e68b2d247e310436283a3074a58da719c19d222927a61bd82bd0699056633d8a55148a293c5098a2b149227a419187eb138a2e048ab8c49139a2cb420f8e331d662fa4362815903c2245a107d4dd041e4a1e5e08a4e841f2f04107457786460c9c4fb420f8cf627a45158a1306461fac4e28b81148a53ac5f488410c42083c4fc8fd12b8215da107c63102b60c8c3f589cd110a004c48b81e1041d27a63b489e8a25f1a9c1b445778aee58f27adc5d70e621a7c35495670ea2432c0829585059e492c7ad86ff225e56041ba8a671faa29ac4e38bb5136a29a2897c1050bca050c306836d074244bc7ea8a66a25f29ac4e28b81138e2ed46e594c3157a52f43b588469eb7492c16795850e623d6c5338a6b14d204143988805250e56027adc2cf020a050c306836d07423d6c55a8abb15862b0453c876b225d3d6e3f48a6b247e530ca79876b1eb5561608282c923a255d4ac0c3710e3a5602897c5e51b9644bc4f05581a3ee17843f1853906e255f6125800eaaf74fac2ef87e30e3a0dc2ab3c7470bad552e9c98ca6aa7729ec2fd8a6caa73548458f552b8c924caaa82c36d0b9644da1b2c365092a178a2ebc1e90bae19ec35a92b72a0a547c5f79041160240441c88031092655f2820c67b04de564c8209010aa3f19ec37c87b312f21ca2a82d53b10594c0658094a4a4070b5c90152b7984e0744580513f859e0dc25f7c5392969175e33d930117de44fc2eb94e72a71175e89f8d490936175c2e985c909265854b2f966a97df19ec9808bef0a7214ecac684990bb249a412596150e52539c3ce4bef83d24c045f7867b296a4adcac695050926126412581c70e524fac018879d29ce464a95bc2d7021a4c7c58f85e32b26539c249849900624adc01f550583d2003ca5ac49b07ba1c9c2778d48a95f475412581a709321ca414d879ca9574e4c2b65421885a0f729a4c5390bba176c082848f00614c7e0868b1f21620db42f19393028612dc30f4ae195c2003a988c1e90d690d5e4bc835703a54c0633d86f903d24c0498852b782d64ada988c67b1fba43ac01f86b5021625e4579931103a60eacb0a531184de071cb338370a6031ad40e482c92a554ade0a08068a47f27145c089cd165a210475987d12cf143ae3c190eaa3f34c440e950d7a3de16527eec4990f021c9a772c5e527262074331824f2af53afe1c0881c97f7210c41f82890bca4e4c40e8663049e4ada57bc5650ada02442d8489da8624e2240ad0b12725171e0d582bf03be2272209c02f26010d5e137836e83d33afc260836903d21b8c37785c7193218342968da906ae178c20992f9102a215c42d87f521ad20561b481e90dde3afc2608c990dc6171c209840d20d6361430586e90bca2b4c3b49683296e52f476e8cdf13d62ed440c86c78e662982209c36903d23afc2608c990a5a1b8c3778af683d30da42e383571ca607a2208c539007e042c2f141e986d23afc363860b0982104420986f30dd611b440a81e90796171c58083df15e6098cac048159d7e1b1c3058b01098220541cd8fdc902b0d5c75f86c71602173cb2546c786d2171c75f84c10bca0d5c208906b0d8e07a40058539079a178c09b92f9021e2ea456995d10ed24bb41fc8713284e52aa363cebf06ae20549c98bfb0ba242c43f086c697f720541b48ebf27261a04ac74af7a3e236ba40ac81508233afc1ab86a11dca1042363c243247d10461b486e70dca1a842e38ebf098217941ef951b0816002c29c83cb0bc604dca8f92f9021e2ea468b956686d3171c1ab8bfb06d2))) (q (q (ReplayFast.packedGroup 6 0x466408287e9138e260c5da934126522aba9a0c7311b9626d42f283752af54ca655b8a7b26822a2a171c15905c6298298fc49323a90b8e00b870505c618848cc82432d1218848cc82b3005e14b4b45800f021a0b5c98f85e30932219428693ed0f9530c673a95c885c7005c38286210fd2271c4c18b8b176a273459682e3138a2e04b458c3127d614cca5e932904964f92994c7e30fbe1ca439687690bb23acc1d0837298631884b459329049609249f2968f0c3e124c618568f828204142f18499001e4c8e16b931f264600fa994c6212d1e4ca430f568f820a050c89f568d8a8a124c396568b8d0e126c7ee90eb0821517e3b48eb2a66f1434a88532989261cac39687810f06517c3ef85e28a8b0b2499b803085c7104cb3a9219163e4ca453a8a85156e58fc51c83ed1632152440e855105c61512994c243001e1a2416a90132c0e1da499456898d1206fca51c2d529455a163ef85cd2b1d5a0e00a84ab08a959e613a9203037e003ab3ac3890566090c0e58274ab030b248e89580acaf14cc08682d7263e2f241b995a78c8e5646124803ea9bf1a2416a8f088ccb44ec332494385ae4c7a281c029112a250c2814ced8eea108c35f450395b6140c67654d981165086770800ea7db1e043c1943c802f005c5335333a4ae077418a5199a7264fb2108c6870936508200bc15914c2056438780170cba14b4108860b0e9207a4419964b0aca2dbc88185a520760cf48cc85dd219e002402b86591dc64ccc0fe831aa2174e4c2968dad01265362108ca63002e08440ac870f0cba1e7c50a95a70892537c7ea9657138e27144e787750eee260c5da8b8112ee28b45348e7522163564ac654dfab4e1fa44e389c513062ed45c08c2310860e8453480cb2a3e24f48068a4292cf17949c9881d04860dd461942118422298a32ec74b0926142c2018609098d0846ad38a150fd227345969637138e260c4e78977176a056438784490f3e29a449e951f2b21048e65392192602440caee94de802f298c00b81590e1e08440918a60836b2f045264123942a1d240f48547089206d452d87d50fa619b43a4879f0fd2271c4e689cf13062e2c5f58b2d12ee3cfc32e85e5024619843ba84cd0d7d1976409879f2c9619b478e8a2d273206dc874865d240d048e2f28b010a96198c330824f024506d652d854708921fa44e28b81107e1ddc3f489c7139e260c5f589770369151e3a484930a16183c26341b5984619b43a4879f2cd617942fc85fd2c9656344b381b504be2dc42a38f1d05da28b2b35c6630cc244ec44f89410a060fbc2558694accf124cb2fc50b098d526e0388e7d2935592e85f88328423005c0ac870f08921e7c1088a83155e2014a6487e9138e27144e78bdf1b762ed45c0897724c2207441f8c230cc2097c3bb84ab2b19084600b81590e1e11243cf82111432289c40287e9138e27344e289cf17be36ec5da951f165a2e044bb926124e6308c39f958c8423005c0ac870f08921e7c1088a8b100a1fa44e389cd138a273c5ef89832a3e2cb45c089771b7624f4b1b8c232b1944b66118f83108540367d48f828423569c1084e3f947e54fc69b939916e219761f3900c84231fa400b8211064629a41d3c9c51702271c4e78977176a2f7ca8f95848423005c0ac870f0892084212cc0590601084633687eb138a31244e38be90eee1dd45c08843074e273c4bb8bb517be29a4a8f912d2b09032e8e882c900e30db41b581052c19005e0ac870f2c02298c50a8071002e1faa038c3271c7d005e52d89cd165a58dc33689c71306273c45f8885171611240388023004e259c0da825916e208441f3862d0c6218cc8bb889f11461474446892b002e109403786bf0a9620e432e8961009a032a818d0311d6609f4142820a9c7f18844fd862d1c7e2972ac8c6310c662b6c44f889512821804281881d024a19a2038c44900e12666343899880e3273459696370cda271c5c5862d0c6218cc0389591114558de0f0877724ad54c654583ef2a6212c434a560d848600c2a8fcbb513061cf497a84ad1b9544b633689c71306545449e89cd165a2ed40db92350d322254449889707ce24a4a8f8fe7225a21d2b00c15914c132c600780bb196250c2ae8cb0127d5568e24984c6a46b0e0c91a55919256547aac6c029112a250c56d85032b1344ec3334d2f87be34bc1b4491984c64a421d3cff32736145c0ab804d0aea00dc860891905860e9aac2d2610bf636ec08d939f103901c63198070ab07181487a881caa3f00140ef84250d8554561f7873d0d2940361918743132e267444d807b201a21bc17454f3817610b40075405805e5012a55d3db295a4a62980c08b2205175ea5594f282b344bc0ac874f0cf61ad42eb9300a9e707445809010a6031d3cac1826f260152ae137874f0cf6072485f849326cd48fe58088328baf056489787590bae48fc33d86b503a2072458093672022124c85f523f82b244bc3ac867b0d6a547c416905104de2c020acc15914d542a6302860311253d6e2f18137219505660ac8a66935b16944b5420f839e19ec85486b482b348fc1078f5b02b226b43f45493815a003a5f7c2c70d6a0bfc33e867f251126b6a758a690cf6530c4e28b81135a58d441e94e8935b19ec4e28b81225e20fc53289ad0e622fbc35a81c9295526b64e38bb5139a26cc4d68dcaa47f) (ReplayFast.packedGroup 6 0xf0453d8a8b05c6295451f921304ba0af43f481b11336271c25889612d061d0a1e0c66d29d644b41e08605148e28c43f48f83857a0dec4e389c5176a2fac484951f1702358c99488431e6e3e0c476812b02420bac0d888fc8c0b19b4a7583c107da484c3f489c7138a260c5c58bb52a3e2e0465c88430e7e423c3028a2aa25b29145368a2f0fd2271c4e28bb52a3e2e0499492352259467e53a8aa9150a2adc51c88050fd2271c4e689c513062e2c5da89351702356491a883f10860a248cf889313421de426d84d12675467e8d787d724652676382899d14e62abc54188050fd2271c4e28bb51702312441f88430ed20e84a6f96731522595c0078687093625ec77b87270e5e041412495c32681267638281ff0f3e19b48cf8a7b15160b8c51f83ed242606e40d8899b09621d0c4cb899d1fce58ea8cfc66d0e0a1e7c40287e9138e27344e289cf17be260c5968b8112ee49cc611919f14b620145c0951f176a2e2c4c1866d07da484c65c825d211e56128cfd66b14d9423e91a81b111263f9c46482df0a990e9e0df8159002e1c143cf908f29d60e9c55b8aaf14f62a2c1718a550cda0f0490987e904ba27144e78b8112ee210c79b89631fca1d0a1d3d08f29d606fc0ac80170e0a467c1d38a75150a293c3f489c7138a273c5da8b8112ee4ca441f884305120e94b1f91ad232d467e16c870514e62a0c3f489c7138a273c5ef8bb5170225dc7f295848c0b3e0c302837f232d423e0ac80170e0a1e7c8478ab7155e29ec54582e30cda0fb490987e904ba271c5c5919f0fa62c64b0984b11e25467e0ac80170e0a423c53d8a8b0fd2273c4bb89c517022abc1718ab70cda484c12e81bf0f3e0f0441f87771fca1d0c4cb899d113e226c89d919ea11f005cad981bf02b21c144029679074e29d454283ed0fd227145c0883f10861da41d094df019600b4a488687001e58fcb2b908eacf3201416c8a830fd2271c4e289cf17be2ed45c0897710860e84065849f2b090e9e0df8a5b100a0b641d387e8acd754ecb3541bf837e299ab3ac5ff0e7a372ab2cd257050a2102979c3ed13062e2c9794ccb8aa2152403d8ccaab671d34b3a557b848659e2a50c52d0ac94fa61c481cb05920bea994c73f06fa26d2645c1cb25310b8e6459328837f188400b870502b206fc398874d1d020b8c9f48aaf1506235e3f489c7176a4982171c1bf1d021d3439882e329d618840ac80170e0a07fc46b93e98a5a4e4caa585db026636a488148d782321fa44e38983176a235c994907590324a5cae048d78fd2271c4e28b81139a2cb45da88d72af626d440c837d0c6218cc2fd85ff2b922a12618d4c91ac506feb0081bf03d20b8ca758621002e1c140ff879f27d230c455b8a7b1516295433692130fd2271c4e289832652097446b82d9057a06c44cd88c91fce12c44cb874291af2a2c53d8ab70cda484c3f489c713064ca412e89cd165a24245c583ed14aa1e7c2da86310c66235c79f96131e25235e3ed851d11ae06140c39257107a1ddc1aa834d1132047c83a53e98a5a4e4caa585db09262b1c8814c318fd20b8c0df942929d618844e389cd138a2ed45968b81294230c42f295c127d227145c089cd165a271c5da800f266e051c3188fa90bf617fc5428a3124e6227caaccd59112530c640e8dcb04be30c2a50c1bf05c6188400b95b329424fa629d85dd0bb6040c9f454a18c4252744e38bb50e0a50a4a75881d06ea003ca50933701fe17742999558a66f1a247ee9336ac77584c44d557b938e2ed45228a472b82293c657957b103956ce00b82e329d606fc4e38bb5285218842f2963b103a0b341ba95b3092600c4112c141044a55d2ad9c2cd0a76178c02c95b2844b089417e5429801a1a1ca14563b85c653ac4e38bb50bca207400b8375001e0704165957529430b2c0e094a0aaf71cf44e38b8b148a291c1f6855102524e7aaacd63b14b20fb452d545f801e4cde01f87832a0506fe0f482e329d618840ac80170f3e093c0df8aaf149a18c43f489c7138a2ed45c08fa9266e517c51b8d63252e17fc33b545f949a00bc12795590bca17fc091900d28bd55660e59658a66f05645268aaf29925a246b18a36837f00ac0f482e329d6188400b8705266e14b40df8ab7297a19b43f489cd138a2cb45c087232af6003c05d82d30b2a5564904557b8d120904809876910820e844de965a99f7022cab947238d0e126c1ee8cfb1ded06fe31082e3266e07a400b87052d1e329c39181bf00b2440a0dfd2190566003c1cc81be986330c440e47238a5a176c159802f0246072c57b87690e46440c64887e904ea0bdc00f89cd04522cb4abd568f85c6093ca7580170bca5a3c3f489c7139a27145da8b2d1702465c618cdcb0e7a18c43198c311ac60dfcae48a38986328ac6188a4ead1f1fa44e38bb503961794b2ccd1325314cde3108159002e1c142099219056600bcb2c9337001d59663448241137a5962b44c4132432005c159802f02b21c14b4493378a7617742ed810909324e8c99b5689801e1a2412082cb2cb15a0e7f38996837f06fc1208274aaf7077492b8a6293372adc53d8a8b147e19b41f692130fd236340d889c7139a147428d88751fce2e2c7348935133622342a8874300f25a0a9f6c01508a94f96343849b12f50966166825885c718840ac80170e0a0b8c398874d1d02)) (q (ReplayFast.packedGroup 6 0x3f3a896c61b05c6003a85bc5390a764f6284ec24b034d423e00b81592bc9403609c813b05f93fd6543898b15153f9654a898b15313e0e15e837b16ae0b9c0d88251009223f4a3189e89eef012403f40cd8f9603343954ee58b4a478a67bcfe728f221b2666c4151825317e3a5931e986307540cd81972d19005e00b8a6a97f73a0499b499d85aa0dc24a8c28b0f9522be14a836c906b0af44644723857a25421e0c5db19ee177a11dc23b06d50da6305924286bb3a043c18f14837f260c5f58ff512c1056e62f89c681930af40d892f3199a258200bca6702b606fc00b815906d203245304185960217242e583c08193298c38280c90e9207a433681850a5a20cc41691030f7e1ecc09f87e9139a27145968b810e46568c018838f04ca1ca43f0835d0f5b2034521435d90860e84af741858cda204c382879f06ba1eb43e9880d148a291c3f483ed2426271cb098d8d1306061465c47ad8e0a1eb41aec0c90fd227145c08749106a211c1d0967106ba1ecc921435d8e920d74a4d8e7d005a124c4579490906b1da441a802d005e124ca488b41115f47dc41cc687001d20d63a4835d293654f40b7849b266e05bc7bb800e86bb1f84394835d106513769d8883481931d242f28b010c1617242e587e9138e27145c58b81078220e40648a6287830e3c121958f0fc20dc21b4c15b037e005c0ac8a6114c61c141e0836910261e7c33687e9138e273c4c18977115e1f4c406899d148a291c1f68cb924263f9426e499d8e9220b441987b326d62672457c369115d2b1e16f8c70915f1fa44e28b81107e1da442183a1133a1eb652d87e9138a2e044218c2310261e7c5218f37115e258c3d68a58933b486458f8967a9be003a1b4ca630fd227145c089c7171617941b480c9107320345228b19148d0326580824f0bca204c3cf8843184629645218f3714b622bc4b180c882b7056c5334605801e017c2ca415b82b206fc00b8a610c42056c1e0c74903d214b43058ca70bb620cc90c882d2206124c3d98ac72bba0e3ca7b415b8e0a1d240f4815b29721fa44e68b2d138e2e2c4c188130e0a1e7c336860507821f4c41c8d8314fe0fb49098cb91e7e1376b099210878319b43f489c70e921c141e084dd0fbe1454416883312c21ecc76f872909260994b258031072218b444cca49057a28ca302c62d14dd13763f4866d138a2e044e68b2d0c421d24409879f0bb6137452c849310821afc92b8d832c96296c1428a33242642740dc88af12c618121e0c70507810da658087492d0a0da20adc6210e9214cc0ad860b194e176c2b291030926166cb25903a82b7298c31087e9138e2e2c4c1853310261e7c336836902b61f4c4068a45148e0fb49098b191972584c0c2c4b12421056e33687e9139a2cb44e38983138a2e0452c84dd10821afc92b815b050a296c26c83ed242632e40c2825d15b6407c7fc8d8c89bb1fa452c866d138e260c409879f09ba1ddc3198a5b242632e412e889910fe2b6c7fc88b3133e03223d6c7e9138e260c336921319720974302cff901910f063f48a590cda273459689c5170217941e088410d7e495c0ad828509b2296c1f692131b1a061488643c189ba1ddc3198b01049e1794409879f113221fc56d88b3133e296c064c66d0fd227344e38983139e25dc49a8b8b07da484c65c8d8d0aa21d0c28e901f004a13f492d81b108aa032403e43698e925a2cae8838f056655ea171c2d1250506fe533815914c2302c1b494eb037e181417180170fd2273c4bb89c7176a260c42183a114c629a43368c231a5e0f043d68a2d1f06290a3d6c52d058e440c76d95ee87832fec534436998160f0417181bf002e1c141b48ab70cda1fa44e389cd138a260c5968c491a5e259c4ce87d32b7a30c4b2b800f29be58543d6810b266d30c61b481bf0fd2271462480170e0a0b8c1e08ab70cda271c4c18d2f139a2cb44b3899d0fa656f44e789770742211c3b48c311dca003c58f91c31eef0ea4a904ee58d12092c5a082d51df21ca424c802b0e6246645a7864703522fe4a724c318e0a05642f293930cc21d3415984f52a212676296883f10861da41d094df001e043416b89432cae42c41b68ee3272654e40b6932d073d259e296849b0e46041430685e086d30f0430282e30a5a06fc0ac80170e0a201441f88430ed20e843f489c7139a273c5ef8bb5165a25dc4b383691862298c402883f0ed2210c1d08bb512ce537c144866d184626746ac88051eee227c0ab8e1314b926761d0852d133a28cc08682d723ee384c8588493013e4cb40184c31900a20fc3b4884307422ed44b394df2cae003c343849b2432444cae14967a7261d344b3499d8a5a003c772849b216e1c8a1e0c2e3002e0b24ad983c127261d2c24991d523ee266e76d800e86d30da46d490b71d010f06ad983c08c0b06fc00b870514f618143828a45100a29d4640897313be27b49948c2310863ea480685ff0235181600b870514f6201453a82e3037e1e7c3028a2f0fd2271c4e28bb52a3e2e046ac8e7514f62014611883f0eee1fa4441958c8c0b14b438282c92b664e4c1e0874b092607a48ea91f715ee003c3438e4087834e4c065854500620d9c6d6958106d10b8e1718a66874f07bc01f42e3837e056400b870503fe1e7c1d3919f133a0b8c5578a4d146e1fa44e38bb518610b8ea75919f0cda) (ReplayFast.packedGroup 6 0x7a400b82590062124cad187bf26bd096600b8259044a1dfc80992830fbe1a1c99d8ae720de44dc3259419007d4a0e3bf901325054cee387801d002e1dfc809822503d21f7c3438ae724fb472c837d06f265d472e00b913710aa391c77687bf239541be325952e84b34964112801720de49f412c94f500620e743ef87e10926574ca8042598efe404c0e5933b1fba1ca439395fd04ca096299dc3350d0e43dca3b527d802e1dfc0f482250e1e599c018901324fa4a0e7ee87290e4e57f4132826304b3126c007853b04b200fc32585dca4fb1f84343800f01060cac4e55259802e49641c5810516394966112801723ba090c1c48afaa3bb07a43bf80310926568ca9e87bf10a9089600b822520df217c93942258826005c837870f23ba50a492c814324fa0b2c112527d8286003c1668224a4b3104c3bf94f50c3e1a24249935d0e56506412651dd859247740a18224a3bb104c3bf94f50c3e1f7c34484930e56092482b83b11cee423ea95803e815f02bc007506f8826005c3bf870520de423c92c91dd1fba1c9c2e49277a66244da92cc413002e187c92c927189264d7a847c7050826005c618908f24b204dc0a18b1ca4b31efc382801d082607a400b877f29ea187c3ef86890d0e124c3958e77226e391c77691cb8b5e11e2837c705002e41bc20991cb0282050c1958ed0a3bb1f8434481d52ae9472e209942929ea0e743f0868903aa0c0487bc083001d41be00b8705082630c4837908f859255d4209877f0c3e142c6fa965ca0df1c142098c310592005c3bf957529ea187c3ef868909261cac1248e7720af44f49c191369cef213c9d285e29023023c94740f18cda1fa44e389cd13a233ac4c189b3165a06c40dc92f502b20fbc1f382c10a3a2254014896111be23dc494881119d20a9c3d287ab0eda3c1c0788055014a109493e4ce9965a26cc3b7925704f61e92665c735112645d41748fe70d26153263bce771fe531a63b787a118ee2b6a00bc01714d52df639a8cca96bf574c8814017ac02005c53341598cda056223acae90c2206ee57f883082b32d3c576869481a3145c7164017a50606ec51c8b7d140e0c943f589c51702271c5f5801715660564384908f01a231a43988ae9023211d4542852d16be33a43e8883f0c4252e42ee859715a933a651c8a07064a1fac4e689b30f4a27145c089c7130634bc6748b6f04fa4cea5afd08f0376005c06881590e1211249418b7d18d228e450383250fd6271c5f589c517022acc398927108ea2a142968ae9023231243b98ce90fa21f5c3378b5f1526165c2b4813f27b12d7e8e5922316bd33a651c8a07064a49c43f589cf12ee271c4c18ce91a5e1a540dc8b6f220652e481d8ca7219e19640a38f0720ae2bd223ac325156601e48ba90f708ea293a56ad03b0ad106ee0ac80170e16423c94180d10e6207fc574811903762b543f4876b138e27344c189b3165a2d3c97a87a5183630440d881b904f6226c8ee4ad5802e0564384870b03fe423c9418b7d01a21cc45748119037619b46348a091ae2271c4e689c519d6260c5968b81189206c469792f515aa14b48818b6f207604fca5b8a95194e433c2f088fb19da196438e90e714a2203479294e90a4641ba56acad508eb2bfc9ec41bb8cda28ec82987e919d6271c4e6898313662cb43d290011822095493b81ba81a3056400b870b03fe1c24224908f16fa11d49418a39140e0c943f589c717162fac4e788bf01a2529287bc325101a0af47389035198a43cc87b8d2904b63d02068ca07064a17943058b01150a093c03c8cb522ea154480f8fe707de223c449801902ee034256aca3b14122a1c5288d71064a01e440682bd138e2b540df80c51716146c28e81b103720de443a8aed112e17e42a84475802e423ca528b7d2506423c23a87e9138e182c2f289fb145a296c5c58cbd14b932c6259850f09ca1c9a5fac243240511d68478159002e1c24434947914ca2fd423a84630fd227344e28b2d170230440ee8cb10c423a4eb1a8a429963423c00b886902b21c240f4853304222c04385882f294650c48ab8307116a003a5fac0172506423c30581590e1207a4299821116fa184404e8b0117ea190c2e585c92bc235243f08c6ba4b2003a5fac01702b21c245fa846729a12fd60ac80170e161c240f485330422423c4348a6519623a4c3088b010c1e31ac132826b04520c7c3f58bf50d120b44b034cb18a6607ac65854798c1e4ec44174e2d901a3c947164bf58a66271c4e68983165a305c5fa84150966143c27185e329f6554a792c80d1e494dae2d2856496fb2df45334e458c1e20b25bed47916fa1cc47228a62a51f14b49474e4582b2005c384870b26d61fa43b5801b139a26cc59687a518220cbc7224b7d802e21a45be882d211d528e137826b045151e600b8a64a8c7124c9d853d990d220c29b5c1a926b3298c9a0c66d19d52fd6336876b1a5e2fd25bed08f02b2005c384870b16023a4c9a0826b065e006c1148a6514c607745be8c10a683005c847886918d54ceea5c88469d27005c8478869160218441378e7e8a8b04147498544a65b4864016964b072a0bec180821f010e04cc00785df0d121c740d352f3906654040468ae8a507423c00b886924e74d648d9525b92f64662908c6890496528a847d08f14d5470e9ba9392a35f0b7c34c519f8c42)))) (q (q (q (ReplayFast.packedGroup 6 0x48c3955057a3fa277a61ac4991c7e30d45734fd58932496a7dac295272a17249214dbd90be36f27c1d5412a5938fe7408fdc8197032c53349ab875a4fda40ac9ab14e5172e2e5881493572aa45419673152126965368a6f145e145c41a4999949e292452294cf196d23b62998645239654ac89b878d007e0336322816b02ce178c8ab90d68197005c06687b9019637d43bf938510a5238e1d78966819703343a4873101961fa453488a5938e2ed48838a4290b354b42b347c1a5be00fa2b3c52d0bba53dc2b640cd819a1f041b48859002e032c06687c1114a59943258649044a1dfc0f488e30e0a00fc99b81d70732268c296800f11da159c4cc48ed87321dfcacd885491c71c3c28687cb056200fa452c0171b7a1f0606681e90196005c3bf885f0f7e21641cc8e3f0e1e2294324864b109e4cdcb3289a32b4600fc00787c10062022488147c18f823ed411e9648914b21643df80cd0a5a07a400b877f114a48642ee95a31f05229642c8e3f002e1c3c0ff885f0f7e03343bf939320263f5447687e9139a2cb44e2853f0f3e20dc2da803f09923a647ee841507ae003c3358443008215c453186bf0d860a1c3bd89ab134a238c0f28005031a229446492fb14d13f5600b8d6d876635b271fc01710be032c42c8399019a07a43828e3f0c92192c99b81d72cca268c01f865d0a5a003c7da80310acf040c0448567028a16940bf4fb5847a4fc271fc0cd0cba216429681e9002e1dfc71f92190bba3e0eaee94f7220538fe00b9137019a4e4c00b885f019621641cc87050efe404c0eb93f1047a1efc7e5800f1bee14b40f48e990932118c2f180590ad536b61d68d6c90b3033429680171b5a4e4c9f5923b13462b9c325945e89bb36f4324850c844b00b40178998819b005c3bf8859044a13743828dbd0c92192c01f82b10f960334286823d005a26626dec77f10a5216611284dd0e0a032c00b885f0fd2271c4e28bb51892296442c91370c42191452e8e3f293a36f271fcab72ce62a2a6deca632c661f4c65b49a38d0e126c8a04859802e21641da933690b3005c427822510be21641d9910a90b31dfc2098dc51f96003c9ae935b0a76124c2e8872900621f840a0927c844b005c3bf822510be268c42c818519c1268e42f89a2844b032c00b877f044a21544d1c3af211d08963bf8225134638fc8ee81051b7a4a0a71fc77f1d5230cc6dec24920ad268e1d783b1109e4cdcb4589a32a72003a4d1cea9001e14ec16b88c38fca151e3ef810d1b7a480a26ec0cb002e496426e8b0119c1137600b877f20de005c065870f09ba151c92c81e92cce00c4a14877f0f3e1f04461800f266e192c476c3b5226d230e08c8837008214ec0818ae70bc217743258645109e00fc46187251f69230e78e8fd5138e297413b89cd165a2fac4c185b50e520a7c33581dd2522570453186c10d86136c3bd84211346230c476887105863e0c5578a8b144e54c471f4f83ab8224245f58bb5299255ac404927112c24e6c39f8f8314614a467ea89c7176a58e453445478196137492c80170efe37142a3931f026e050494888549b8b1a2439487270346371298fc0170196137492c94290efe151c09b8141252244f489b864b0b9200fc76f872b05261f84a325291a852003c29d877f26b61ca43f0927d80d205ac1d9959c8a8f032c92c84dd2852005c3bf94f500621f84249935d0e563d5ca3244dd8196496438781e9002e49f442f85471602137293ec0cb24b2005c3bf927d23ba04146b0801724ee192c324877f109e5644941c7290fc20dca93ec0170efe3aa46b080170efe49f40168493263e53d439587df0fc239dca82527d802e49dc42785c900e21f8476f5277802e0eb489b5259802e1dfc6d6925910be54ac42988550c9655742e48ce0a4b3005c6d6877f2026075c1cc92592a56214c42a864b2b3600fa92cc017082636b41cc877f2026075c9f8823d270a442e90c9535226d36b600b82258efe090c394872b075a048e6db91368197005c3bf82250a5a032c3dc8e810e9a1d2c3068cfb221615143528da9081a1cbc0069258819708940f480cb024633ee0158dac824707a42968017024600bc249860923ba2d7a091c03103961dfc8098c8b04ca2bcc67d800e81970894387865d0196442c01840cb802e089438781e90cba1dfc065812324ee214ca95927c82471974296877f0ada2b9c98081232ba6192c24d945ea4ef1efc00b877f202607a493b913d2b9549f63259610a4ef1c3c2968017109e44d47e5800f011615ac166944f0766118cad540cb875a032a847c3b1211d089600b877f044a1ee483752719046206c40495c0a4b34d6c42a51cb8c8a214a837d2df10aa54ac6fb4999a4e200c212cc53913310896112801724b20964015942920de1c143f489c51892472c8238009059607041948e00a08f003c0439046a39700aca14808d208e0b2cafb5047a052003c93482cd0bba01a43108645013e29747f9857d208e2a12837c0170efe49f43948fdd24b20964015942903d241bc8e593370c9649da8e5c01d0e1e00ac9ad91caa0df096401580170efe49f4394929120dd49f692c8259005650a411281e9002e1dfc3ef868915ce49f4382800f020617742f0864b0e4a00fc15880cd109e506293ec0170e1e4a0c00e927ca50700ac0ea906f811a53b212cd259044a) (ReplayFast.packedGroup 6 0x2e3429680f1065a0b1c96e912f0dfa33ec34f9405272600c48e093010aca169c1ce82fb03924764007848f1dd51a7e351869f17dd4b760788b8d058e0cb42968ee123f63b6c38395ad001e31fe980808b18fe4e4a5c6c0f1167a2e32963c2cb25812cf633d912f065a0b1c6b990a70a7614e435a81c9001d0336a4e87f310ae214c06692e116793a76ae789ca971b3a747f48b8ca18b0fb453e4fe981e214cc7708707058e1f94343800f286202ec8f7844116b2178c01d821929ee55ca74ecb8d1c6714cc8fd80f09c5723a404f90c49b2b38ac40c4cf7858e38cc5ac8e9d02d6311ea7383b6971b1af40788b8d155e2a2c4988707188d24c654c85170cda2af453d83ed083e140496e8d951bae18ac3178931125e260c5aa8b510d2a360c12e8fe8988f2e3455786bd01e2311c8fd87df0a7614e40078cf700761e5424c8ea1024647f267bc2c7065a4cc44748e9d2b72065405892a4988f2af456294bd29d61dac41f89ed189a263c9638c11013e311a5c6c6bd01e233dc3839533148e291452683ed171954ce53083372a6654f654a8a6f14fe54d63998caeaa67202452d9531264b29dcb2183ed264a59fa67bca4314c203c435e832d23f6297452d85390a76202467b95318bf659fc4ef89851b7e2f5ca968cee99ef0b1c33688091446590c007967f0306277c4ec89851b7e24f4a8a914919de0f9c0358cf718fa0bf444981c5295a0464018552d835201ac63e5529aa5229cc5558a83299252ec68d8a90aa5320dc7f28ff51316590453b94b7162954868fd832d27c614ec29c92a5299a467235eca6301e231545358a6901e2315435e852d0e061bd4a82d505148554462cc949caa0b47ec5e04c1f87da0bf417d806b0352307aa66c195001d1af607887010d7a5334a7a8a5898a3107c62854f594b629742fd94b8a9cb29245238a452b8252e2a66c0f10dea315438196190a6647eaa4ec533293a163a8fdc32d23f51af635e80f0a3f73b84163961f0fca476434395ce988347ec62054b98c5a2c52862d0c50af607744ab831505762582a4ec58d23de4d8a722c7631c894cb6996856aa6c7176c9b185e2916f19d445b5461960217343ab95e0a7d74864afd85dca7a3176401f40f181e2299a983c5fb260d4f1e997885a838f1d940e386b4a65b53dc2f1528394b628b469489faa4130aa441986b504de0e5a885c1cf2ae5250e305856692170ecc42d45d9876a216a24ac03b0016125408785e281e3250c06580f10e161d3c33d8017225e1ad42eb89790e5a124c394879715e63a8438884b3121614b429985d90b9a111c808882d278e09bc4268031007e04ec9e850b7a02217746e2c26f026a00c2485c943019603c4385867b0e9e44bc35a85d7121503c64a180f1225e1d3c33d92830d6a2c04a1481cf038640441cb81352a5103c600b80f10f2e1e544a18dc5241249cc42685330652442c85b5209802e250c0788dc50a66482429d85390fc61f7c3ca932d15d21c542ef80ff026a57ac4268830a65b1e5c3ca882d10662134704803f001e589cb2d52098a7614e458085cd0eae55b26e2c0f11b8a48642ed871f2071371600b80f10f2a51840788dc514c2451e3368a629b8b250c3f489cd165a005c4268b010eae07a430887691b8a1f9453189bd0d7e105412c4dc58fc21c7caa8920890b302f401f40f1802e250c42c80cb0e1237143ef87e30a7214ec42d914701e24fac574800f03824cb29f5d64b09261c9a078d1470fbe11240ff8813106e16d41d983b527d61cc4574811901e14fc651b866d147103c65328a6114c6296c0788a2ca7d720cc3948ea1048e099412651478fbe2c042e6897a9b8b005c4a18dc524e6517c9f8885a9b8b005c4a180cb0e121fa44e38dc510b2216c9f58a4314c2298c52d8a2d14ba19b415e91469b8b005c4a1885901961c24429885b07660ed46e28ee1058e1f94343953328bf2c04a00c8291915371642d8dc527e32b9c9984dc590b60ed442985e5104a37147e593310fa6126400785e300be016452d8a2d196a27ec00d832f28014faea66821122ae02ec187800f0d12390242cc52d0c16177442c92190bb603fc2498ae92bb94f6627784eb07ba003a750c7951d414da62779368a78f16bc9e353a58cf61f944de921908263d6a99dd33b273714b49afc67b20714cee2968f5b0ea6402c98fc26315e54a4639890cb0e2a206407f85e50bbd3d6e24d92191eb650a2941c1cd201549f6a819621001d49de33d803d0932496c3978727049a068c3a8800d0a263a647208442a4e318349c990cb2016098c394525b893225ea92cd0cb1be948ee14e8df6a3fb12647564943802e250c8eec8571ebe214a885c03f01620b1c904504795fa09941ce4da182c205ac0734943819621aa091c02d098a0f02065ca67002e032c09192770195174e1d8800f09bb14ec4a142258cf63f72065c01701961bdc2e9867b0efe1d1c11284dd1b41174e00b910b01961bdc37c912f0f721ecc322864b0c9219ec39487272a06126c2e985c923ba1fa44e2803f189208f4a7a904713b9477657b89dca217005c8859136a39707449c98af6a217005c88580caa28304d41ce510ba25e423e3bf87471be927a640489e8a0df329c881816729ed37d633d94e70e52461c35a476196021d848db4123a70a048c3dc8df4824709243c683af21d6)) (q (ReplayFast.packedGroup 6 0x52b46e25023819a20042d08533202d3356534845d019a200466a8f83202f0b1c2ee87e51bae51dc17e961f039645027c1c2c70a7614e48ce94cd1c0133562d48cd514d5375e02c8133012d117622e8a6299ef168494a445d819a33dc22e85a10b3a17946eb8e3394c238cc5164dd788ba16842ce8dd70fee104c9bb8f829fd30aec3ed8b2b96560bf27c1c2c705fa050404b800b286202ec30d844116b20a6401d83b688bb375c22e80cd19ef355c400445d819a1fdc22e8a430b5a179452d8cf714c219b4721ca6b29d628b415e8e1b14d133de2099377058e0bf417d8141012e187c004800b00ae130425e81d516b223a410b829908f60edc01d844688bb16a422e85a90bca296c67b82bb057a390c5198a37148252e45174e438b52104c9bb82fd05f6034c0a0808316b2187c0ca84c1001e14e45c64e3394b629a476e963313be36fc717ca59204627ea70dd63313be234c6eec51714b933de52d8cf71bba33545574ddd94b6335454c94bd162a29ea6ebc0cd0ffa355e19683312c3133de5628ab11a0a29f476e8c1f8cda0fb460f4cd594b253d4530445d94ae539452640f1898a12f43e740cd81e2033422e852d1bba182c3f98569194e15940998ae903d1317620f85011bad117622e80cd01e22fbe42e91dc930f2174939445d819a03c4141845c8d7b02ec8ec42838dfa586437e912f065a0a0c29d8539001e0b1c0e492c128162fbc04682a88d47294455f8ab3150e2aac406866d130d11760788cf706621c1c35e86a3019a11742998c6d293a1fcc70d85e5160229845358a6314b6007c52c876b0cda0fb44d78731105e528c0ee8c11131a2e2c2a88a2d00f227ea22eca6101e233dc38383310d7a298c3368993153629f46828a8d083e0fb42808d931bae117449785e5013e2d5490c8cd5137a317267bc6a32c311af607886bd0e0629924c3ca95296e52cc9fd46bd94c61a8c07886bd130e1c04ac0498781e231b429986a3019a1c344318e1b0bca261c0da4c1fa0fa15224c3c66d17824c645238a13148a543c4fc83ed19261f6c4c346bd81e21af43808a648d7b03c4066870d10c61a8c0da86bd11c3179492146bdaa262f045248a4729722912351ca6311c21a8c7f48a61019a03c4939945f066e1c1c4c9866d058e2a6c53e8d05151a0fb420f850108ba307c04f90bf072a1af44744cc7ab46592a4c9c76b14b229744c98d8291c31a8c7f480f1066e1c1c06682a1155619b407880cd05422a1c5288abf101a29dc16394d5152a52cc60f8e2b217e0e5430786bd8926536c1e046a381e2033471992730fea15ce93982a1058e47ec3ef853b0a7233dc007875515d2209c8e682fd032a02348ce42a190c65214580923c85071bf4196869f1ae503365318283225e4cec5348a4301e20a0c37e8a1501e21af435182830df61bf415080cd145a0dec4048a65225e477447087f50ae61da43cb884d0f2a3d5401f8445028e4e9405b8259233a003c0ca91c50e62432c9488e2f0232278415289b3202d238607886fd066615cc3cb884d0f2a3c047aa457381e21bec42d927726610a8607882830df60a84a8882a10a664e9414142a1850644bc99d86bd0d4603c414186fb0dfa544c5e095812b165704316912a85070a0caa980f10d461af4a7180f125ba5444141ca6914c21af435192dd0506299452180f10e6619b42d184490a5a14fc404910714ba277c4f08985131e33a45eb8d2f0d2a15942f28a2d057a34dc0d888d30a42148c43d800711c224940f283f10d86129c2b98902850729a453082830e6619b407892dd20b61af4386852d0d460a845248a6f220e14044ef89e1130a26cc69787a30ed2214c42d87f307660ed42b5803f29ee2f1a150c3310e660a845228501198e355c6c14cc78a5a1da4429885b0fe60ecc1da803f1f06126499642a18e6619b40ff8809220e277c4f08985131e33a45eb82a1057a06c446985210a4621c446f81e50d86243e20f8a588543277c4c28bd7035227844d9898f12661ccc3368a2f0a02335c20f845305421b0c0088e428507416c35e8a950d7a2aac33686a3147652cc53b8a5101e24b7438681ff0a5a0a0c6c1898d13062ed469795ff0bca329c2b291030b4e40ea141c37b057a19b4404852d0ed2214c42d87f307420ed47c185650ad617940359633121e277c14188ff131e234c17586c30a42148c0d88cc6a0b71af482d8abd155e29ec5628a99083e264c60b505b8d7a55045558a7315622a44a5d956d1b9a264c82d89ecaa831af4532898b14d54b7696e86a30d7a5504aa9c0f10a6603348ab859d017602f42c68431085a4bdc01f800f0fea0ecc7c640cd8a660334078554194d2298452d8a6514861ccc883880913be2974336851711a654ce15e8a2ca64b29444049324a5bb4b74aa9921901e21c1c35e89bd2a6654ee90c85330bb61f948f786892862003aa99d5332a8254ecb218edd2a525324546866d24f15606b028abea9c71c1ca71557b957a1dac562556d95561dac558410f8bc625ec032810f2abb00ecb01555381e24b7438386bd0662179420995332aa214cca14912d20721a24007943123de4834277935c9b6336c451b5551898a1d9aa99d5332a832abc4988a8aaa673b74a948abf151a2ac453e931d153550166ea952306394b7635186bd29c5195633f8654971b096424a84448d47) (ReplayFast.packedGroup 6 0x410a7d3c9471f4d2046306881086bb00ac1ae48e38f2e238a108c5390421171e33a85c6a6330af4af14fcb9f96486261cc80918714c2616593c8a60f14c49d052ff8a564cd297dc67926714b762b8946aa54319fc9a652918a5a4d8281ec1fb20793be63448ef8838f19fc0e352798c1652828e7c4ed29e146fe165940a9af719e46bd51a3906e53aa2c4c589234546361e6918ca32f09cc8df50d1912a224c56d81e310d9405e15e85fb101243446b14e1b8a2e32ec33086690c5e05e25f7c8931e8221b431795b4935f306c1f946a38e9e3e4a2b9c00714cd144617181eb076650720f1c76f03c61b02207c76d15b50f06530866d190d08969b98a5c821f1d1c11240c9808a23f2003c0cd000e465c1e080c92582043c9398533058e47eca2f953a821f14cc2ce858f10024d8c8e384b307361202064ca4314c6465c00380cd17de0f04207929114ca416c5308bc114b60cc452c866d0ed626bc398810f01920e8489640c9819228b2087c5330d0e486424d94291c82184408740c98ed619b44d787350e6e203442089ed13d626140648b50881f14cc2ce858f10024d8c259840f0736386a207c67b060e39021e0d197000e2fbc9489017019a416c3519273239e0ce493c82c70ae64864979840f104e42fc1ca8cc709260f0401d8510a39f465c0038bef2522405c066905b25421a8e3518a631c5b473c3b58993150652ec5398a370a2e360452687d11c591a8e3518a3aa0b719ec3a786af20b61ac280bc0cd25ba405c96e92a1819a001c960927317de4a8296ec007232e033496e92c3196319ec3a786af080a32c43a7867b0d5e101485e86b107f6403ca6689bd0fca46749f083310fee25e423f8c2509de42d296ed291232e298c5328a6114861dac3368a5b145a034652e862d01a14b0633d874f0bae1ac2950d197065a0b1c7c185730fca517c2ed84b307361c64663529197de29aa8a9c41522a549e619c88291602517c163880105f60bf40e280d323b149de2ce858f29e616328e7ca9313262a42351ca51057a1a8a62eca8d157e2ac454d8ab91a0a317453e4c93955628ec5048a771926288a8cbcbef000e218c1508df32c31450643190510eb2390c416867d160209bc1358de729321f3a895c7cf1d3e14325f7cbef000d390e7228759217938ce42988572a561e347194e2f8a66163c33d87470fca1ac40308199001d0b7e807962a800f001c16f85332749336e7f48375232d31ee0e79298934b07248e7499989821aba2bdc0791b7e23fc5e692a105d90556a8d9058800f29a453180cd02aa001c2bd88b790ce4a022bdc15519b60b7c066867b0e8e1abc358951b03a207249b34155800e336c06681551782408c66d80071c860556ae08a4914ae58f431689df189a2662003ccdb05be03348958a43019a0b7c66d927714b617ec71780c10cf620242fd963313c625dc4ef8c4d1b7e27644f0956b019a16d452e85fb0d1645241ef86af0e62432c08c857b000e107cb39850118f618ac31791410cd1001e48385fb101228bc4d282bd161619cc33a8877000e21ec463892511e60fcc01384a711fa240c0aa80f88af7145c8a485fb101228ec53b94b3057a2c2cb3983e10af64c1c31788b69c5f033416f8cdb14b616b49d288010fbe145418f8e2f145949de6e788611eb138be4048e2ea2831dbc5f8512b8cf635cc29d8539001e441e0e48b46a1af1abc82dd51b1feb275c8c3872c99b703347fa90171fea0cb41638f831b8a336c2ee50178b520ce44004ff59fea03345218bc1202e408e4338df0a02f3fd4721c2df019a370652d8edd0bf6390c33d87470fae1abc1ef8dc0882f0ce420b4ff59486315416f80cd10123fd452d92c3274a1f7c28a853b0a72405ca66919d27c247743fb90c3080a1ab46588ea1088e11fa80bc6b307be17ec6e04ff5865a105c7c195669c5f25fc9508dc19b8258ca6d8c67d0d5d36ae0a2816102fd32be19d8416972b105427a847692632a4c51c8a21140e29d428b872386422e5216fc2df14d1117655b85a10b5224c216fc2df065a298416f80cd1002117439185a10b52296c2fd8caf149e2acc5498a7510124c72657c5fb2a7a145c9928c5d148a2024a98472394c6296c16f80cd08ba1c8c97f8caf148a34ac1638f83202e371466dc5e3082612dc9bb93530c3d1c8e52d85fb05be117406688092cfe277c4c28dbf0e4634ac811841326ee36ac5eb81a919b536ae33685fb14ee2d44a968daa8e47117452d85fb101259fc4ef8dbf05be1c8c15d87db1fd237142a5806b05fe09bc9bb8f830bb91c8e22e8a5b0bf62024b3f89df130a19b416f88d30a2a53545eb81a9058e405c95294bf08264dda16fc45d05be0334391853325da4bbc6368a630e46296c6d88e1b8b3a4f84240472394b60ccc2fd831f148628b452e89fb2ad61c8a16fca6305be033422e8d2b293a168452d8db194c217ec6d889df2bfe54d452c4db18bf626146df8e2f1b610b7e53192fb08ba0b7c3ec930885bf117452d85fb2c66277c6df89851c361f6ca998a51149a28ac5eb82df0a95386e2fd8e1a88bb315422e4e338a66167401f816702d6435c2f14d57a4f21f5c6e14cd59fea2a0a22ecd5714d2335422e80cd14b620042fd859d0b4238ca66aca6314d2117452d85fb14c219b47218a4288bb298c22e902319a937166eb82fd05fe))) (q (q (ReplayFast.packedGroup 6 0x9f635986af1f7625e43ae8b3705aa04141b941e190ba414472293b0832714ec6d7407b945a298452d947528f2359c40987e701a20cfc5318a5d14d629947cc85170c5a264c50a81b71fda25cc4d889ed234220fc42387d504fa1cdc0c9807b0bfa4f343318953024a54ca0c9c1b70c5a19b428b8da50842108c44a889b112624541c382a515b658dc0f08281131a26540c98beb20d221b2152c15702a641244ad895f165a0154902427d8a2e34dc3d187a51302262413e82a518922e5c82493cd02ae3c1a7f6c62d0cda145c6d28421084626146df8c4d131e4e947f693c9279a4124b1b8e1d112e2b6c052887493272974531947514ca296ca3c8a6b1f3218b44c98d670fce0344a9689ed29e2211aa9ac5fd02ef05dc331553391120baaa96cc4d2a5954c61dd8698aa5f260c5c593c8aa5b41243b5809f131e495c0ee94f5859e33caa78c70707420b3c19888011cfa526c18b83150b522c042498efd017e07bca9c54799ace1f9c068885d08eb11d4a3c882c9acf51d43f380d1067e53c46b38a68a9e70ec4a7254f1a8ea1f9c06894eba64253a659b94e5222300fc471c8e305ae043488854e5821658542e9c0390c9610442e952958b521c1c94a441189361042471c7970492238c34394e389361cba990c649227a12643ca8b4124d253e42f184132aa20d9c3954d6794d6359c5308a6313164c847f254db88265542a3ac7e701a251d43b0c8630ec246d2a3aca6914ba51d45358a5b14c21e7c3f380d1067e298c990c5fb100a536c9908c0d20ca055c8aad15512e54b8e167831725c60c72a6dc517100a41749908c0d1b9a0a2448b54d1862e0c7419881fca99f489400754a1908620fc1d0876929bd48963439224920316a448054758fce03449f9d66310c254ac9c18c54a65f00e408585dd0bc612dc754861f06e2050499191e9893655f2838cfe51521335666a8a8c9f471bf48564ed98dea4a02715c809101a2b126eed5d914c1344e2fd8b8b176a47a48a440d181a2299a66dc74f0bae4b0489786b497a3506416383171f1a3a749348ed8850719ec83840d194c62f4433680d119b6344c5168ddd14c20a0c9604ddd8cda219c5308b3d2501344e51680070c961924335832d058e35cc8078539265e56e266dc66d0cd6001c7d18ee31c0a28b453086f5065a0b1c92889a526fe07f25e8ca63000e03446898a491456291c66d8a511bba3b8c52b8e050ed6494447481dd013e41245e8895a9bbb0cb400386490c9651d401f4cdb865a292452394cf05422954ae093f31dc6295c76e8e0511d2027c824895717162ed466d89609a27034452d8a5d1c56344c0038ee31c0a28b4474809f0a2e18842bc8c4d13da58d45354d13800e37746894e61866e3982689c0070c9619246898a3f007e0cb4a3ac3b31f1a50649348fe89a272974003864b0c9218846898a2c9fd3559c8fd4d13865a145c40485fb007e0ecc474809f0af2255c5c58bb512c2344c7f451e79a8a349a715c0071f4638ac15094749c573b8c7028621145a23a40b6803f09c613c453488e924a20b1c196880914ba145c8f38a59083e38aa8f3c517013e1c0440085a90af230b44ab8195176a07f4716821323cd3e8e9f980069c5b20242fd88189b8350648fd4903865e5152068c0d114cd15ce081814481a315cc068890314c532c63eb87d1158a3e8c55e490394862974a6882d91b822f043e887d70cda18844818cb1294238b437e905a9c5b2ac47168aaa99630b645e08a6b14c2299437e8d8119622962481ca5b0cda18844818a689b83534433682d91b8245044318df30369370616c8bc10e060b645308dc114d15346325864929a22174336866b007e29843a7879729ce2152a68ca5b0c42290c52e8a690cda240e3eb87d105b217ecb19890313be36fc6268f330ae952e63e68dfb0f8d03460688a62a93b0ecc8b6c8610f1a2152068c0d114853776324864b293903468b68a5b1bba0342a50c5a900361c1c785865902da058c72c40d194d629943b580d09bbb15cc6ee864b0c9229a4a4ec85d0f8137c63838df0a2db45b452154998cf61d1ca73516d9bba45b416c8a6928eb2f04a38c8631be545b62b98ddd10c2192c3248a69007e1e347dacfb522d951ae4308df2a283218c37a91410ff5517e5858158a89f4b0c537540ba586296225fc4bf0a1d4fee01f82d1266258743f24ddd9486377452d53f38c92192c9f94ddd9bba405a9f9c8610f81148629084211a314f3603d85fd0a954f2679f93a5112a3fe49d3c07b0a954e9639b81b9169d46ee28c91baa3933d1c8e453a1906e53a29bbd5b129a14d863a795449f0700249b046bd8a663e0a350c0090d791a7e350869ea69b1a1c9a6532d866a4cb2992c519264901561608054a6e70b4ca27534f85a64d3a4a3d481128d332e39b8ccaa61f202c987435190120d428e4c809239115162a28030a39714b48e55323821a4c8a66fc83719bd3eae28b8faaa6cb1a149e6494b8b52252a9b0d3a702294176211905c8d7b0b4c35e469f8cf21a7a0cfc685033d476e16c91da83c719d40f152718cf649c261ac64918692b869348ae0a6a705bca97534d8fbe568299cc5392c514cd600694749dab10c476a4bab90162eaa070c0e101c54cb62959470a64b201c9f9530b8bce4c2a98ec64526c90c1615e830480ab147402a504383f6) (ReplayFast.packedGroup 6 0xe9e03d88c3000e1514b0c86470c861c0c19883a71001369e33f92ba915f22bc1b84c658d0e126cae187832225230e03d88c30b3a15143808801065a0b3c03d8533116a489493b800f1b4e570a62fc7cf0f8a0a4415a48c380f6319446188218a660b243f28c5f065a1a84952819b001e19f4b0f89191bae2082461c5450ec201ec16792250a6622d446186470c860b3c01f8da7001d230e03d82cf244a14cca9d8ea9116a4d2c461800e916b0b5445a4cc788fe11f425d850e969f0ce462b4b078cda2d3c34c873107be331a2a2c07b160e15142998fe92c312c1e583886700f6151400386470c860cc401f81ef1cc216143ff4e918b3a34ba71ccb9917f223a2583c07b0a662c1c2ce8d2f0a8a001c3218e392a0939de0fa800e9c7319ec3a78e41201e40246a44d2f866238e2583c54500f614cc583950500f6151400386470c860cc469783a78b0a0e9c730c31906361f8416882d3076e0a5414e94e3001d34be198807b0a8a2c1c0038621100229845358a651486298c40685330ed619b441f89ed130a263c69786bf082a09642c895d5061e4dda583c0070c8614ccab3867b0e9e416c7208d49225e0b442e486b5160e09bc8084e5982820272728c3311c7939161988e5087a311f41e892da9c370b3c1d492e89b8320cc26393b09b4f04342998c5f01760ea4034836d027e02724d7c6af10660ffc9d845478c222c041548e908a8b01ec299854705923b8491285451b4d151e03d8547102626bc34386891b4f003cb2b810d179250fa6aac26f03b52be613881da935f151c4d7807b0a662be495d8d549acf0a441184d558a6658c257cc8130a66126c6aa94db24321784ae1810504921cbc14e8af9191309cc1cf4c6d816a32222a3c07b0a8e29a262fc2cf18da0ccc7d98643287d151e92584750fc23b1c0868c5f17920dc4ad3854698cb30c403d4c5f90524ec424991f698630b3c9258331244a1a24007861b021a02ec1d58bc915932fe418c49af80f619ec9254803a0fa32ea3c0cab12ada3732109c49924d2178203dc7e701a201ec1098ac927e6200a22ec1cf297d084e22e8a9b152601ec3f380d1186226bc5488fe50fce03443c082c91a6e1f7c10991fa986330c46b3868718bd30c64af82a10d1230c262fc00f0a76151262ec8611bdd2fd61d682e290430be41b8445d8fce034403d845d17ea1e06164868904962084a478781007e042c1b88c5f23a12fd603d8ac91b4e1f7c8fd8da700f6117456482138d0e1f7c3f380d1001e084c1d48dc08427261c9d183370d0e0b2401f95390932084ca5f9477232e573c395835911d1084e4c3803f021a1f7c24c85e309c64e8c38183370d0e0b245fa920305fa1c6cae787c904262d625fac987007e043424c85e309c654e49d18703232e56743e48359042649424c3c3ab016e23a2055c083015601a2410c7830492523a22ecac90fce034403d845d1007261ca7545d38ba600fa22ecac90fce034403d88030cd61f7c34386890a8a219ca908cd5066e39843ff85ad08ba17ec62e9529100a4b645544545871a15145fa800e8a8b2c0461387550a89200e56487e701a201ec1648da7001230c44338e1b295e548466a87310fce034416494bf066e0dd417f8e0100d6200c4108c6499ab3354542482188ba17ec410880518b9117622e8aae9c371f9c068807b1592369c618886703825482618c24b00120b241c68e4d26120dc40828ae91b6a564c6184da78fce03446b3807a9aab14e424d8d55296a275cac392ec9acf0b2469bd00f299d2e5e3ad8e2895931f9c0688ac900f52cf633d82c903924272564c67b065a2cf44d289b0936f00ac0e88b48936336bc807917e935f1f9c068807b12be0b244c44995867226324c9c6fd066e4dfa4c6c2c923a2474c17e81d1011a00c24c4c67b065a559c80792250d7a262437a89a5001d26264338b3d18c5257e33d874f256e18ae35a81e90d6101ee03d8a5c8ba317441b7407b80f6298a06cc2bf1ed501ee3f380d100f603643158a5b14d228b44af87690a2e1a2c535862d0eee20147cc8fef0cf61d1c08782a521d61c9c3948d13007e0f7c4ab814723d245242ba804112921aec86082bf1191232e3108b108c571da48a0867b0e9e18ac39387292a36090c1258b0681b3296c03d87e701a203644f688cb14d23734535895f8cf6257c59b86490f2a496c24c885316821cbc9348e7692bf238c89e94e5007d232e8a081e114d618b441f87d10c56369c52c462b8e9e19ec0f086fb0d461abc1fd840520824ec491f45fd86623aba1c3c2cf062909f694a8a7681b3296c03d87e701a236fc626898f145a145c345895301b229ac3169049196e15d452c8415070e285470e827d258627ea13eccbd179a028413e438794b21bec04f868b070e27ec4af85a9228242641ef9616870f027c4a98cbd179a02842fc8f6b29ea19d466140d992a628b40f08a692c2e17ec1ef8cbd161627ec2fe8a1501b23874532886d1196247c1c3841f2ce61b1431592f0870f2c2c4a98517279a1a2c1c389af09fe26dc4bb8e1a8bfb32bc19d85fd14b1257e19d801b0b52396484c847f25ce101401d850e92a710845644915883e3b9a2fec41f0d8a077495643878d163dac70e92c3142d0a9637a828284fb17e47b540d98dea373c430952b0ffa09f43ef87e10cfa19fc007810d01b1)) (q (ReplayFast.packedGroup 6 0x212c4e19563272618244ea87e10d0e47c4007856b007e01ac02b94050e6247a256ad1b110ba0cb429689a90662075c43087f724c6174c28895ad1d7248643b485e52d0e290c7968a61101255ac8fe490f94564fc4aa48a368a232b5429691b110ba174c1cc88610ad6516481d900f0bc61c7c38c872510b609d41d982b88407498c29689a9236221742e98861256e200410186210c92213c425924b088a47ec2888da90aba3ae42f0800f209a0b4c8ec45118732075c12c800f05a6476418a809f00ae440c2f293931baa1cc497e89df189a298c52e890f0af9080e8d888610a5a21742e99263256e20044d48511040647ec5d3802f0056144c5c684431d32003c169900f23b24d8c05b871f278d080e8d888610a5a21742e99263256e200428889a904060b1c63f899a8a2314b4ad6855d2431080e8d888610a5a21742e99263256e007c2888ba7005e00ac2898b8d08863a649988d67137a080c00752b78e1a492c06652638a5a46c442e85d310c2169c19988010e1a0334324864b109e212c4e1803f2ac607bc15693928ba70eb447188b5227a174a5d3c52d174d492e324864b109e00fc0f7831b062a0b4c76b523f8a5a48fa5ebc98517ad48fe324879509323f542f1868729f5478e0be8139027a15a28e1c67b20fd2b56296954b27262b526b3c85b019a44f401f92d31acd0ab611e82ad053d25ae2d3852d23c6024419c91c30b4e0ce44b581e91001481629685a320ee101c83f86092416143c23b4bdd8b462f728fec733137547a65218305145946c696f91b110ae44f49c151b1a5be0ed4aa7955f10a545066d491410e55469e12c9301001d45066d486a50e5d437e2d390de96cb1bec5b2512f8f2646c2889c79123f9426621f85d0a0fb2d1c7dd81d3005e102a838c1f306624b5c7104ea78a8e0f4c2e84245800e09140f44bc7a82a272a4b3c7930e5d12562f185db026e12523cdc00702aa1e6c32583b11ca51e6e0aa800712ce1e6c5e386492221259e1d6868503f2501c95696470db11e6e0aa83ad059e001c3cd89670c9200fca0487f527791e6e0aa80071d4e192401f879b001e41a60fd86830db13bee006803f087e1e6c77d44a186721282570c33715c141463cd800f085e3b4a820d00d02f9259e00386e30d022f1c0038155204200fc0aa80070f3249a400789671ba24bb25e3c00702aa408429d810d178e00fa810c3af26853a9e0aa80070d023a9a80cc4bd0a1d3a9e0078d5115be4d0c01f4d518f3210e436b4155800e1a040aa40d58cf21f7c21a859d07a2164440080d5003932664028d51107d26c627684f10dad175654a94d50ae909162618c9882ab3a9c0aa80071b5e1f8c29c85330baa26c4122816f2c29091601f824506e62b7c14e86ef087e3bea804c291051a1b62755c293052e1b62753c155000e59346d781f924d12e2651d8a8729aa2aac5048a230e4629da58fc1b7142d1376121874d0e510d96007849b1d5908fe0168ea682ab001c340815509ba001c2e787911681064e11f837082ab055426e926903261f941b2800e95bf17445fc8b450db11d86457932289bb50fc0aac1550ec2137400386e90d022b7c3c384750dae10e48d34adf800e1ba456f82d50efa2e2256fc761000e13748048e81001e0414934890492cf10e456f45cf89d6139c6734155800e05543f086830d0a003c08684dd163e42c4580435f8f22314a0aac35f02aa001c4b38e9b0b9e536a4b3c35f000e2c7c3c8921912cd0d7e0aa835f1d56536c003900990423d668b8803e9d570d7c26e80071042486400794df0f2600fa1afc0070d02173c1af4b898db207dc0ce9655007d2b86400846504610d7e1af87e329361d5424988332cc2177a1afc7e52ba20d7c3ab8832935f0cc475545d18db64b4c36b4155800e19e492580070dc619e40aa886709ba26bc23a85d103f22b824d7c15510ce174481088211711174600386e31eb22da22a3c4eb09ce1b5a23ac6d909de1b6a0aac0070dc619e40aa854712be11d43a786a3135e20a44bc85d10e59151e33c8547135f1d3c80886af080a4ec20aac0070dc619e44d7895f02a9173e2e78b0082ab1d3c35181550d5d26be00386e30cf24cd42a38b1f001e4d243b289ae9fdf3f9401f4feda09a0c5a7f2c3311c3537766ee8a0c8b9f173c6d74ae1aa8e2b82783d18b04653166402884318b226d2773c80524c52e2626e8b89017e4ce2763c67b0486432c3964ea992622aa2719d071152537765038a0913162812618cddd14c52e266d38b891b5d23b635982710d5d20860f0810b09ba585400741e1807200ec208407b86763aba003c07b0a660a84322800703c21674aca858f086210b497b885d10c24bbc410803f075e391c26e92d3001e0b546d392ed0b3a151469792ad003a1fd480c41e180f60a8432281e110c223b471987fa904300eca7941e180f60a8432280071d52078429982cf1b5e30c44108ec7264219141d6885716224b4c90692ad0fee5652763c03b265d30c603d82a10c8a30c40034ea98c8a398642e8e39875a215a0f0c07b0542191400385331b4e078432283ad1b5e13745c4c67d001d2b2675b95fe931328e45208a3f262e28da461c29b0e5d151605a833315923eca1d3c2b103de08c2150c3a700f6151446180070c86191c5c482c7054214cc4c491fa97131c0c5c485851c71) (ReplayFast.packedGroup 6 0x196101806514cd07c67e0800e821f2acc51c8a4f2bf22aa2032c06503e2080c4a1877f0196375413085670cf61d1c0878283136e3a34aed927d2a950986296803b1d6a18349c986091d02404c28687c904c209ac1348af31a7a003a2b3cdd5128636b43bf80650ace18349c98e810d361256809852d007a126424a800f0e563bcc0459187298137564a1877f00ca375442d4eb5a432176c2ee849301fe3a04aee4dd592861dfc0f88203019636b475a83b51ba93ad633d8747021e3ee435887290f92461c15889789bab37544a18dad0a5a1fa44e38bb50d362b9c2f296388d37250c6d681f10406032c01f877f00ca1a6c42d45678a5a4864ad685668d3714b47e5828f2b5a41bc30686091d021a6a6eac065128636f45344dad80ca36b26a1c1d120152c4e33d88ec96071e5424c8b41247d270e2968d42928701944e18943040621ac8ee494383e20194066852d0c16250c4d493ea938701948cc89c316061e54a744b03840601948cc89c310d62c4a4e1c60b0eae594a4a1c52d0c16250c90c95ad081242dc35145218ce61482032c20300ca299a452cda9081a1cac25d89c280cb192432587e9007e29643228621138a31244e68b2d114a019452e841f1c2632dc04f87d7058e0ecc58186c293730c744d3c1dd182522960f88a6280cb26e41ef864900ca1dfc0f882030196375484c8645088a192c3108f1f134e298c534803f14b21fa44e689c5114a2cb46248731266e003c52e841f1c2632dc04f87d70d860ecc1698b02934f268c4d3873114c61fa44e388a513064bd455749b98c9201943bf81f10406032c6ea90990c8a192c2968af7222226e26eac60d272618242e48e810a1a2c1e39582610f9126e63f4844504b229a44528731266e26e400749c385161f224dcc52d1d6a440a032c20300ca299a3e0c86b25bd0196101806508231924325886b0f810196296860b00ca5204416883115d204d409f85e11b524412032c60b1dde080c32281f10c4214b44278f1f00ca2bdc2088da914c6574cab185b10fd2271c4c189b914e6375458349b994ba384c04f82c709a30cac18b4411a16a4b02032cf1f1096213c30586490c8a18840f8820300ca124c20885b124f2113c4e1867b202242d409f8e2e8823080c0f886210c8a1924325884f10963c7c0328493093614b42088da90cf61d3c4dc4411a20a02140478ae92b89019630595630b622964531844514ba14b44d487e9138a31244e68b2d126a271c48489830182182cae9910507be1784075841f1c2632dc2268fbf013e1f4c3eb87db0a46134436181dd050e0c7418d8d790fc20194007832f02ae1c9c39789a70e6208d41aa84109e3f238c9c24d0389ea340a774c02101bd38be1548031106609bc3584dd5835253b2598c7e916624bd2593c33526fd07c60f886451ca62c9c7e58dd51e3e3ba4370908f0aba38ba78fc1f11baa1a042968c350c8a394c5938fcb2b5a3c7c3068e8129ce37da78fd06f1ca537560f88b270c8a37546a88ee99ca61a042968ae70bba41bc0b390b515bd37560f886451ca62c9c7e5852d2b5a3752593c78f0d0219148108fd5164e00fa1b2caaf147e43a451342d7a88e16520f8c78f0d020d940f882d70c1a49c46a88e3f2a0e3ba216bc2d703e2394c7e5878f0d0214b4573906f087e3ba685a86d683e314b4586878f0d02192432589d503e23ba421f95f1216a016c88143658d020b5c29683651ca63f2cad68dd5186a10fc9228efb876a2fe26eace5320de35463c78853040635421b2c78f0d021924325938506ca3bec8348dd49df71e3c3408efb093610fc9228bf9052645bc3dc87289df71a044b38edf052a45ba1b2c6490c963bec340878f13aa4e1416b82030a5a46c421f8f730016126c78f8364a36357a42e84f73887e0f2c7b99278a16b1a9c0f4509990be0da20f8c6490c963bec33c81f1080237527b9c52d239e0f2c1e995d322093ad68ff85649aa3182c4354b438d06354234dc50d0f9107c63258649040619e447686b30ba2472c0e99385168607c47a64411949a543c34d42d78a5a2c3445a88e305ae48fc007938508213756324864b21310e2616495370712098c1b84c7f90c23dca487c7851675080e101852d0ba61a043c78b0d201e36bc007849b1de625ec96f949d2726217475c8b5e90730ecc9de45d385a252a2288c1f328390f5e6938a2e840714b4101864507ae26a493b43d7840619146c285990a5a54441d68daf07ae4af2101d1b110c2217429682030b464f7c63f85d323f620e418f83330fea4f8428883df171a2b9c2f2968714d2243c5218a611acf3ad450a4b8da16a331a288c83927c246c43fa833310c2080c63f93df0a5a47ec4d481d70b465164288847d00163bb241cd1b110ba21841018c7f0a5a4f7c8fd89a90ba6168c4008b8d0c96213c42591e31072359c1fc81e9001e403c33587192ac61794b438a6907be290caa48a609acf15aca2c82d300ae0c5a41cc83907f211c4007808501d120e629685650ad62754042883898ff168c4be86fb080e4f849659204974f413418e4b8d819a2c446d792ad034244ca101d1b110ba29a4101867b201e14b44d491b1171a212c774800e971b46c4296867b0fca21742e9933b080226f256ac401001d080e29689a9236221742e98203063e0cc43fb832d03ae0e6456a86490c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cfc81281ab22ed0f1619585af003a0f420d7c21111c6191400c821d01a209dc31087e9138e27145f58c4907660f142368a5d14c628b428b82071fe6108c15e8415013e033c2b384ad03562b6c6bc90c1196a34a40d78ff883571fa44e28c491fe6027c4e38b8b204a081c21196730a2e273c4bb89cd110a2fac13b814b014612a44fd8903142a3fdc44a8bef111e06ac8224567863e515478e44ad8a2e1fa44e28c4900823a0c0078c7107be096224ac74f26221a8a236c8e314850f161d98645058e0f1480792251ced10463cb885f1f69087653387e90422191410e8a5c878b56ec6b9421d938a312434087970c42081c20a8f288423006452d42039fe6198c065c14b01862fc2055c5fb2c65022e4e28c49040e2972034c32d058e5022032ca771bfa175202dd2eb150d006600c877f00b6176410180650032032c034808b0efe4e4c3068e81007e142424c8b06811714b4573806900b600643bf8eb5007d01a602d8d6d0031016e9c2801904224b7c29680ab00ca3b94101864504ee188400c80cb0cba1dfc84c879f0892213c770821d07be101c1fc800f059a022c592805b0ad219ac1e28119020601a404f8bd1063e299c3f689c7138a273c4c18c4914c610445348a6112ee481c12e873d14ba27ec2be84230a05104697a8a60878b3a0401882af1e0908762968ee111c61914032856d2602469cae99051095902ae00c9385015608469c985c906b902ae05592de821f1ef414587288157192c0328019021e0fe41e2817f21323c7c1cc82110a5a02ac10e8ffc8157080c03280190c96043c1fc83c50cba1dfc2968e8100624cdc78295fd001e15a43f0805701550f16983881117f6003a108c65d0f7a0abc99b8031001e20440bf821c821f006408793930b920d749c2410fa70a4b7c9c2884f0032426478f83990c96019432e877f021e08447408031266e08f4afe82750cf650d40eb421d82060f12108cf1f0a5a15b4ae9808909363ff2087c52d0f7a0abc99b89a30062003c044856c821307cc9cb40cb8dd6032a055c3b30155033e1d981f505a20c7205cc32f00360e9a055ceed2ced0066032852d021e101c20180190ace033c10882cd0116104480580cd08da15cc24a803b021208742ee80ab00d2157405c8b8d1d6e007224ac03f1d4a1e5424a93928ae701940878403003208442b384111b5911b6236876688230024296860b27d610422b3c01900ca043c20182030c92192c108803f0f2e10442b3446d84e609c469e441181160194305964b217e4c1c0bf857315d1006620880190422080c296846d0e3e3022236c203082200645ad40cf80ca100c203852d1aa2394c340878f15ce53bc067441180320844004852d0c164fac752834b8f2e242a0f2c01b23c1033e5fc8adf20d61b7a00cc6490c9600fc10180190f81016e324864b007e1e5c032852d0d022c344ea805b082215a200cc20314ce0844807866b0c92192c01f83b305a6080c322810f0f2e11b403284070c164c1c471827700120fe41ef84490a5a1fa44e389cd13062fac59680cf1e3a0cf4a32831703ba027c82685e10e3220cc1ba8a630d82290c5308699003228b40db8cc513e900663f489cf117e3c744e3890913062cc434c8a2d036e0af44fa80191445033e032810f080e0844324864b007e1e5c23686450c164c1c807866b25be0ecc16988e304ee010420183df089214b429f81ff1dda57ac92581ef013e178418f82ad0e3200c4419811906ea298c5218a610fd2273459689cf117e271c4848beb13062cc434c825d145a06c4067925703ca237c44a88710e6a254c54a40cf84ba0af417389ad14ca006612e87350eda224c44b88eb113e22441288019019e42240a4834a935b282403f87351ea511b6032852d0d022c3402d844f0823116423686d6843b5894aa5421180ca043c1fc852d1ff9043e03282030a5a104452793930c12182c6a8810f135a084400582cd011615ac2cb821d019a2c4c5818eb71ee61e5424a4f738a1e111c1304eb781165822581d197270d087629688e316064c8a108c10f00ca14b410e821128410876032810f135a10445278d510c124e4c101852d202603347ea850f1d6e11dc2af821c9d6f482c6b9421d9626096423d8261001e072c34482cb04820bfc10e81a6821f41a42088a4f0a5a043c7b9871f8f2a00fc08485e30e3e403a087c411149e35449c99021019a2c4c527852d082240841018d510c1617948348769021e105412c8ffc821f043c3f48aad15822ad4abf866d20ad043e4e389cd176a2cb408786bf0cda2aac5268eb7155d41a61018a4f0c1610446045021949e404e305900b960653a27eac03b09324c0a7b9c60b1b5b080c5adc7971811293e208852d24322d6c2088dad00c910461018a4f08213ab6016802b1d5a1d9c24d960a9ddf1bfc9e74eed8766516a5add3012841293e32586490c8a0194101852d0c1649e488285a51e3e574c24d8493149e2d6c67d8ae92c952d6e5ad867b241204fc8084b5b895a12cc13089a91baa1f9438f8719106620b409f8397109e2d6c01f4dd580b6003a527cb0d0f1e016c007803f2be2118c52748ed8dca19e44764dad8a5a4dac4e14c9f83924712527d417193d250eb2590bf270d12b61e98eec894f12b42538660821f043c55b469b885e0f722b3c3b329fd0986385801d08f5) (q (ReplayFast.packedGroup 6 0x15d46bc8003084d196621783fb08f510ae01882a91c510fde1fb803f08562d0a329c653003219625adc4c50c31005e00c801696832d245a0854a9693146428b8a8e9687141423d4ae78c462b9a5a0c8a10bce2a9259fce3315352c4e0e081eb045d2c1e19282c125612c0e33c86e50d5d2b9e4e389c5139e2e2c624897719fe459c33083df22a5293e023812915dd288e0e4890d8a5e24324faccfb012600b485d90bf0fee0bf24e8c0930672169c9c780e8935b1abc74f87cf08d23ee24b4c33b221d242e69793df0b3a001c5468a9b26162a9a471c9a92bbd237e16482fd23a6024c8f648dd8fc2555245fc59b159d20860d187e11d921ca425c872e9023294c1828a3c8f83212c42681708f7b006439781a31de64d6c01e803927851eee2c685910c9a193c030800f007e1e5c764471f8f2a1e3c22046458cf6432c35a81d103924d9c25b80308c5f4c7ca1445d5951a431455845af8e9a3aec3e3447783a21ac210ece5307662082091c6e72159033650a832713f5022e39c90fc80ab0ecc42b40198032022c10e8055000e1e3c0668f9110420064003843308ed033602a808b0032001c48780cd0f3608743408e5310420ed424c8e9b0246444a23bc019000e19e43718b4308ea2d1c80794cc88231bc467843d1aaea36d2108c3d3087d033600c8055000e022c3c78dd080ab299c208808b00aa03349b48e47042214cc1e88c0888272a2c5438ad91505104610880cd01160eb458888570f1621aa1e2c6790dc21b5a108c0cd00aa14cc0458211078a4da442984990cf625a21e2c53316220b3c27585d48423033402a808b1666006424c871f263a105421887e9139a24d42088a5a819b0874045803f019a0ed40ac40cd843a00fc1da808b043a01541e28211019a14cc00c8e4710ae11dc209867b20b61abc72083fb1379104e02a8e470ed2084410e803f017a2ddc20a87e9139a2cb4209842d137a0c740ee86c514c5104e045821d00aa084472387691b7a00fc05e8b77082a00643f489cd165a104c49a841088ef1c5446e4413950a3054541421181160842208c41114c90f1629995d10eae090c1c7920315e6532c727800e873702f45d4405580aa299a108c21d104101563e08019043a022c02a82110f2a126489e88531f9621ac4de83c507a21f7c29d93e71d420e6c39887bd0f763a6422184130fda271c5da8a690847296c7168a4288270c7c78e92d523390f4624c879500323f5457385e30826040c740935c873712643ca803b0e5e30d471f91870a7655d41cd43c589321a0459f925b1dbe3d5c36c43559e8e42a48e442118116087402a8df702b3216c88e885680ab084402a867b0e9e3a8202ac7c1042200641aa8a5b14ba1fa44e78977138a31244e68b2d138e2e2c4c189d1011608741e284c90a2e19145318a61145a19b479f93a52a5e409402a87df1faa2b9c02085e519fe32d463b83e70c5e434202ac4990f2a132492d8ea116021cc4a638ce902b203ac56d80a500a90f163ca849910b6214c7e589bd00760f143ef842315ce178c395882929ee461c18043c589321e5401d925b0e5e403c580918707374624a634355803208443ca808b0f82126442d88531f9626f41d0803b1b7a08743408e9b24b61cbc4b48731104a08d49ad91870a76531c673918901d6105421987e9138e27344c18909126a29941e28a5b07a20af41aa87d114c232e452c421194ba022c3e08019043a208406688bf042219ec3a7905b0d5e101485e884d0032208433d8cdb019a1a8c52d874f20b61abc202900f07f653341ef922b0bca404471790b7007e03fc09d87e308a205c418a81c32889084610e8df70116087441087e90422273459687c1117e1da406688df1022111c4718a61137a1da46de80191b06495c0ee9373063a003c05885af121612cc1cd847714b1242e9b194611df9238e10e803e90231fa44e68b2d0a2e204420a86bf0cda298246fc08b043a208453148bf811608749e848219bee394a408d2191b1e09623e0c21d01161f041d6913d104200fa3e0c21d01161f0238fc7950e3e214a3e0c3ad059e44f473e949b007e2c04249810b0bbd1c7e24c8b4124d253e4ae888250d33090c395465d81f20d4a325c0832215192634289ca8c8b29948a685d9966637da2eac7e50bc604349c44573839e0cd417d44d1858e13422b3c1f31e99134605884d0895b0fb463844a987d22bd2236cb2d182511ae33c933e88471c6446e441194b2364c53043d1945e364c51b43c5948e29346c98a4484ef19ec8f5421d81160d2a101cb49039a00c20d5c679277d022e9c2808b0032001c0d5916f10ba45b4340879711c6192c324864503f63ca436c86e30dde1fd421f900f2812126c9f28ead13ae554423541af8d021bc489741ab8032001c34087970c9619243228299052a2b7c922872f0dde4c32065c5fb138e27144e78bdf171631244bb8dbb19de081c7f986610cc61334065408b8032191447182770c42087406881ab0422298c3f48a4314d220242fd8a5d138e27144e78bdf01162e2c62489771b76108c1018cee8357104447186450032087406886490c4208440d787e10cf61a1c344920b0fd2003c4e389cd138a01044c18b8b110a2cb462483b314ba290c5318a61040e3fccb3984230842027c52c83171dda0c7c50a870b03560f1451641ab8a2e) (ReplayFast.packedGroup 6 0x189c69f4ead83f2015a703c80b237620fa45fc5e70a320fb42808549129e2e2c49a8971200e22fc5144dfd86720b1c5718fb302c241026e3c6f1058e3004a1b90709b0300742404d6b959a10ec0f986e70cf211d42b3934f001e0b4470f92a110b1336e26083012aea158c30c4ccf9ad61fa25d1d19702861a1c5d14cc9a32e050c34386b5174713041e68ba30061267e29784010ada465c35a49258032297a03ecbb51716201c28c91231032152412f8129095e224c43e8029116624944cf8cc9199e01f416e8cdb12c1333e0018047244d33265c585190a9212bc1f6874089ab201c0018045264a422c26a8486995337f448a4c41900a1dac620862d0fae3602646c32d00bd31fe286802f0569239e015861c80bf31fc02f88e717ee29aa473c8e70a661ba46e348e798fe017c52e862d14d5031e56286271549017e0638a5b18fe29ac02f8cc914d20b6440288e712922e2c6df8b8112e2277c08dcdbb0cc2372c40e84ab04be046c87d48e791ce297437486d900be3ebc66480c714d220142ce8ca90aa2323403589eb176a20741ba82fd05960b34a24894c995329841f68a58991b2d3c2a8806b10860e8416388e91c42494430d8ca9178d239e37486d900be031c47384a1129a105452c8a6114b6081c1f68c3fa566255a473c6d900be31fc66480c714d20b644fd8a6114d6296c40288e70cc654d479589df13da372c40e811b13e71cf49cf48e792de2e044b88bb5058e201440e8c0d06ea0e8417d8e2124a223a40ca8056818f034c7d7859914ba0b6436c805f1f5e31fc664925d1382166461f82c71e2e3da453489fb14c228545358a5914be004c75689f30a3e198c0bb8e0711ce24cc6268ccf22a2027c05080c7063245e46464e0792ca277c4f685bb0b7e046c7034ead92e625bc6268b8110860e84474809f22a2297a61fc6d9187e1a0c9354c3f8a5a274ca7e800e80bf1b6419682c700be034c4e99417187e0cb46648ea594be38d62f58a688b0b3b2c54c40d38dd20b1c340907080bf0cb46648c7f058e1ba461485e50db235b42c285a109423714069907127ea38d402f94169b8b1f7c29c926903f23e52069cd6d0f360b1c1968c292c3e034c18c88e91b8a07ec0b383b69b8b35b43cd82c7065a179418c88e903f638142ee4585865a33246b6879b18fe0b1c3748c290bca1b646e286bd1c6a3ab475285850c8e410c18c4ead8bca0cb41638cc91ada1e6c6e286bd0bb9015e4e58057178d3a96163832d1dc6381492888e903f23a740058ed69c6b4fd42ee85e10b0a13a45bb4dc7929a10ecabb4d8b9266401a682c62d181a2d8c1034b499a0a00644c3c987169229fa422d11f0a9a29ec1f68aae8db31b64374832d13491b6633c86e90db2002c4228c29065a0b1c838877d1f2211ac8d4843b079610e40fd85ad00421abc01f8ea50eb9261e5a48e34908b211436c86790dd226dc6bd84010a5e00c43578ec301261fdc2b691971b8d211637492808db31ba49408d8b0cf21ba400782cd132626dc43187e5164a017403186d90eba00c43578405059a30a419685ad05fa3adc4c3839c8db3218c3748679001e2c9416687e50a7635b46c588611e2e4d5403185150db20f143b488e9074229ac4228a69243e296a36cc8630dd219e40078b25059a1f9429d8d8b00ce018c02e89931d5a1b6436a8eb71d6a44c275bc339094241047744eb58c2e19e40bf814505ea0f94a0685ac9d5b105443186e90cf2003c59282cd0fca14ec6b68d8b10c23c5c9aa806300ba145401d843f18520cb4474845905fa0e8458183750e6229ac42189ed13d631345da8575103e2a623c4c03d05691b6636c84750f11362e33c800f0a6e362a752c0b102f6023406f4ea19ed22b14abd883e9cc742c4972836c9c2b04ec0ae817c9c0f20146e5881d094a047c9cf40958b3202549ee48bf8c4e349a04ad50b10ba166429587070fea1bc404a80b51fa222fc5a584ed1d8649e4866865715c63854110831a83270b540c940958de2542c3838599012a470473b94011c190256a8587f5012a0b1c7038e0d1052579a703c5990a56542c42e86fd0e0e1fd43788b4b017602f4703858d058e378c0498e63217e3a66af380309cc7130c1fe81e9184e003c32b82e3007a3812703d06b079630ac0078613098600f41718c27076d025638386f116961bf405d8e071b0a41ac0168613012a378a703c52b0b321bf43838da91cc61bc45a580bd2a161fd442e8e990d96195c01e8e070ad2184c4128ad308193a7e5228d2714a1381e05d801f012a00b4015840d23e20adc00681d91c0e08a2731c44f0c16398a5a5c5990a5642445a54e998e06218c7e94e778a5615aca2c805700162d2cb1685909c8f169c07480e50ade04f486d4e338e6a4922717c0b5013538a60af817e9bfb24bc62491689b6b07440184b6183e62d823dac56b09021f7c29585310f6a46a486141778bda05da6d6ca830bce2a726c7c7e30a6a533417d4d6d91422a942f38a8a9aa3213ca2b4d3d88ce008266dd0e50e8133168cb93d4996b1bc43fe427d9566179c3118b1504f92f4616383330122169c94e88010432089c18a8bd101d130d68648091105242fc201856e98131a045fdc6f120e12fbe88781f327ea1bc406b941c97a336848204ba98bce51f2461cf5711852dde0b68652968721fc49685171fe6))) (q (q (ReplayFast.packedGroup 6 0x1ddc1d188409f9b17ac582cb051cad3bbe3398fcc853f14c4297800f0fbe101c777415fa09a02fc0af814483ef00fc0fb82470f260a7a45fc591117e1632138c27103a941ae3f19194a0d31a043c78faf24894186340803d0f22485a3b3c2710ecd415e40c8ac4a0a32ac43138a9ca08b3af440d50438be22a3a820d4490dbe377c5fc502f8b2a163c21a85b29bbf05bc6ef4c4f8a3e313a816c56f0ada14ac2d845d58baa52c207fc0ff0bc1332e0968cca9d3707cc37690209c7f2a242f88aa297932f2424c86430a66176c09b87910d023a6c4bd8e3f15d25542778c4331de140863409092a027280450d8a6f14fe1c8c5484ef78d023bda807c80127c23c2a805d35d10b53ff61958fb29ff7363c8d64b63a29e2d8c8a84c4f8c6e313c8a74fb7836200048ba82e502523eda613c32927d238346134ff7901a203c7dcc92514d53ed6438901f07761532084c3b3076a042401f4faf9eae1cba6d8c01b1f9e02d468e816325cd35ae2b38d6b03e62b345a2816b063210ec4de4d9580323654394872726b600bc9a84d9580321d443a9935126b61cba5afd39316bd363e41f828910852f2e37f8c1c93eb14042f58d94921719ec3a7882d0d5e130485e455985b2298452d81b70a2e2f2c94143d19c1a15649e04267822e05560bf8144812f0fb44fe4083908e363c4214065871a0b240328267065a0bf402e8c3c80cb020c431885d00ca0b241c68155184e0f443cd89f5065a0bec17e806b012e375c016837117b21c6c38b824b0e3a24641d0800f07563fbc6d7853507aa42ac32884f303ba08640f984f50a26242c55c8a9f150a3ebc7fd490b9e2e36c47da8a8d154e242c2f391a49f6b3ed45508a871f5f3ebc8a74fb58ed649944238a83153a3ebe4f88977261536c654a8a9b24ca2a426c7c80b0ed62a824fac1550e9e309a264c32d05f90f460aa8c2701060e3413382a90ec6024c46f91250fee1ab42b742678992020a0aac08310ba0194164838d104a05549ce82671c1a098c7fe426787a2065c131800f13ea050413382fd0cfa1fd45edd2150d5d27d6007809700620bf48c084c10fea36c2041c38d106227d4041801902ab182c0aa49f5871a20c47b982c9001239fc133c02b02824602041c38d105e20c42628f7305924e741338e0d00620f440a0819723010196164838d067246f417d82fd0f3602340418bdb04c600c4032882f098a20c2032c85d00ca29aa4e9c5011f550196164838d06720bf404682fb237a1e6c0418bdb04c600c40cb800f10ba27d478b806513a624643438ae925e6124439387691b1e2f641d088469b1f460c6c74bdb85920e347fb49d385920e3419c82fd010602348de879b05f6263422e81c90552003c613867d07fe12dc35786e323b202c40888bd9074243c4393406586720e348de879b05920bec17e808313ea261c42e8f1710c6023403589ed13e236fc626897713a6263420b845d03920aa40078c270cfa0ffc2f286af0dc6586c8ec8551013e01942bc8bda93a727b46df8339071a46f43cd82c905f60bf404189f5130e217478b806b1f5e3ed440589d29f6b2a046778a8e9f5f0b241c6833905fa02342f28ae9184d363e26881109a4b357454949f5969e168419c8dfd255202d41138d3d1b1e16424e9c9f112ee27ac4ae89ed1b7e0b241c6833905fa023403582fb10c616fc07583711232098c9798031098212f433089f50b52274a4fac54b00b5274e00d927e8993218c42e82c9071a29ac53284c9067246f417e879b14b601ac52f85e70c4e14644058faf1a4e29642508f991a4913264318a6510ba29ac1c68fb513ea297c26485e5184e3ee419682c9071a0bec17e89d31232024c7fbd3b91c993ee61c683370eaa237a4fac38d10ba29ac4318a651f6a182c61382c91f7227d45744fb98c16309c227809315d113261c6885d14d6218c5328fb50592189c40584c91f5e349c52c8fb913d625742df8ff701d629741b8809512323ff619682fa9fef168c6978ff69f73217453588630592210c7dc83a10fca52845e980670a5e003a7fbc80b0c4e0b244f689eb189a25748a885bf013e03ac1968b5911d20dc44e0819d2269132642e8a6b1016189c1c6886314ca3ed453082c90a2a147c293852514ba02543f2801d142a3ee44f689f1131e25dc2658a5d14ca0b242248ff714c63e6460b8c111c3a10540ee88711b0a49444948e8707521094264803e9fef166421a86ef1ade3c2c6634fb9907e1a047cc4fb594c20b243cd8a5b14be179c31385191f0a29647da866109ea3ee44a48fd5970224748804fb98a92152c1ef806b05fa471c3fa87f709013ed628c85e71f5f0b244b8896f12ba2e048804f858bce30be6938c2f1bd13dce1c68b669ea73e541ea86da9e9b1ccc72b4221969e16846fe92a9016a088469e859292270ba4172812904be244a707c7d10faa383c34b920705d204a412f926e9e47129c2a44f1f8e9e19ec8304efd84da0ada5c9c5e70a322e4a765d1510c6e3e12670c75919c13b26015824326d931163ff8c4510013ade54685fb15893ad6163937e98ff52e463f942a917f162c0b685d08853179c28c8d33205a104435c8571117e29cc5588a05143e140440586270026349c4b989711266257480384530b760fa41f084d308523c8c49448bf8bce1464699902f07da22fc2a48a0f1716) (ReplayFast.packedGroup 6 0x3c453041b581e229841118703142a2d4429f8863036a3f6c39141b596a20da411186e90e0603c447081b514d5238654e8a8f143a2a7c51a83ed036e2dc44c08f1723e906d611186e916a20da4380870301e2218c0da91b51e2e179453083ed0a9225244a78c491636286c4708b150836030449848e19526343c519441b90160fb42a48949123a422c6248b810836454483d815119b506d611186e90e0603c44318a5d0c6e06d44708a62970f3aa44708a6096a3088c37483691f0e03c438189870a2a218c7ed8b5122360cb416392a50d4233f45e34b5186d23e1c43189871fb646941118701236203c48d48703234e1f6c3eb8321036e46ec5a88b871a5146ee7c38a5aa36329c428c8a6ca3532a7428c8a82a34f287428c8a18a34b27fc28c8a029f0f3e1c2cc851510c603c411186e90e023d845f98e771c8a1ffc652cb4b060e32943f28e0923e13e1e1b48f8714b9286e50b8a1b196e2882236c46d12b523864708b1486d3088c374886306d2001a722c8631c8a329288dca350a3228c2809d0131465088e3a482228ab328b450a8a5d14860af42ac472393f628b43918a5a9dd321540b788529bcf00fc329878d167502de05b800e8f9f0cdc17e44699dd216b2111c863105a20bc0a187fb044600c413587cf2256168c22f8fa100322534150422390c6050c0178613097a317c0418def072d03c643186f50eb203c43fe882d105e050c1358031098212f46f3822318bd03c63ac86f510c61f3c3fd882d105e03c40a1912b006211a41378de6917f0a6c14687c68c0f167437784350c0e13c445f5107801e00fc9da83fb27b12e5e37b8b9691071fa44418c3699b7363c6bc418d8cea25840c686c2812f025c4ff44958e9e19ec472849519b50b3616582cca1c735cc1a58f3b2b752d6e4188b5b105d378697092df1bc13ce65198f390c5a006452049bfa23626fa68dc6231a3509b633c8337039e048c119826d21c5197e046865ea1c7073c8714bdb801a19fc88340ad815a4e245ed800ea33319e40e781230552209c8ef51958a7a19528c4c6fd19e11a7e34f8d729f4320b47d0882ea30719fc0e95181811a0cac17e4cdb99b620ca7b9c0190c312d4e7b9874f23662d9c5a981430c89021e043800ea2ef1d9423b4ca19942317a8b6c457292d454e29e8da6a27b13c43294db59b6a0bea898c62d013e4aaa32cc659085e143c2728f90859b0b241669367079a003a7cfc67b0e8e3e7a4dfc67b0e9e2d9c4168143006209bc66489bea23b19ec3968ff512f24ec40419010a2371d544168b3909823c7a889c00d07b24d9a215c6fb0855362e6c58972a22313b40b6803ea1fb0cbca254f95801a1a147ca50f18b46470a870c1c30d66154c2fe50db8cf61abc3588ff512f235c68c684eb0e51332e72781352c29308640087ff0e02219a110c2c706663ecc9548c21044123c679d89c88d2735c44e38beb171601e419287370d2631c447887db19951a4e03c832522ea1a4c58382ed025a434a811c6f3204543361648370a18b1f7c860c72909d61cb2751c7911d4542d63ef85350a663f7e394872f097212727cec4e70e5d3cee29b8535001d3a461d4911a9c8b4ec44318613236930b601d954c95c33e748b4405f80be128438382c71802509c0f98c2d02d6072c1db9139053a2b8436e4ae595ca4fd260bc66d07ce0fbc4c78519101630443b58c1711a620fc0c689eb12ba422c2dd805109a63cea4d7cbff14c921164b989711b7e2ed44229275224509f653b8a7b14e6262c53a40838f36185c041886314be29943cd85e50c2e020c431882504fa26bc42e8a6b17ee14647228e912192152437e82769c8b2e2c4b88d271d2229626afcab314ea30bc5544cbd94ee37a455549af8f362a0430b808310ba2a34313880b10c62a1c13e85e5135e25bc5c0883f0ed60b3c72249af8c4e3a447ef427d8f36185c041885d10c601942f2827d14d628b452d8a5f14ba26bc4f68dbf197a27ea4d7d18f229e0e844d78f9897fb29bc5fe90c497df297485a8a6484fb1e6c30b808310ba3c5c43185e5059e3f9494a8d5f17de09f452e90b594b2346c531427d8f36185c94a8083104a218c5508a9504fa2aac37e867b0d5e30f41e78c9a97df0cec5f74fab8ed6463a6afca871abe39166048a8481071e6c30b947106621e6c30b8fab21c2020c72290b500ca179471e8a61218229dc5388a2f13fa146485e50c994c22964860ca5f1f0a29927d5cdf11f561bc465a87fb067616b27d5c083216a1e6c2f290c9153e2acc5498a750a023eac86050c98f36020c85a85e514b2432458a90c19ca24302864ca8f218a25cc7288dbf1bd22a42862cd27152943065488aab1a362aa285eccbb171642ee4b884caa16f260c5c5945e9e1b301c786408381060cc465a4f0d90ae4ef47864083a16a37c402d8a6d0bca020c5424d5f94da2a0453f898721da357c65b40838f362a0419887ff0cc225cc4b78c4d170245a453f90b707420eb40418a8ca16f0b3c17183170c36160400786871b5d42d63108e3914d61e6c5fb50ab8c1a001a044c089001d3a867508ab6a15331346df89871682586a84cca8d1502016c95a5093865a26940e7908f058e476461480bf0b0235ca848d21d2679423e163832d23b200e40b581fd24a1422633c8c9526fa1ac2482c53912092676125899ca0df)) (q (ReplayFast.packedGroup 6 0x14b424d840116bd04361cc814480e301c4774879a80e3006408690cb0ea21cc47868ee910462b0c5449261100a27645c082cf0c42041442194a107421d8403881430425208e7748f0d00321d3c086862121961cc441189b518b23adc66749b5820a0dd44ce8621020a0064398876114d6084c40288430bca316a411d0cb020a0e844118375161d208e3a780191e1a3ba43988d7f136a3adc4114ee9a19604143a98ee89e1b1d3c5344ee98a5a4e4c2f0849b120b4d2c61e4761820a0b3c748803f1d0e0eac0a183730e3a03fc8fb917e821b432c082810d2c2a26740a195af0bbd04368658105120a4d2c3a9874f2a8604340079197028214ec3b0410daa8649a424c85e3026e04340188ec1001d1a5628b8bd486bf0d7c01f45418fae1f4c40c85410d2938be2b886231c5e52da76bc68112f641a2768c7e1063206848ec40cb938a032c5c08d8e9d5304940968662813702d419980210d4237f404d4e45811e18342b44e2f80322a826eec09129d936ce2d388009b4b36a475c91910e4d368e00c85eb15412bbe2df85bb023a0ef45774cc19982069a6a2c9eb108534a67ec838f15fe3d72687c3951da11de601980350ef131d618b80e701ca3684047817c968b169c305844f011e3d922a2c333016a15143f18c751e75151619985a11f9e2b3c21e8d0f02de2d143f085449a1f186c6874b458b422b3c21e8fcf02de15145a282d105a64102687d4490b16387a67ec16f15bd035621a80d519ca3cec3034cf18b4201ec00380b3179206bc01f4c218122437256bc5a318411a7656b869c994b25a4603cbf70b46007c2cc86f11949300e3788331180d25a62d38968816714cc2d080b322c9181e3038c0299b71bc41988e3b0ba6007c603d09b180e328a652c33103e6426c6518f95180f09a40ec40d381a61bc44338cf097f71b8c8bb4bf78662443a565c33715952f1e09f826f05f20e5a5d2c33b19691d969d68e0d0eca46da5c3c6f51b9d12a65c38f3b0fc60ccc2548c6d004112a62d0852b0a6e0ccc71742a3854612a4803482b8dfa20aa5c3ca2d170e0664295853314d62f1c52d8ba514bd2f1e28a85330a5606645c380f314d635b452d8bf713f642f45324ba58c4e43225c3c1990a563cec299851501e229ac5348bf701e228b46b68a5f0d9603c46b68f69129236fc48e89df0b76286ca4f84830e6247525a8c4831fe92c6e3f187df17f52a3e6ee8a0e864327ec5168321142928764fb8a0f009627e24fac64d26550666299852b0fbe145479d8537233606646f0885d109a35b44fa89df14d2286c12587290e6220644038a5e94373af4b1949f590ba185c6b6884d1b7e0eb41da8399022e05fc0a28a2d14b6152c2a4807907be025c92c8a04930335148914931941a32ec54546cb94b632ec4fd4645900e27d22c3ca5b13f628b48508a5e848f3cec12390b4833314dc29a81990c9e19342c494d283331f8c42d819922ba0f363ca95608333215c0cc885b0f2a14d43f1844125a602f492f859283333cec3f181991e1a427c1e69343007e07e48ae43cd8a6e14d42c3864f109657c20cccf3b03322134177d331087a339a0cccc07266103ce20d80f10cf61d3c0cc86e301e6001c17789bf10ba1fcc32283cd1e7614d429b86cb2a3623944bc90c50e5212743ce802d096e00e414e81112c2a4822365c5351e761d3c78f91d5257e326c70490108c8b1d3c33d91ef1e3e423439343cd8b1a16440b686cb0cae13a439342ef81e6066433d8b530fea4b1c79d8d7281e7066437185990a5630f407991c11cee3b0c032864481e71b8c20080f3169506663a7841b0d460f3443185990a56200461e82ef033237549a5844f21b5218e33d874f0d5e1a8c82d951b00ca41621e6c67b0e9e1abc351840107fe0f3482d80652239106e04a86fd083619f4431874f0d461abc1ff83cd2239218e37e83371d6920ae33f94728837106c0f58f3b001e0b4c61e441b8dfa33dc07883311c76007c118941d051e3e341b4d34f001d0a565038a9f1f4a28e2055ca691dba02ac52d42238d020a54794821112cd06d6340916f0f1e36cc0b786532c9e3bd2078c1b510c60da40788bf30b32296a078c41b10c60da47ed81b504461c0437480f114b6166429587ff194a39da20dc1b51c8a296a1b4c1b516a20da411187010dd21c0c0788863083646d47228a8314da2a045428a7f0c4619b420f8da50ed21d247d0802f167212f43e582b505161caa20dca43036a296c1b48a5f04461ba453180f116a2203c20d882b14ba218c49889811bce2ccc3108cb7128a29843368a2d11ab0af446a49818efe3ba2498c2230e0620ac5e048e1883e368c65b482b90c642022ecc317062a3b5c00481fc836b06d411188631bda20ac2ec9136905706d4431882b08362e9429f8b5104461c04374870301e218842d68bf3170e404a415c1b510c6238429f882b0e920da4431882f1c123e82415c1b50a7e218ca42923d06722e941b482230e060b1c6f6882b056a3e8425e87cb0f16379c91d84d091c338e419982cf075a0c5c0b693f68837088c3808a58836b088c3808a5906d2297c29f81b504461ba438180f110c6106c470832d17e60b1c95286a1178e066c0ca8b590b021f92470c41b036a14fc111870110c616b45f9441b90c606d469980c111c22d441b48f1714d6179c20d8a5c91c3) (ReplayFast.packedGroup 6 0xf43ca8ef5049a216c3978d95096611fa0cbc6fb0132057c06880710e8e19ec1d691531f762e34807941a8133057c068807121961d3c3a3819709523cec96186fb01320eb466540998a6e026400e85150c2e1cc41cc8267007612fc24083df1ada29a438e89df1b7e0c162a48a5a832f37843a7807102be185c06890cb0cf636bc3f289a907320b4c00781971f761bec3fa809b034f02641338039076a02f47aa41978d4e0f2c40083070b21057e865867b02be4ae42958599034d057e068807121961d3c3a387310cf61d840af85a70a761f8c298852f0aa6003c2ab81970fe61fe42ec885310aa467405f93fb09d20eb49f34197801e034403890cb0ea21d3c3a387310cf61acc1908a5d0352065c18288108aaf297453288e3102114ee0af876101a21d4c33d8daf0fca26a4169800f08023eec3f9853b0f2a1c542228f8e8a771ef442a84972661057e865867b02be1f940d3c9a91d860b4c56a415f8e8e1d3c3b080d100e2432c398867b0fc614c4297800f034e1a9c2ab855b10020ccc52e8a651022238c0af83ad1e11057e1cc815f0a760ed4133453b8fc6216c18e93e709d246320d3c7610042432c0d3808f0666391a0d3c52f0a621f8c3a887470ec2144c068807121961d3c398867b0f4e1aa429784430a62003c3f18a5d1022299447185d9017e033c9fd896707420eb47b1897f0ffe0c240d38235103e41144ef89d9189a241c4f4853b14c645a4525497f875a145442784f309063d8c75e904513be31345318f6d1f9a32dc538496790aa1fd47aa45d980720ed442a885b0fea1762471c7690f2e1e54998803f11c63d8c75e89bb0a022962471c0fd2c29235e66c8a588f4f003c3a380d100e2432c3a8874f0e6219ec3fd86b3064229740d48195032e204418287970f2a213401f831d291a3d8c3d3881f947628d451c8a1113ee32a451747a7a08a277c47f8dd914850c16397849d007613a40bf8b110732045c3d385e5028a01ac2f58a35060a292a408cabd156e2a945138a7b195228323d3c7a712e22ed438e8a688f4f29a4516897f1496188c74f4761a5861bec2d18407003a430c878471d9d7a3d8c40f453b945e27a452240d1858e034229cc62317dd11d60e481a688a33af440c42a1964a266a068c67b01a21f944c987530ea20cb485391cd134a423c8ec80632126003c4ca83d905420ecc46190e28543093401f87950e5d09e62cc852b1fa61a9c76140d1858e03420d5c627140503463a78747065a429c45b40718ea6006403880b301a206ac52a82a083e3050406f41ab8166034437180190e9e1d1c45b40d1816601c400c90cb0ea219eca6182c701a2345c29d8539001e07240fc9575239a069c195871d0e2e3bac0d58c2d06390346059867b29861d3c00c807110461d1c0688abd158a2b04a5e81af9a962ada068c0b30cf6530c00c874f0e8e01c4411875321961cc406887e9138e2ed440c8a55020757047168a5a81a3006455a80d115762b0c54b8cfb080e310453c40b380e21d4c33d81f108a2299c00c874f00e206bca6e867b0e621d3c00c80710166040c37181af104611d4ae08a47145627e440c807913be36fc65d85510a2a09e223ac019035e2f0213cc5d31f7906be3a7807100321d1c08180b30cf61d4c3718475035e00fc0fb82790b5a14cc72086471eb626f213cc7470e9e0064811810283ef219c5b440b388a2040c3a7874700e209e4059801903ee219c80d41f78032545a059c27908a20064038951704f2040c3a7874700e21d4c33d86e3016611d456f803f1d5640244b381f7093641f223ac4990f223ebc23a40b394ca0064059951329ba562c411862d1782556cae08a451a2634fa13cc451020600643a7874700e2208c3a98731102209e45628ac115164a5499a81af0f4e1d8401f47a78932418213cc74f00321d1c13c88d7158509e63a780190e8e09e446b8a8884f31cc43a780710032208c3a3907513c625dc4ec890713c226cc3a88753235607fc06086b92196046433d88e31576294c13c8a7900360cbc964912f283909e62fd85011a4e19a4319863117e21dcc1d187a704f227a2471c74f00321d1c46bc8671749204600c8a3b148228fc51e8a3119e24a5493085fb1e72479c517445180321d3c3988451148228fc46b8a3088a31d3c2288a688ec32b3420a81f3065e35ac54c8d05074243f2228c0190e9e1cc403888231afe41d2081c0190e9e01c40818a6910461cc47b19082820700643a380710ea619ec0818abb054207c629687611f821142081c74f0ea6432c08181f1000e299a0f8c0190a5a4e4c0478e45251e169c2cd8a7915822b0c55a8c41152d040e08180190e9e01c43a98731000e03445448ac11586294c55a9517147a282c299876b0bf601e41bd8c991dce204431083a1063e3d6c89641038e9e1d1c038875321961cc49c987610206299c0f895c320f107c6531801914d614b483b80191046238c0f88a5691c71daca5e8b5e82071d4c0388761272614b400c90cb007a299c83b844111c63b8c0814b5f953229ec6589668820714b43a980710ec2432c9c9810294af295c5228c411491238e296859911c6522a0f8c76b0a5a41dc0f889eb13de2ed44d9929719b228ba0f8c52d107e1884081cca7020607c252ac7610a5a19ec5928655001d26d604382fc904738ac76e8a548ec3)))) (q (q (q (ReplayFast.packedGroup 6 0x2d161988d6a936b21740dad36f0369196603882df0c5e1ac2215d2c30dc62fec163832d1d6a10ac4d2801d005a0e5432c89b49683363c48b42df8d020b7a592c32d138225a42d380910042274607289d11aa602c40be4b05865a0b1c18a8b5902d64d12568c32d058e07e45684ad5858e174c3f286832b8d2b4618a8b59159705ac05f4ac58a562c320e9c19503a52aee371905a954b04046044a8190ba4a0204dc5a1013529c62f38d1a8d6f54245a544bf880e12fc2878c1d0d6e00bc8c14a579d6a442c4d28a558cfa571a529c5eb0c4634348b44a4b9fb233148d94a45866231123dcc6270bce14647d589ed1b7e305c2a4444f9fea18aa19dc5a70f720cec5a2860b24f2113cab18ae9178e0e5c0f4826b0d4608cc00d8da892d725ac0034a3d8ed2303a4bfc1b112fe34c23f3cf1b2346203441b87e7147a44145228ae9027e21a47ec4a458c16529251ec60b0fa21f9c1ef87e9138e260ca52873100e2535a518c1f302020c72511c50119b21eac267827f113d282e9fe8300940716743778c28806b146440385bf0b76135407b8035090d27de5118efe93cf1fb44e38bb50c062e842578dca9377547cae4499b8c6644ec33149958c66483a03ecb8b00fa447a2cfc32f0b3e36c24bfc7d30fae1f6c0df496782da50ba07dc0b701f655a2225c44b0a9124c642e88548d931b2483945598642156204dc5450135040e409810280bf4f7c02f47bb80321eea483c53f168122963c188a491c726f4aea489da7fa3a720afc53502bd22063c78ed690570034415481f901a41ba148c5331b89043e148810e90230b4463647bd9e76577a23ac2cb08e91ee62968e448f4f0b2c5654761858e460238ec77d1ded1c5679d92768d7b14b435e46a9859e3a42325c2c71ff904563c78d1e8203514c4de400f8202003a07dc0fb001d041e083800e810302040074085810a003a033c067001d0186030800e80bb0174007405980b2003a031c063001d0106020800e8017002c08a411180160442004c0090229186e0048110822f002408b40bf801202fa05dc2670176193c3268bf90c3502ee13380bb1df6186e30d86a88177176496382c704ce00ec01e80bb08622274a1891071c02073c0fe40bb84ce192c05d86a9a71235ca32ac9ff1406448c506464b8bb2007c01e803b258e0b1c133858f284647640e782fb0b6638f462e87f31e0d176616382671ffa02d495483b50766514478794230caa07f4325800e8a6f10c42cf859284cf3cec3f185d90632067418b933104ce432c86242678fc6176418b83b50a6e00641d683191e76033c78793310a6a53340ce852b0fbe00b438e82fb0d521d8421885930b3e466c13387150c2d1d865a3840b27761ad43dc89f48e3b1f8c2ec83191e760c5c99883ad0a6e14d4a66819d027e0bfc1cc871590261a82354ceb109511a8678690c48bb3176479d852b016a4b1c05a852b13f6296c516801914be220485c45d98b023cec29580b5258e299c4be84a88aaf30b41db829d048d08ae0e1822904561bfc00f453b8b261644327864d048d0d2e7338cd8834f00f401c86530695065e00d8ad0821b1cc43a3874f00e2034404c8205034e04340a8ca5f100e29a2086ca5b1ada04340a8881913be36fc29d8caf032d14ee4c38f391976280479c8cbb0c46280a0a8caa50c462a62086cd6d021a2064534410d94ca35b44c389df1b7e054451f810d195e24c20a8ca651ada261c4f189770cc213ec4ef8dbf0a92278c4bb84a70cc6152c4ec891d189a297c52e8b050b7e452c74188fb1e56121c0a880a7117a24fa298c8671ca1069e10280990dfa0344038874f0e62069a183c557141d069e6b68cf714d2069c5164279818e3a820d3ca5f05a6069a102c099040a16642fe4205813209e433d8daf040a0344038874f0e8e1cc45328a5d14be147c3118531060e2962298c97312e231345da95bd0bd61c72183ce3521d909e604c86fd0cf614c429790e1001d081637e829f21e1046641f96352a3102663a3874f2196026408c853b00e21cc44338f6116ca09e41838a6514ba3e644f38a5882331d3c534853b0e9e01c404c8f6901a21d1c3988119146a414c518933d13b22e0492941198a76046452d80710e624b0c4fd8a5f00f2424208cc53b00e21d1c3988119150e2a145408a6d0ed6191208cc7470a761d3c038809921961cc47b48d6d1032277c4f08dbf1366046403c911f040a2a8208ccf691ada20644f189770232155a102c205153d155e4fe81ab1fc504666b68f690232155c4338c668ab701ac88f455794ca278c4bb89d9170216849d08f17107e0a246928ecf1e8a41945f8453b813229aa102c20514e114e614a8a84860f204454c42d394be146452d41a79cae30643654197860e29720afcf0f0b19043655b8aa51532346c53d40998e9e01c40af861701a2432c33d8099032e4b0c37d859d0a763eec1fd800f05a61f948cd806700c647643fb92df03fa0c749b983ad02fe04320cbc0990e9e01c40af861701a2432c33d81971bc2168425487f71b5e1a841cc81a6832f057c038874f0e8e14e204cc74f00e2057c3a38099032e4b0c29cca5d1ada0c1e52f853914b5065e04c874700e2007452e8a65032e298c52f89fb142a32a452c419780e2057c04c853b032e0c1a29dc53d1f810c1e37d80d10ea61d1c33d8fbb171a) (ReplayFast.packedGroup 6 0x5dc05090d098970de447e4c3f815e55a25e6cb8b176a48d43e993cc974735fc72b4b798a52194c2ed47ab8fd22de43d54b7d93ee2cbc9464b2181260aa251ac4271f5a0fc2506c67105862322504c5690ad62e8c206498b8e9e2d9c48588e5105a332437f8c9a92b32e2c5be8e68837706ec41640ffa4d2050c09f80ff093655a245bd4a71e020c5a411c0850ad51c5e00686891d7d196613790a48cab14b433d862b0c5e40e2303d26929f61784a318b208aff1e0c394823d292115ee0598a6b116e1bbcaf24557a4f6155c928435f93161ccca448dca818f41441af8627018e262c54f454fa4a23b8c47444599ed21e6c411435f8c4e2a82059c6fb1dfe02cc33d8ef70c0e10d46728f3a81331bec04c8ef481673bfc77586fb0cf60d7c003879b01661964581926919ca11645b4435f9dfe29ac6868eeb1ed219ec9618eff0df629ac6d782cf0a7a3bd47dd8731021a432c1ef83fb001e010403186a906be051c1d5837306da1c5c1ba813b1f2205c420a8621130e0c842bd854f147e28cc51a85f1187d153e4c38655107e363c2a7457b951629fc4ac881a8a9f283440d89df189a153c5008a090afe1dc46bc454f9b7e01e42bd90430a9d283654c8a0d18962f3232ac9ed13d62ed440d8655151615ec54c4ef58cf63bd277fceeb0df622da77dd187007a463277bc67b0df602640038ef58d621abc4bc840507f63afa775ceeb1dea1bec6b8c67b0d461d3c4bc86af1ae21cb25caccff07be19845ca820681b327c44bb89ed189a36fc67f91a111f62c2c06c8e249deb3654775c6fb00ca4b040328ee98df63b9e33d86a30e9e3fd4357918d080a0fec01e91871d7d1ed616787b5090240ec2848e630d5250f2683c6151c1a0e3c16782431db63a846838371218a1a2402c856a97af3d345eb89de9dc749ec02b452f8a5e15a42b2808f15d24eba431c6e310c52f3e0488bce9dbb01ac2644ed7810a15a2755cdaf059e3b6c486824b1d7e43147554d13865a0b1c5688d129d9f09943954ebf8e521cb4275849c9d5708fc7504ea9aada2aa2750d43f06d53a7e19b8eae96cb219c5b24add803a38f2051c0a301422b72084c109066204047104c3f987e081a6e8cdd119fa24c26e1ca6f153229fc6e18a9099472fdc68281f3194616b43f080d719e51b766e8893110ba0ecc0b787fd007e0c2427686dc9947426c68281f30662328c3f0831504d244e2748c679215936de2768dd09b17571c17e46bf8a5616646f186bf0ad532f642e87fa95ab18b48be86630f423cac4ef9260943b0ccc6d949d18bce32f229bca7715662a8429b8a9491c30ce44e845378a3e23821facad52c3d096616792250a5a36bc4d4954329f61aa42f090cf007e4d4c6db41ab859e02d47d991d91da2092ca1f8537286613a439740978dc63dfa02dca5f10263da412c85990b42167452c805b07ea283c0d58097141227fc6938a0512e625c46df8bb5223e207433d806b06ea13242548daf14390fd653285990b3a168412c8a5900b6204c7b4857114d6140431392b512e625c44b78dbf12662ed44ae8b81103a20647a6825f0e72362c29291a70a3220fc1fa876b0ee2247c4938fd69b170dd42df85bb023e0ef47be85012172447c03584c9142200a4009893f08a6134c24348a180d63a4202dc8a113fe016c50c8d8b213122864098f690a3215244a4894f171636fc5c0893512e2277c183881d1032097c4508a291e9e2afa450c9950c4e3fea12cc5990b423a7c450879b1486001c74e8bc0848b091416f843b04b13a7e4508533168a001a74ec68129853a461ba84c896bf1df43944b45968a2d7a741c33110ce32d2590cb21115e17742f084e9007d2c860858b209ce71f8c2b24e678de6328a723d03b1cc52f3e4cf81d1179e15ac17e840127f9267e17f899f06051e8e3d187ab04aa09fc4394e458c4618b47dc4e41803229aa064c07f00020322691cfab1a46304271ec4070df6168c240847d09c212fa71aceab262a1f22264c2c7099138b636f831d0f3237da4cfc7e1133e4ff2597ce0d07262cba52ac67f14a92cbe30a8e0d0552074459783010fc24ff4715c4010d692cbe70681d10c2a0aa42b186b5038e2952176cb2f05d938063118f75229537562f58ebe89ef18942f484f70cc137160178763258936c64298855075e3c3a6cacbc10f36290a6b5c67d2a111ef693392a70f7934fe6ea87e4826704cc0884d258d02569268fc5f7112d103e3b7840e9a370a74ab84d138fca272c835805d2826475a4dfcb53137d34368ac8a429a0b1bc46074cfb8d020b3c6d79171121a475412585cf287e00fca468e1e99b71e2ca6588568c73147c31c80a30af130862f8807c8d870cd461046bf898247c2143c6c3050e1afa66cc32b218d333e2cc8333065a39da665c16925c5331631185eb138e27144e78bb5189225dc40e825f12ba147c2bc8ea90cc625842df814b009a224c1a3945c997717dc7394cb1a9f655a2657c37521fd32a6673950906261a0c36f4b838fda2e0c8c74ca7a85a2fe436e48398dd2218441c8785121e2efc3e283b509c600fa636c641246d274604885a713a1186e5c18baa822304440b2861a8223575c0b2811098b713042064c1998461dd488b4c17a5ae0c525fdc6e7002d2fbe3f48bb724692e960ab8842971b3d1448b4b6990ce3cba5afcdc719b5)) (q (ReplayFast.packedGroup 6 0x2432175c9bd07f239ca173c0bd16950a0601088e084ab14ac2d38fd115c6058c8f142538a322112128c3f90ac9079e33c8e6e83bf1d1c34741bd8d4606f48bb874f0d5e3fd477384b52a363834b2541bd92be175a0c8c7290f8e16bc14582b483130fe42b541878d0210ec36f858d12ce1642095c681285e1b7a090cbc3054d03e633d847681db38740ef8c1309b61092064c681209d01fe893866280db09543d182a711ea32ac44f848701da18a42e040538dfa295a024c6212a1a270a019c3d30f5e0f2c6b44001831629ac5da880906f620743008bb5252e20241bd881d0962012412e8909057a21f4463804b03fe22944b0806d006600040c3834d06a60e9407c403380922ed494b825d10120dec40e84b1113623cc43e88c712120af447e805301f200cc0a9825080db01245da929704ba20241bd881d0962079c68f404997d60af41bd82eb02422ed44049297103a12c409580490d1619dc1bd8bb5101220742fd8beb057a0dec175880912122ed494b825306a601147a18153103a04ac6ec833f00da0c9403f88ad11822dd407c406d8156299a024cbeb057a0dec1758bb5101220740958dd9015601b42a18049019201fc1928a6681932ed4404837b103a4a5c258818b12120af445688b3118221f46ac82531e862ac41a983a50b7203e2036cbeb057a0dec1758bb510122074095929709623764055896101920c940368aad21ca5562064c809057a25845da929717d60dec175881d025612c40c48dd90242062c055890905b203245568ab10cee094c7a18f1d1d360d4c55480450cea19cc43b887b118e22cc4798191224601fa064cbb510120dec40e812b252e12c448482bd1ab234c443e889b118e22cc47980c911fa17c4462418994ca0486055890917d62ed4404837b057a4a5c40e8f31096206f429f81210b6a17dc0c48dd905d621f444d88b311e603241928f10831304844848bb506f6062c4048f31103a4a5c25885f7113623cc14085b911b60af416c8961259a0622090c18b05b24b34173865d176a4a5c399880906f62074798890902410b9e19f82d9176a02ac0c592970e621ccc404837b103a17940de853f09623cc44848beb057a2a8c5569517134619ec5e58bfb0d6218ac0d4906d05d604ac43e889b116623cc06480c108b616c20decbb501560b9c0c58a8906aa23ac4608809246a2b0c2a9837b103a4a5c4848beb057a476c0de82eb0a8601cc462896103220d3a173c553176a062c94b873310123cc41bd881d121219741738a8d23b604860de812126320a040c3911911dd06f65da92970e6620241bd881d09623cc448482bd10fa226c45288c711b623cc4b081bd0502014c46c42e78cba2ed494b873310120dec40e84b11e6224245f582bd246a0d5444d88c111d6236c14088c505ce0c8c0de800111b3061cacf48c5976a202491a837b103a4a5c48482bd0a8601cc4b080f902a6231232ecbb510120dec0c5881d0bca4a5c25887311e6224245f582bd05b23764175831f064a04ac78e887d1136225c46388b311e603242a1807312c223141d08191154e268c4de8e21228a2ae20c8c3a3074a064432e48c593d230e477f81908aa72ed4404837b0156062c40e929709623cc44848beb057a16d489185f71c7e2a3443e889b112e22cc47991db03ce376417583250191079e5da880906f620742fb92970962242415e81e70aa5094612889e8850320241bd82bd069e4c6414082508aa722944b04399950e1ccc54142a58cda2a4211ac67b2b2d079e2dc8fc5030e4c620c5c019176a062a055c0ab03ce2ed494b83991212154c398880906f620742f28235054a1ccc4628a9c914b097446c8188846b21849eb8c550efe21541d0816f13d208d4395914109d247046f3455387322d7a055c0ab14d5079e0f383998156390211bc9b119f9079e0f38bb510120dec40982d9252e20743988d6d0b4e19ec11b8b290d5e1bf419042378802154c81c41e781562ed45358019046e1bd40f382a5918a2a820f3cbb510120dec0558a6b103a179440980191ada079c4de929709621cc419f82d9073224245f582bd1e6219ec81c92b9121a069c0c182a5063e0ccc1738e6d165201ac44d840911e63afc47e8235033a0904075834d00620e840a28e2906390a96486867b137a006415290c51d7e37dc2048315032a1ad2152c235033a366c1a6423797d62ed4400831f252e2d5c39881a91f2502ae6b1823701560dec5da833f16ea297c1528401273508de5308bb506f60cfc5ba8a5f176a4a5c404837b103a17943988d6301562fac15e833f0a5a268c11b82eb00d615b46f1856903d2168c2068da9114a56b4016802f16f24a4429484f1247209348a04237976a4a5c398880906f620742f289a3015614b46ac84b11cea0cfc5ba8909057a06c444d887d11e6231c47e89a9008203e401983a5046e27a26b1cbb51ac657e45324eff806603e26b1cbb510264a5c398880906f62074055833f14c2195475240ab906e2ed440982d9067e02aa5afcbb5102635b46b1468f8d022d7a315c06b05d606a433d862a83131a3c0c44ef7877e40aa1f9c3f31f5a109a77acf3b207d3bae16392a9226a3eca771c7e9138e2e2c5858d8d279a434a734c3f924ce15aa664cedb2b8d056e85f82fb06020c7c035815b0fd9326e370801689f713ec312866082ef) (ReplayFast.packedGroup 6 0x14ac1fa46a79f9e2b3c31084151b3d09e635287e4806719e48388c0f159a2c6c01989bc83d30f7c35381e904f2297a3b3d10b23b105b62d488ba80ab05b402a44b980320b1c8fd84b919ba0bfc59d813f075a4ab447481fd0222585225cd1fb0fbe24645df9251109a1cbc39484b90ecd2efe0ca81fc96771f7c163801919ba0bfc09f94ad208e0e748e6879504ca4abc396490f875a537a3c2c785121e39cc59d492190c22efa173c52b0b32006439889210f2a1e5c01f8f0f05ce36148e08e7723de48344738ee11b224d9a490c731003224846d2852b0b323c42785c76900321664295892111ce55447858f11898212dc73b856b0e4e3b8434395c69e171da400c8da588fa47c46d24f098cfa14d46c842cb859648824ccc75b133125ee33d86e30f1e394c7c88e8d26a21c9c4bd872f26ca2c449ad4f0788e215ba6c1c13502212bc633d810d0d6104ce26483ad163a04cc474407380e62bc248fc0070a5a3fa242bd3452b9d214e39594fb09321aa401f465580e2195202ac85710a60ec43c5805487e31bbc62940a58fd2273c4bb89cd166233a425383f1014a247a660c7e30fbe360c20f876918261ca40ee8cc09c6f4d4422084ef0e4d10de21b8e368327184c706860b27623e0c0c94f018c26383430582410e2d0576191815c9a731da460a46c3865e524c18c465f80360cd432f86c2917322e44514b9b9a721faa0aec1b71735039e0ae816501cd3bfe11782690461058e7858b770ca6058c073487b8dd61e1443d942a9d7337ac3868f669d3f246457d49ab90c20cfc0b689aa9997168c1678edb0a56032447189a908621c54a84865700720eac6654c358ee22b6a601c2cf00ca1a0467d8d7d0eae07e412592548503169c7b08c3505012286450881c9697016caab45d39636174c6014921a382378c5a58da51d7257b223ec52b0b324704761861c851b1abc240847d0ea22482136c337039e3a7c146801f01b609b4a3b80d11f45197633d86fd0cba081435886af038610049a58d7c9db34b0c2d085fd0042095404d4ecf8cf236ba75ec97923f10a360e786fd066e08bc119828d2316337266dc6e30cf241c4167905a95bb4b0c56e49ab9486598c66d885282db0eb4a4e89ab02da332a748ce3918aa4b7c4298e6f10ad26fe4a389be9ce700f401c86529c5f14f4770497590c23b6229bce2f0a6d24be31085df1e2d09e6803892f126a2e044ba92b504f139be7af8dec94170b445054e6d937a54248ec4e3fab8e423c9a24c7f880e11f424084e12416430c83f4b3b90c22cec63f84e3285538a6164824b1af92f3e2d38339179d2d5e5ab84869bef3b3c9ae4dedaaba0eda61ac1891869229637f8615055222926f3c90d0ad90f461e8890c9ba309c41804db78c9a4bfa6cdc52b1ae5239e01788e6889f01c42274d698f1e3bca6b1c1c12ae5347e1638cd89a270cd4a374ba7875a2e9c58e4cfdab8e15a264bc681192d2f3e0488cfd179d34160488d17065633f68df890c99f30fd4568890c992f1e443974c63904a55945744c399c5e2a525fdcb472071144633c8cf92012144211dd59b047501563298055007d071e2b7856b1c1a071c4864b7981220cd49c88ee48d371a0c34d4b5f8c261d7c201965e869b1f8c1a64b5792722b6a5a3c90d0a5607e42d74b2981220cd40e7899e8f13317c89587890a190c364de830d2ad1295e37c832914ad2c9e0f594a28c7b1f7c31e890c95c719ec7fa86b495972f1c35a4ac3880e19ec5e58f1e814b227c052886c955f16942b746d38d121cb22e5cd731f02216c18e83290da607f2294c67d0cfe43da0f0c5cb0a5a078424d86870a524e4c121958f04e6439a07fc10b21620db407f839e8b97042c2e5954b26960eac85845cba69614b40b7816d0b9614a4085836d2162124cb0a80ff0061212618c831703ba2122556c26315e626f41378ea12b321264af048db8b8a17047e285ed112d1cee057858e89a725cc46d40a992ba2ed46b68819103a16fc2dd873b0e72047c1e184d301512a9e17c82f704652a8e0788813156619b455149bf9f4e1bf44df42a5854a2a4a424c3a110912a8e55580f1155d212642492569543391452e41038206206254ed1d5096e1c5a4e1c31913860c52505c31915960c524f4cb5924a2270e1da80be93631ff43ff859d0e19259e39784e91fbd23d69fe88f492bf04442c848fda7f200c247ad0f705f923ae75e881c91b7363c6dd8f2691b300349b348c5a1ea4e7a065c805019506269fe87e30b4a02440c446d98cfa1d442488ff48d6750b4a07426d86720f943718c630db219e4593826d171e3a440e791990592036ca8d93750d6641a443348c190aa214ca738f0e916737b47874811865e2042456c5970685229684281cd1c19129640385eb1cae20742dd85bf04be129408f867690f71bac64b828f177d21de19687e30fbe344c02b91d8853b179c53f4223985a0edc14e8222908b49a481495688f5f1f4436040fd8496090c08380fd092200c23d1c03b1d411b1e3638dca8d671acc1e58b468d1f3d34539465d8d021e3c682462b976a25742dd84831cae1cc408a46038dae36dc6e845f7805e3d5a2ebc2cf181116e63018f3c8b5f1f7c7a94553965e15b42048401217e282a2a1ca550ad911de007803086f700045cf435386521bfc52b434f8dfe3ad21a6d29d0382))) (q (q (ReplayFast.packedGroup 6 0x5249d290d081b30cc40fb40c780b626ac02d886117e6006429f881328d6319c08640b380b6006406c80e5018e51ac43089ab17e602ca063c05b01ca0364063801914be14fc0cc8d2f03ee0cb495282678352094e5328a6117ae298a0fbc05b0032297c5328a6114c628b450a81b717ad066602d80c70032297c403819881cb031c02d801914be201c2ce80e510c206662fd8a6514c2355c52c40b3864202ca072cde100b5036602d85a1016a0ccc29f8fdb01b2026c4088f3b1aa23f3a06cc05b1fb60ccc62b85a1016a4a540d5894b01ca34f429d884b0b25031e76c805b018e3ac419683310131031e02d853f1026031c1678c3d03320cb413340c7818e19ec6f0801901b21fd41338d73021b0c842c340d98cf6043406c40c78cf6043437e80c701b3435c57840d38a92043413b40c7875a0b3c1988e3b1056099c18b8d6b1b5d02ce29f88130b0d01f658d8545168901ee575904880b7016c29f881300f6297c003879b191a290c4298bc080f7016c3cf8a6b102614fc22c85fb0b6a1464313807b067e01f45c0891d108620fc6c78e710b7616fc26b80f506922b6c46483c9261e19d4438407d902614fc22c85fb1292276440e8a1b06ea0b1c059407b94d6189c28c88130a7e11642fd8a4300f60b3c4a489d9103a0dd403e8a2d01670cb4595407d8bf629ac4ec8dcb102614fc22c881d04be25bc4a486270a32016c3cf90b90d9639d4199890114b248cc03e866313d644ec7a8407b97022474421807b107d025e3138b81123a210c6c7929f0b7e054c48b407b9b1e16ec2df815309ae245a02dc8130a7e11642fd805b1542025c063800714be261c059807b01b227ac0698bb512ba0b3c08ec81d195e16fa06cc05b1542031c29f8a6b10261164445407b8a7e001c52f8a6b102611644c48b3f00f61124445853f000e29ac40984590bf627ac5da8a6506be0362059ca6b00b6031c29f8007012e2a8440984590bf60e849d089eb13e22ed44bb8a6506be349c059898901b22cfa059c5fb14d6204c29f845900b62a8404b80c707424e840038a6513d62ed41af811d0a6202ca08ec9f112ee349c53780d9145d034e29f805b018e001c4c38097102611642fd8a43178219ec37e921e818f034c53586ef0dc6016c550853f102617ec04b80c71a1a1e6c52f868f130e1ae422c8a650d8e370c41f8d8f13be27644f18bd5189a25dc6368d2715aa2d0a069c53f0bf629ac02d8aa1018e204c22c88670ff63d9c2d680b3160a297c4c38a650d8e277c4ec89e31b7e2e0448e8977120e16fc33184fb14ba04740a48f2b1b1e2fc2063c8131d05025e409809701a6025c02d8a6b102614fc22c85fb018e27b44f58dbf176a372c40e873106ea132466e806b0a96241c28a879b0c5e0b7a063c05b0a7e204c2bd8097065a0b1c5508a6b08b2031c421883f07421da44749251116e1a040fc8d372926297c3288497087213cc7c884f504a64ad2063c32d058e210c56885ad07420f9402b88e8812f016c5508a6b102614fc22c85fb012e15ec0fb80c714c907de29f80071542204c22c85fb13da27ac8548bb51141031e9d0883f07421dac4748a751526027c8aa8d26812f0cb404b86fd0cf63ad204bc53f000e297c535805b154217ec4098b3f00f64a545478e7910262cfc29f8007130e297c5508a6b08b217ec9d08dcd074223a404f904915d63aa203dc5fb102609f43478d5f162a1e0202dca6b102614fc22c85fb00b60cb403d800714be189c04b8e3b04da09f44d78d5e812f001c4098b4a80f7016c4098dc71d3a2d2a02dc5fb0a7e204c03d805b13be278c6df8977018e151404b8d95060e29aa063c05b13b22e044ef8dbf14d6204c29f8459000e297c53285190c4e031c6ae8294818f204c0fb405b80f6204c02d80c703ef219c7ed405b80f6204c2fd809709520f5c02d81f70d0236bc5648a4283ef204c0fb43d78a7e1e6c52180711591031e53588130a7e031c05995e4818f14fc0038a5f14d624cc1eb8a7680f729ac409853f08b217ec1988e3b0952031c03d8b45000e297c31383d714ea29dc51789fd0ed62c2485c43d794d614fc0038a5f0c4e146440984590bf6299469389731b7e2ffc14a407b902614fc22c8a6b0bf6151453285a119e20d7c03d8a7320a22ffc55440c794d614fc4f1897707ae151453285a119e201ec13e80c71a4d0f5e4f1897713be36fc2548a6b0a7e2d14003830794be2994183862721720f5a038c0070cf201c2347c5fb13da27ac4f88dbf176a25dc4e88d270d1d026600c80988f0b0a4c0fe40978b3a2da2038c79b00e2113ca8d809689ab1ba43c243e18a322e2c5da895d2466152440e83e10252225c449887519561352499c8070be214fc28c85b51026189c4b68a0714ea28842808d27002625cc4b889330152114a4b6c6270be2201c28c876b17fe20fc4fe8a1713da27ac4f78dbf131e2ed44ae89b30a92152c70e808b12da01bc577413982720602582c79b10a615ec6864aeb92ae31345c589ed19fe152c1f38e06959f1da46304853800e0cc465a8e9b10cd0786167825903c214b491290ab27264e8c4d48e810486214a566cb051139158e16785990e0230a45f28a45003a14ac66587b5244a09644d485632a1232c245dce771db61ada0ecc3310ae2282c77f822f03b22d6492883a1226122a64548aea87eb) (ReplayFast.packedGroup 6 0x20742529637235906360848a6b0096290c010804514b60b6429588b5059e095445d4149821229ac0258a43026701b402281e114b5042603688130e06373c522406d94c6204c532810914d6006452f8ea5100e06340998a6104a63d34336873323e606dc4f089d9142a26cc48e8d2f14b214043228cd707d60f8c3b7876d00d904ce531881314ca0424535801914be3a940c6804514b60b642fe8add14c6204c532810914d6006452f8ea5031a011452d82d914b205240998ed91ced06360228a5b0b46166452c814995422b8452e4133808a296c2048401080e14ac00c82050cf61f9471b87ba82132994409804514b6298c41b95e510ce2d9452c8501188229747e986fd142a2ec47e98599106e3dc40f48cce81cb092c727823f0e2d036631b866d16aa312448e90d52c6e33b491185bb08422d5a069c5470421031e342868321ee192205dc2c7044634dc0fc925081331ca498a87ca80b707248df91c500d648c2028c66114ba13d467a8206808b016c022809900a20eb442781b480a3016c0638861008a014404c80bb0a8a14fc46880d30de2328a069c04500a2151429f88d100b6031c04c80bb15420ccc00c8a5f100e14642fd802101a60b3c95688b7062e07e427684e929263b4c34192290fe64b3c4ef89e31b7e25dc2a5866300d605cc07440d380a20114468809900b6031c430854515420ccc00c8a5f100e17ec29f80d310325a0450d87310dc6465416380ad11d1034e010853f1ce614644ef89d913c636fc48e89770a9616ec331806b090605cc0748881222211a2063c05b22de011205dc5450666212c89e8f670d9a513204cc04500b61e3c022805b01764cc4602805b017601149e985fb10c202644f189770d02014402d886114ca01142a28aa10bf6349c1da83f114b102ee42d805a80a3011402d8051284a016c022940300a101a60348f0f01764cc43cc80c681770cb4163807d11d2494405d8eac818f4cc4059c2ef087a3cec654859481531e3c5868e5305de3cea04cc01914be201c4bd968080a3011402d801914be201c2fd8051224620641ba8731013201a466e8133230e1e3c81940998bf6016c02280510132006452f880710321cc4891837514ca039450d8f4d06622bec530897903cd026600c8a5f100e2064398883880a317ec29f8aa113c625dc33084f5008a016c0288a6510c21ba46e7946b10f616b2028c5fb13c625dc5508a5d0cc213d4331805b13be0114280801914be14646df854907be3134795820713fa1054377810926e1011602d801914be201c28c85fb01662a84054809910c2014406389df13c227644f18dbf189a24744bb854b0b7e198c52e8a6509f601140a48f2b1fe635e45038a050e6633a2063c0510132016c430801914be201c2fd968080a3014404c87f7015202cc02d801914be14fc06982c7258e031c891837505fa11748ec908f10ad031e345809900b621840598aa10032297c4ef89e31b7e25dc53280d9018d034e02880990fee1fcc02d80b30152006452f85190bf603944ef8dbf01a5039600c912314360dd416783ad1fda2c7204cc05b016602a429f80510b5a0394196833101320cc4196831f00b602a429f8019102607dc4d5858681cb016c07283b3016602a429f80510b5a37c43fe86fb0e0207dc16392a5177e270c086c87723f5039605980a90a7e01442d68df10ffa1bec38081f7058e153a054c0510b52296402885a901662a8402d801914be17ec29f819901520634072881512ae2ed4086418d8bf6260469340a9833201442d480b31542016c00c8a5f100e14642fd853f1026099c5328d2712e625c4626898f21522ed496780a904be081c1f0818d1525099e3cf80e514c106660598aa100b6006452f88070a3217ec6f489491b7e24744ef85bf1e9a29944d58a43021a0d1c60f8a62821b00648908a5e81cb0ccc53288612029031e40385190bf6448c4ef89d913c636fc48e89770a9216ec27d84a71a4e0ef449b405180a2016c05980c71542006452f88070bf60dd4072810d1ec6298458e80eb2116247453289d91e9904361ba801914be099c66e40e586ea016c550801914be201c28c85fb021a25c453280d91a4e252448e85bf01d62c740728f62821b0dd400c8a5f100e2ed44ae88190b7616fc398848301d62c747b18c2919ba1aac57140d986ea2a8402d801914be14642fd8a651a4e036485c940b13f503662a58edd14590146063805b01662a8400c8a5f100e14642fd912313be27644f18dbf189a24744bb85bf14ca349c06c810d1192014413680e5033109b63458aa100b6006452f90b9057e09dc8a488fb094e3daa086c0d90d16031c02d80b30032297c89189e312ee2a842fd8a651a4e277c6268dbf021a066485c826d04ef513c500426d840e3ccc9854199946628bc37d8b94821b016c00c8a5f0bf602cc55080c72246278c4bb8a651a4e0396196897d14b1036602d801914be031c06c8a2d065a14642fd912313be36fc2a5806b04ce31f206cc05b0032297c40380b3154214642fd80c72246276448e85bf0b76278c4bb89df189a36fc16c8a651a4e043480b88c914860aec1d680d901c904361528207261641ec7a58f3281cb0c5c04f88070a3217ec8918d4713be27644f189851b7e31344c7891d12ee152458593cd229616ec2df84fb094e0ef41528a931522)) (q (ReplayFast.packedGroup 6 0x2ff2410ca5f10160cc4679831703ba0e849d089ed189a20542f38a6524ca357a3d8c065095236bc45a86872a1258bc471478b90ba06ea3bdca690ecf011452d470794d6179c3138331252a1c1c695866314ba3cac3dc8a0480a3179c8c789ed13e236fc626897719fe0f7c02840d58dde01f406a46fd8bca1d9c7308a6b01e216d403286c70dfa3c5c3a08f99101620fc4f6898f0bda1dec5398a2f14de29d4719866d0a3e254c46990a310dd1dee4058a63107e1de64f6906314b91d9e7308a6b01e217942da86c70dfa1d0478b8f99101620fc4f789b311ad1d060788a648dfb0b3c76d852b238222d435b46c78bae300a362ca550aa51ab63f681b1036e285474d89c50d5a451c46446ad938a2e04292852710e229ac349c627175620fc53187751e6e290a348c38f04861a42128ce0d04a1117622e941e8d230acc13a425d8fa61f449e68f3f19720fb49098b1904ba57d40db8ff91e26223c28093ec8d1f0b1c18c927b23b1154e2b6855308121ab4b254673a9be0b247138747052a1c9c07e8bd88cbf1d1c33d87291b121c9c26f947e8c931a24945462f9d1a1be46e2430d816a0b3c7e78595087651047d9831d1c3e037418681072079181e16390bf0ec23a62302c32b058e42fc3b08db4815f02bc5d745438fbe2cbc20485428a5319fc33c852929260cac3b345a98fae1a44638459f85920cac1d68761163a044418b4587ab8e1a1c6b9457b850e1dec60a4563812254022a7c67d1c5514ee69488250a75151e419853b9866090c70641e78efe217c0f388548a630b0443a452f8c661de441f4503a04a31da27fc6c10d8a19cc212438587da19b43f4850124262cc44e389cd036e06e40d8893512b211543498ff928d904be2d28250824b1db4634407f89fe04ba012c25f122225044cb8385004a04a4092807f0e8113de34486870e4a13a42738605219901fe2a883ed00fd010e021887089e33cec12590c489d72bec58882491e1d064e30a819289a72ba441393b6899f13c4aae8656833f1e3c3448b0d033e068c7ce882089870c6428a93c51156479225fc7ed138e2fac5da916b036e224c58390e5290d1296163868118f23cec0fc824b1d463a82091c1cf0cf22e3c09184c327b512060ee915c852b474420486b503920be46f34251921a094414a4477810a571c19e446986562f4c6eb912488bb14bc0424459859e3a846c18372887b583475f4439abae0c7207ec249048603f401f848d092e11da1f8c0011a890fae39e889487cb24345e2827e86ab40d444f835487c717ec6bf88ea87c319b460c89ba87af169432f8b7887931bfc0e7818d1d690ebe09490fa85370dac1b9839102210a5e167829705361aa41b58d8306390e9e4e28c49139a26cc82f84cf1c1642ba16acab900322a7a168c7ed138a20145ea89e715e90a9e16a909c853f3cec2ca41c78cf2074c0e381010fc90a3681d865906e1074e3728679080e074c16382d11f75074e33c87e5038f0a7c20388ed0dca325415381d325f61df43f183a70dca0a7c15381c7003a0a342d1833c851b101c37286790519071e3f183af053e101c47686e5192a0a9c0e992fb0ed2385c4bc8679183a16940e3856f0bca465c3c78ea129ba22ac5358f6319310ebe3728679183a0ebc04790ca875f1b9433c8c1d053e101c4768c95054e074c97d8555075e385c00e84bf09010ebe203875d0f62023c6c043a78dca19e460b840711da1b9464a81f303f2074c1afc90d1a2d0c1e18992d685df1b9433c84351e7602f4a8483fb1d4e0f72153c407121a072464a42a58e5a1ca4aae84eb25a50a5648685650ad2100c044803084ff243467e427d939e25dc0998b8c84ef4d2c303426d97be04cc2694267ac462252030d2b910b61ca41b1852b0e521c9c6fa81a323de10040308594823720144b989df13da046a108c2c7161907de2048b7c83d359bc59941e787620ebc01f878b0e922ccc274872b06b220ba0ccc67903be1df471a418d8a5251da0c5c7971e1d009e01384f720021cd427f85e90f56198413f8629054e00de01b88f88293167c4088f3a8267273c4bb89c51702266a084ce470ad204cc2b540ab80da0154055810914b904ce260861d026e2c8a084c04514b64f5c4098ad70b460b6452283331782158c52140ab808a296c409805500da4f5c56b831f14c629ac40287010b4611243cf85711c8a02ac522833327c228544fd8c7f14c219b40db810913da27ac4f8898511fe263c5da8977127a456cb1b8ced2cea140a084ca431c8a298c6118d8f1086245c0f08a5f1d4a147c4ca809712dd02ae40982d9148a2f0202ac06d14c6011452d82d91026296408485a70b32007c5508a5d083e015453588050292297c0998a43178202ac381895713d615f44218cdf013e0cc41d08769074e0b8c18b89bd09363bca099c1490266297a0a4c05514d620140228a5b0212166452e8aa10b4e27ec52c8a630a3e45a45298c5120ba255c6268175015627b45a04055808a296c084859914ba29640368a630032218452f916912ae062c02a8a428213296403681090032297c4038861170e298462a86211bc2298c336801914be297428f841f1a320af44d58a428213042450a8a5900da1e7c531881314d620140a48a5f1d4a189c0c68a5d0a3e45a45298c5112ae256c626814d176a257459689731baa) (ReplayFast.packedGroup 6 0x1943cd8a5f059e24c45358f17027a0a7428283870666409c5c4450581061e6c16781dd03fa0924713866b204e14da14eca5f027a202c765883f013e27b418b831d189a0ccc0ee88151712348c531429b8f3602741fb807b00ce133c0788083059e1da414b81fd053a139418e838705360ccc39085ad0fca32f4031955d26891396078879b130e297c1d083ad14d63c5c423813d13da313c62694b3102a586c3dc8a62853b1e6c14e829787520a5a14ec08300ce05b400e809d0ed21e6c1fb807b14be07f414e83a107560eb4708803f14d63c5c272884708f627b41ef8dbf1752296a14ec2cf053a0c721fbc53d13510a763cd82970106019c0b6801d00f6027407882cf209a0a6cb0a836d0e42175c9d887e500c616241e783f7218655743fb8e3880f7019c267879b013a297c1678b0d0d0214f403d83d514d61944405829d11a214143b48513013e14d67658a5c8a27019c1678b0d0d021e6c04e853d00f60f5432884cf14d60a7446885050f22020c00e80f1062e0c7436a8cc70fee06ec28993b1097a13049b84505859e4c4c36b8c53085e041c031836d02e20e440c043d58d021e3c301429d8f3603c452f88371e2e04f414e83d508f3179c52d43d59e5a198214ec80b12e625bc6268b811cd620fc0f8c415159d04f654a8a9114fe0a746178a6e80f71e6c04e868100ce297c1d083ab075a2b7c53587910dae10546278a5c80cf133c3cd809d130e0194078808314be0b3c03d8b0d0d021bbc29e802100ce06ec23c83330a6a0eac1d483ad007e29ac328879107aa14145ad813d03e114d60dd8681059e0c5428986cd0a0911e604e84cf00f60b3c586806703761bbc340879b130e01940418a5f0b5a404c3ff847922de29ac40585130a0a1da436691611d95144e7448b5a8a0b4ec457f8b390e4d11e63cd898714be0e841d583a9075a0c2401f8a6b1e2e1e448a78d9920a9019e04186ef00421e6c29e8681130e01940788a5f059e21743fa87f314d63c5c328880b07aa0c6418b86cd0d9e0e841d58bf91d920804809919b02fe453c4f5895d00ce2ba473d803080cf00b41c8851309e6120c1ec85bb00ce17940a243d58d020b3c03183d507b211e4058812b285e0c4c39388b70eaa547223cc09f1016404c82693451d9605ac3b4836d15fe1c9a03dc79b013a020c52f84790d1201ec42e87f514d63b442eb809f074214d203dc4790d0e1a243ef80f1099e020c032879b1d7206ec72c850500f6027c04e879b14be0e841d68a6b0a6b2d8c52e407b83761e6c04184790fbe1a243438065099e03c475c8e590a0a027c2f2809d130e297c167829b0e4221545358f1714c2296c03d8a5c8a0b06ec1679569026e2ba473f861906b60d8459c831d0e560a5c0fe447981e2133c041879b013a261c0328a5f059e1f9429e847923b20ccc3fa81bb0a6a0e841d68a6b10164e844f68dbf0a7214145324535859e0c7488a81fd15d209248c944798f36027429e80f1099e020c386806307aa0f3c29a85d706661fe49f087f5268a11e40dd803b203114d63cd809d0a7a018c26780f101060eac29a8eb92689175e041879b059e0a6c1c3824903f914d63cd8a5f10ba29ac405809d013e03c426783a1274227b45328c4d0a0a14d22c9d0c515fe0dc229acdff1509141652d8a610f722972267c09d00ca020c3cd82cf22a626fc6b88c3d0cf61d3c3fa86e3222a0c6403183d9079e3c7a04ec06501061e6c04e8ed91ae21bec07940ad8a32189c5ff8a2f217a27f204ec09d0b3a035403280f101061e6c05684cf1b5e22d434387152a12238c218850500720eac08392e28a0b00fc32b885d25bd133e07884f11e76092c324943f153a0a5c3c5879c815b1d5c57f81db015a1f7c79d853504960a9c727943f15f60c4c2188593099e259a056caff15d20b3c6d788b50d0e1c6c0078370813b141403284a91b5e020c04d879b059e2c343d888b50d0e02b43fb9509105e3e841c88b39013a55a41ad8361063a44cc395450580ca12a46d7879b059e14142eb8825232e2d6c38d90b28baf019425482cf03762c343fb87b08a0b36bc0419651015b22d43438e6c81070cc47f2877b01e2019404181bb10561fcc056841b1c7633dc00f846f1eca20cc0158efd248d11be1c7918b248d02b63bd881301061e6c0dd882b0fe60b3c056882108de30f48a98f0d0cf63924031446f8ef602b494a8821209a027c04185d70f361e2c0dd882b0fe6296c03280f11fca0cc452f82cf0e0e0e841718e7d06da0adc92393b115fe11bc23985051b8200fc24880b68e0f29ac40593a116c627b44f88a95152625dc38348218ef602b494a80830bae1e2c3cd8f17037620ac3f98a5f14b61464535880b00ca03c47f28331059e0c5c1d083ab27423fbc0bf89ed13d636fc4ae88210a0a2ba457f88390a9616fc03580eb028920e62f38a5e8a0b20cc1c793b12316491c282848d08de3702410c813107102b63bd88130106175c3c5879b1e2e06ec41587f314b629ac03280f11fca0cc416785ad015a0c5c41088399e1a19ec9b086ae815b204c16780d7283a07ac1898e7d056e491c78680ac90571dec04185d70f16296c3cd8a6b01e20cc41678eaf1a5e1ec478b8821013e03c452f85e71abe20ac1d0831503ba20e45518537152920e62f3880b17fe1dac7658a6e9057179c40593a116c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15453481d790ba37820c9c32d10ba2ec43ff928113621a3c2c0869e826f03c45348767026e1bd402c8a430b322e1c5d9832d178104de0788a69008a296c09b852b23f504de51680f100aa29a2088c5a30df631fa072d34b1a6a569203dc24306d60dbc3f0934b2b1e2bcc1e9895e80cf1c9c56984911d8600c2032c5651d8a131425b872680b30b3c0338059003214b45358edb04b20b7c61e860b03c2579202cca5f01ca29a4403805900f60eb4167806506620c5c04f806717ea24349ef8edb0cba0274aeb9493016e573c1b98b1d003e0f3448d837510aa04dc2b6856907be1fcc11981a90222368c76687330d3904464038110826f0dd452f88070bca044640e829d13bd039602c80e500cd019602c806700ca039642e8d2880cb019c072890d00ca01641d682cf11ce04dc0a1810924a223a4088819306e504de1d682cf15f62c7409b8111063a064e1498b0d03f903960328059075a019c167819301c904260a1839e81cb393c344824b1699019602c83ad059e1e2c032890f1c9e585412583cd026a52344748c8901c901960338059059e3b6c3c583ad121a35f40eb8b0d187a47ec72381091bc615b42d181a723e207f411f8ba680b3019c02c8a6903b61b1c03241d7921a169c76b406580b229a40788a5f14d6202c03382cf03ae166478b8d2900ca17944148e0d048639f41b883a101d64e844f5895d0b7e05b628f8a5c80cb019c02c8a69059e05b40ed8edb047635f448680651eca20cc04486a50ad9019603381d70b320164534816d03b608ec1678edb088634a43f987f70b4e007c328890d14d64ec403291d9013e413405b95cf05361aa401f856d0ed2123425d84f280cb01940788fe508dd075e03381d706621ffc02c8a6902da076c11d82cf1afa297c535880b040a184c41291f11a0d081603382cf1db63f9404a823b1afa19ac48680f10ad2159404495cf1eca5344a7a83a106b207749d0914113da1da44c786c114c5075e02c8a6902da076c11d8067121a01940788a5f14d6202c16781d70e1a28741908edb040a1ec4706856900d640ec04495cf0d523d94a68837507424e844f688ff145a29846888a148477019c167806501e24f7c2d181d704a208161c78757048609d411d82b883b70b3c033816d121a30f20b6c05914d203c403382cf001a076c33f8b35040a092c350816d184908160e386e317f5076e1028067059e01645348a5f14d6202c0ed809527be0cc478b8651062a5284a1f89eb12ba26a412586fd0a2a35042c941db840a0164534806503b6355414bc689054d076e03382cf0326019441987570d12076c153420580b229a40788a5f14d6202c03382cf03f206840ce87e50a2a22ac10294a1054a27ac57f895d1c9e2674189830901d61714241872f0ed2298c4248a60840b016453481f901e20812146c4b71d89081603382cf040a19ec6be824b0549027629582cf1db622d4a844059813a204c53582972bca0a5c04e881300ce0b3c76d83f708223aac3448059047e0d9c2018da909761adc3288443051a0dac1b682492bae5342146c3ab07520a321b3c05900ce0fdc40984111d561a243ef82cf1db602742728367104615940848e77097a12dc1d583a90ca2110c146436790260fdc2728059047e019c2088eab0d121f7c1678edb052e02742cc85a70ca2110c00f83670ada40ec72386a906e20eac01f87250e4211621b3c0670b4e166401782cf1db612f425b855f08fa55a41b383310ff21fdc62f4367859e476418b8df30e06491c1b387b70e5511f682680b70d520a369d194c480b3019c1fb881308223aac34487df059e3b6c535809d14be202c23e8aa1099e139476280590b4e007c146856d0c3a04dc0a1956906da027c1d0838710850a3603382cf1db60224ae7803123b2090c1598703051a08ca02cc0671d8a0b3c76d83310ff21fdc895878904d6239c121837100b215b2272c06715ae168c380833327c21ed43fd44cf80ce0fdc40984111d561f7c1678edb052e1034ad48ad727be168c50e93e102120eac1d493a3007e142423f87c926a21a6415a447d80ce0b3c76d809d1026332c35b847c88230a5c03382cf1db6204c5358a5f10161cc43a58e811cae27645c084111996464423e441180ce0b3c76d8a6b154252844218d7d001e0e8438d837287ef0a5c4098067065a2b5c20883f70e96474446f441180ce0b3c76d809d0fbe1a24a6c91fb0d7e1f3c328844323a2104405b8fef2746123422cc50709e5104616788e906b70d6cab443f780ce0b3c3f28e29218a50fc22c88e8852f02744098067059e081433d8eab1afa0a5c0e48f9e870f27b414ecc4d2296297204ec09d00ce071c3718b471d9d027603382cf013a1ba4810868120e50276033829d1026219c7b08c07059e1a046be8a61013a28b214ec81300ce0cb464688671ec22ec42088cf88537297c4058534852f019c16782051c5235f4152847482db0a5c3ce409d83f21a2c03382d919f62be41534083969629a2033c0670ef501ee1d689211355019e3cd809d01e2020c52f84cf00ce01ec1fb829b053a05b41c3893114d63c5c00e8a5b1f3201421c3c08300ca00743cd898701e2297c1d083ad14d63c5c405884313da36fc29c8f9714b601460288a5c853b03c43cd8a5f053a0e841d684e514d63c5c09e8c4f204e52ca14ec0f10106) (ReplayFast.packedGroup 6 0x14402c8a4300ae234479a81d3064221745348a6514c2359c516405780b2290c00c8a5f0066014402b86e300be3d84532885d14d217ac5648a5d13c625dc8768a5880bf015c02c805f0fc624343648a0b0fea06d202fc0570dc6006402c8681034e1e3c586819f036a35a442e87f31b52019202bcb470032016434081a70f1e2c340cf86d701a635a2019c20500ae00cc43086e927ae3f4ca3584d4806701645218051178203c4534804514b6015c3748051194a00cc6f9405781e2081402b805580a229a49ef80551459015e02b805b80a2096202bc20527ae218402d85991be6015a02dc20527ae373c381813700af01440f0405384ea017a028c053040a015c196805100a6016c038805f017e03ce42e877a817f1ffc6f085ac80bf001c52f847900bd01c602b82c7065a0144029805b0cf64b1c4c9868f211e1dec0798c3d268a018a02fc00714be29ac31380591486203c52d811913da27c46df89770996274202bc2c7065a0164521805100a6001c52f880f00b61dec0788057130e017c0388df110ba29ac78b811913da36fc4c78387013e2e6447481dd03de30b46f683b702ce02fc3f2934d00d6043452e854b150a2a1c6918a82821b297c2f38dad150a304454340bf8fbe41ac0e58f57054a1d54957872e80e3001c717810c80bf0164774405780b6014c028832d0ef603c416380591c763ac40c9868f23f602f42ab805680a7016c028805900a62f742d1801d00e204441968bf31852017c14e87010fbe282c0ca819d03ea31f466e809315fa39bc47480bf2aba217425c40718a56017e029805f17ba01448fd405f8b461bec8e1405380b6014402f8053012a14ac07991fa80a70144531805100be01c40788a4b10ba01645218a6b101a0cdc02982c71db606243a081d9810629620c4c6211e3222acad694d92209020e3b58779023101c602f805b00a203c4163807113ee30f2038c32d0e1a47ec14e88010aaa282c0ca8c7c80bf020c02f805b00a201640c4807103b20cb44ba91fb053a0a6c0ca8b3a83b329a400c8a5f00a2298c52e8aa114b217ac5708a6480e329a400c8a5f0bd62a8402c8a43101201448c48c5d00e10626041805f00a229ac0c491891bde5792041c08300bf014402f8867065a076413a813683b3297402c8a4314d2202402f8a6b00a22a84433805b0312295c11089ed131e1c0c00f8a6314b2298420f89a703b10886028884314c6297452c8a610742107c4749251013e0774236857c831329a4550805114d60b64531891f14be17ac52e8a5922d2313408d40d193da313452e916914b1017e196886100a2017c0c480591002034438681cb03822434104856b0ad236a426095512a4d08261798cc881a3006402c80d10cf607243558ff5121a0a342b241898352218400c8a5f00a21fcc0c480d10cf607240e886af059a0a820c4c25314d1017e534801914be17ac430805914862024028805f0b321fcc5508af100e35a044ef89e3189a25dc2658a5d1566365c53b405f80b2017c0388cdc81771f041e640718126006402c94ad05e20e7476d91cd04ca1c5cae3405f933e0bfc18187e30175016e02c833900b6017c4708db30b4e02445e7820910ba01c401082270f4e0c0c48680bba95a2822038c0910b4e0ce46d988e100b2062423890c705fe4de42b7405f80b61dec42e83391a6600644df805101e24f8c02c807100be24c426883cc80e32174748405f9ce605bc428803f09d2181c017875526b9016e02f8bcf0ef6017c5e78a5b00b2290c0288a6b00be105c5e7867b01a201c407882d3101a297c313811913d625744f68dbf0672179c02d85bb09065494302405f80be01444b58a5f252a01641108bd1130e02ec102c0f10ef502ee535862700b2290c4068a65023204f44f68c4d2c3620542f387b91abd017e19c805100b202ec48f82050502017c8fd8e2f15d21f7c88a908f188e4942102ca69040a1d9a05dc0590441017e015808d1a1d0146028805f01761b8c1638a03054e2f6c47841f191b617a42e040bb81761d0402f40bb80a2017c50180bb1d3a297c0f8885d14d6189c52d8a591f0a29820f8c0511d3a297c9b7842914b502ee02f8051012a0fd2041c59917e501a642e8059036901460288a5c80bf014452e805f01761bc437180211bfa020c1fa80688107323405d86f11d3a020a05dcb4f191a0cb49408bb300d2219a02fca0314d201140288a7f065a2702028c2b90ef615c415c829101e201443718679185210ac2d6405181e2299415c8a5b06ce1bbc148805914c201448e3801d0ffa217402f40518176297c37785710572261c0288a8114d501462f386ef1c8a15c4575805103e215d21b3c0bb14be0ae45308a5913a6296a063c7e1018d0a461638b0d057215c405d853d16361f7c16384a10672016443189cb011a43dc57483d922263fd41c98cdc81770ae42b8805900320cb41b384a1058e1dec93982110d02302414880bb00421fcc6d084d086cf0cb435e821085731a045928571058e2b4415042a78dc619e44fb8b2f0fca154c9fe82f30802325214ec2c7139638fc8ec429b96b227a45664275812a1664622425980b2586211dc85d1781081650e85a700b223840488ddd004213249bc8f0683c3006452f8a1514c629645168a5d00aa45a4534895b01e2217449a8a651ec224544fd41db945a)) (q (ReplayFast.packedGroup 6 0x3b6c17e9169278a536204ac66d0fd236341f18c87138e0fbc1f38345068e0d04484835081070c7c04189fb064a0c9c5dc8a2d142a0dd4163929905fa070410440838032297c041807d17720aec1ba90c71ec5020e05a8d3b1fa205242168f0f019e39b203ecf8b14b9019e38281e480c3020c1d680070106019c03e877f0e8e192433d872701fa018404a82830d6a1bdc37c802106ae2f6417a91d107160be425b90dd0ce616aa04ac0830efe1d1c33d8727003246342748b1080cf001c3bf87470106192433d84dd00c202546c4890d0b62019c48240958efe19ec3a387270106079c03e864901fa092400c8617012a216c1d8835906c600fc0bf8c3d092e123402e81450879025604181e7003235b441b80611692014c038867b0efe1d1c393848314be18842dd8c8112c9020e33d877f0e8e1c9c03e801901061bdc3588efb0505020e3bf867b0e8e1c9c030808309be01c4241807d28fe217c55080530032297c3f489c7138a2574624809502da16ea04ac01914be161428f85eb2b7901863bf809510b60eb43bf809510b652643a3867b0e4e01f48c386b10d6a400c37b80612a3502563a3877f0cf6230442f80710e4e01f400c8a5f0c42193c787864d0492043c123918d012a1bdc141409589061e7c26f87c90df21fa44e389cf176a25744bb809505b2277204ac0951ae628fa04ac0530d1617ac5dc84510b82097c08f866114b213f433b4083878a1b84069407d8e8e08d2038c00714cd01b625d8f050a1901a633e83cf0d69019610c964480bf0b3c00683b11e1235cc26883cf0d6a073c88a92ad05ea2e9a02dc7df0d121a1c08380e480b31ca407e872680af001ca7f4055800e55e2029c151003229a44028a6a80a309241d494348093202c2e24045992213042b1929d265a47449bc40338a5636bc16780332ad253ec083803f07520c740fd865721f2163a019c2cf034250fc18e400780a201645218049000e16746978bc100ae011402a8a68800f015c29f805f000e297c2f380591486203c02480510066298c04d805b015a076c53540338092014425480570a7e017c0038a5f0bce0164521880f008a29a4019841b00a616845328fcf00ca18845358d5f0ed62ffc3538a7280a7015c0228a690092106c198853f00be00cc029885d017d017e0288a2d009215144fd804900a2015c29f80d50952151403e86b900be091452f85191fc229643918a1480bf01a4024805100ae14fc06a84a900be297c34082df179210ec1cd85d080bf016452180510066015c024854500fa14fc06a806900da011453485190bce017c85e87690c4e1b74535406d94760af464940698092015c29f80d5008a29a402c853f1575017e2f3851900a20c8429f805914860af44fd86cb14b2285403c8b93217a253c2808b910366189431489b3126a1ea41bc82a280af296c02b8a63009214ac2cc8681161a40e421d81870622164202dc03314c9015e0198a6500be016c02b86b914b6012422480510952019400c8a5f0066166404a85fd14d20b9c785864480cb0cc405a85a11f9e35443ff405f80b60cc4024827514b5016e028805914862f0402b84490d72012402881da80af296c02b93df14b1015e02880570d72016c02c8a691ec6290c404803300921664a70801914be17ac5ba89df131e29646db933100be2984b43866d0a5647cc1ef8ec30ad639a43de9087137a10544dc405f8092287412a84671a75016e01980490b32014402c8a430bfa3b6400e8e3d03b62f0202bc049012a016c02ac1d70093012452d805514c629740248055000e297c0198a6514e2015c02a8a591bd64a540324057809201645218055000e297c407898700ae0af4019805f14d63c5c52d963514c6179c4f688d30cda389452e405f8092015402f806901e63942034c0591486012402a800714be203c4c38057057a298c4fd8a5b08f22984336880280bf0164521800714be203c028805f14c62984336855880bf296c0228a6910ba001c4df40558092296c024805f0066014402c804514d201b4199806914d6016c37881f317ee328c66d85d301ae015418d84150da213bc21f83a1046e3f2c52f8f17189e04f2034c04500d229a2036c05f009216b45fb804514d201644da805a80bf017c52f8019154a016a02fc04908f2012452d88d100921d9c534805f10ba29ac02485b5130e0164521880f0dde015c15e805113f6456408088030cd641c202fc0490dde37c402c8a4300a21d9c534915907aa29aa02bc0511459015619886f115c901260288a2d0066299402c8a4300be015c03893df0066014402490df00aa29ac433833b14be3c64068963480ab015c02490df00e200cc42e806d14d1012602c8a4300be015c9ef80490032297c0558e5114ba296428f880f22d22514530866d11a9012602f805700e24f7c019805100b2290c5358055101a03c452f860b0a5a195452c8049010503c602c8a4314d62034019862703b102ae02c8a430032297c42e8a69154217ac00090ba80e34f7c4b4801f00e1017e02b93df00be007c5318071866200cc02886f10a22329202fc96914c5015e02b805f1ec201960288059148628b4055823b14d1017e02b805100b2290c00e832114ba3fdc5318a2d142a0af40558a6900b6006452f81e110ba147c0888a610cda06dc3ee8fd91112340202bc05b0066) (ReplayFast.packedGroup 6 0x297a073c1f327ea0c6c3f089bd087650eca19859481c31ebc6a540818bc6297a030cf1d00c23a6c531406180c21ae419289fb016215c4550814700723c7418f8a6b009e296407385a514b6145c0408a610cda1fa48dc89c714be3c9452183ab1f0206ba027c7e9083e27146248fbf009e1dd43bb88b8810314fc60586f90ae219ec3518283038602044cc8e8d07fe101425a876920b659b48c78a5e81031be435181c3050619ec3ac80b1040605ec040905b033e03849d88141106502061fd80811cb5039e38280b90036052452e816315421fa44e289cf189225dc03384f50a12199c01f817301623684073817080cf006c382806708fe00ec20a8d65040106be16787491fba00fc1d58316821f07cc0808e671dfe44e471040f18b2a1384647844081a702d4197831881a319f433f9508817f58d4a8c8846815b2034421408980a62af40d7817e80db01b452195c301123a0408286a88113022403680bf148501b605695c30f0614cc19f80d30e9203444d180f1037e0a0c33d8e4300da416c0878f0511c503c600c95c30f06034c3a480d101e20a4c39584932c9607bc5e040f1ab861e0c069874901a2268c32386432a0603c4a73836881e7542418e40f1ab861e0c323864301a61d24a8180d10a6603cc34080170032570c3c180d30e9203444d186470c86540c05685332c962f0407893ff056208b40ec850c81e71d243f089a3067e1e0c017849326ba10e42f040d3867e02b4ae187830c8614cc00c80890e9a03cc343849b07ba230c39786df0516005c06983f9030a52e2069c0890e6201c4029833f01a61fa2079c533135226f40448e81205214cca8480f31a7e55a2044d5c30f06191c32195030032076c3f086870d02005c04441d988e6238a044d509030a22fc3e3828f063901b6ae1878313aa076401580ad0c86191c29995030e5250a4044967b0516440c2b4801700da1f220edc0ad2b861e0c394967b002e0a2c3e3801903090766740857e800f001c23b41d7800e40b20e9c007205d06fe0038c9a82b3001c0ac41b3800e098200bc007002d06860038af6833f001c2d54193800e0cf20c4c0071449061e0038868830b001c432417f800e2b020b6c00710d505460038a78828b001c2d8413d800e2a5a09bc0070b65047e0038a888223001c388410d800e2ad2081c0070e1103f6003871281af001c38540d5800e1c3a056c0ad00e1034658085c91e2902fe32386432b861e0c3a4950318ca035a056c0070b06162c20a95c30f06190c32385330ae202b406a80c9085a005c06882b1017e1d24a8193ff08c2115c14180f103de08b2078c7491cba4e349ca85c9106502fe00380132b8615c429986470c8610542c58583015a0354064842d01a20ac400b878301e202fc079c6890fc23a0438c9029108a05042f040f181aa10b422d40d1800e005c310801301e22f0407980fd0e623a0408195a501a1040e3f086890e36040ca4a884481fb001c00b801301e61e0c310950301fa1f84081824929f60dcc14780be82072f040299513250e28ac5098a4d1ef60c8c70189c503ba345207ec007002e004c5e080f300a615fc4eb90eb1a7e17249438a2b14262934a878845283e3dec191866d0576291c0df89c681e71e0c33d8dda81e31e0c3a495030e92035c009961881af061413b40d581aa10ec29982de81ab001c32180ab2b861e0c009801723de43644eb872f1bf60a2c43287cc81a34a1c5158a4d260a4d02056c0072b861e0c3218013015a1a1c24d843b085a4364397801705162194a5c40ad8b1614cc0688ee10159034e4e38bb5020629a2068c0072b861e0c3218e810afe1a04055801701a20d743958031051638c2068c0072b863a042bf8681002e1e0c00984930b9200c4b2582af017f21943e340ada7fa021c42240ab8d02483204dc90d2b8e09fc62d856a812b14ac770801906520b1c76d950929b255a418b82fd02ce51a2041c0d30dad004e00380610026299a030c74919c6217c92180610e92079c3bf801902860e5c135826503d24db43438c9d272901863a4885f03ce1dfca42882f236642fc42a84b726b9004e030801914be014c0098a6114d23a9404a82d90136298c33680ab14ba01f43f48bb905b6020c9a040ab8efe2c442758f0f06ea014478e8bba8137004c3bf88cb00323a94534801300a61dfc52f80ab0a3e026c52e40ab80323a94534805314be1fa431589c6812b018453080130efe00647528a69067e014c52f8095013736742754045808a4b7204acaa117721fa44e38bdf282236ec4f940838e7a3312009c06100a600645308a6914863a943f48013138e27141698a5b171628346c683e30a9616e434683e706fa293a009c79f00c2004c53180191d4a29a43f489c7176a286c53480191d4a014c52f89c7176a257472b8731022a120c340801914be0b1c10892b90a2a2a842dd401380323a945218a6914c2014c52f80950a2a147c293852505a6020c3f58bbb1a9e27341ba8f6306fe0df4163873d110a2cb466c8edb112622544fd94d9124e21b447b82fd06020ca40d48a1501da004c10640958cda290c00c8a5f106e025452d80830fd62eec6a789c7139a27141bf837d0e7a25744b08b2d141a224c1628347134221b42e183c3090a15ea041c66d0d72006452f831f010629643f48bb9138a0dd47b182c71892))) (q (q (ReplayFast.packedGroup 6 0x297a11bc61114bd04160828a5e8217042c52f42358b9a297a118c60b14bd08b62478a5e844f183c52f42218c8e297a10cc49914bd08563218a5e8427122c52f420d8936297a104c49314bd08169348a5e840714cc52f42018a5a297a0fac81300a639d20f4c81300a620720f3c81300a6356a01ac5f1006903b64038cc4800b001407641998e8e06620f2c7e30f7507861678ba683b7014c82b411f8826047a0bfc36502fd076637c820283872cbc2a940198032167a0dfc30f060d02a6a1280a8837b26f436140fb937a03ea0d7c3bb1469065e486882283130cac775417b805e0e220bcd3fd0a5105be343843682c719ec0de414f86520d3a0a6c683287504c61678ea0824f0ca4589411d8f0e3bc2087c6811d4502e638280b880470cbc01140ff8a5622b207cc3350791039e309909681a71d4c07c40ad8cfe11d2036c3cb22d9019e78e818880c3085402940119e3a0c7c516832513f6004453181f30fd227145c08c4900462974550806114d6006452f9167082a4912030c02314ba07cc030809f016250bc916857c80c307cc9fa831b059e0e840568a42804702d44088f3b01cd005e00d86f3021d00563f48d2d1106271c4e289cf0c0217fc5da8b8112ee3cc46c7913b031d0046516832513f63c743f489c7138a25745c08011002a005c0308a5d016a204479d8d3b01a616543f082cf1486008c7fb848300da297c16984790b75018600a806114b21fa44e28c49139a2cb48b48feb00ce297c3ba8e4081a728b419289fb1e3a4e2c06983a102c5019e00a8a2d00c229643f489c518922e044e68b2d064a107c7099169196e297c3e987d70a4600641438a6b174a35e200bc015002228b403087e9138a2e044e386b9064a27ec78e831f23de005c2768445241a008c1678e1b02de4e2a011ca431fee0004534802314d6217c4594023907e1da486c4017802a0044516806114b21fa44e28b81064a27ec78e831f002e29a46de8a6b0e92008c5218ff7015a39c441f83a1009e1da452e87270fc23eca011c7e9138a2e043a489cf12ee312419f91d50046198433184f900ce297caa18b01155a1a42033cd8717561ddc0a6891680471794aa18a5f22d2264423c4017802a004451687e9138a2e044e38325102600040298a43002629ac13685e51d4a5284aa14015945a01843f489cd165a271c5da8b8b0d720c944fd8f1d063e18845508fd1016a204479d8a5b0b2a10548f780e1002a014c5348bb92c660b84167854b06321f5c6e4401580c21ae43108a2d15420c944fd80b51e3a204479d859523de105400887e9139a2cb46de8a6b0c4e297c3a480170bc6176c580860f05663de43e48769274613bc60a810b241a113c5304011945a018452c87e9139e25dc4e689351366271c35c832513f63c740ff8a650a02019c05a88111e7600443108fd10b2a296c20a91ef1b26113422983e9002a2234447889112c6233c0708669029e05e45118023179a1d12070c5e508f202fe2ed8a5e802328b419289fb00c229645328067016a14043f489cf12ee273449a86b91e3a0c7c61b8d2702e6179405f841523de114c0088d1d01be166c2c18e5f08f2177c52f40bf945a018452c8a650fd2273c4bb8c371e3a07fc19289cd136624d4693812701c2053403389c517021ae44fd8d3b02c611e40698a5f059e006405f40e18a0205e446688cf1122005420e845517e2129c3b7826680cf1fa44e78977138a31244e68b2d14ba2a847098feb1ffe30dc3b7876d02962fc2030c6b9145a0c944fd8f1d063e052400d8a5d1542018400b87050dfe297c5328a610a3e1fa44e389c5139e260c5c58c4912ee4e942bc809f00ce16940cb8c751caa0baa033ca5b08f2140a030cf1d145a0c944fd8149063e05ec0ee81ef00c2027c058803f1542297435c80670fd227344e28b2d189203848a58fb880c305ec0ee8a2d1e3a0c944fd81491542297400d831f00c200ec10085a514b603fc3f489cd165a0384535801914be11e457340ff80c228b478e817b03d6142419289fb0292297400d8aa10fd20c7c01d82010b4a296c28b89c7138a2e2c6248207082a11ec1ef8cff0a9a179423c806b14be037c0be8131042501860bd8f1d03de00fc0f581dd145a0c944fd81491542297435c831f00c229943f489cd138a2cb45c080ff023a0384535801914be0c5c28f82bb059e290c7738ff70781038653286b91f32038208ec3a126620eac05fc0bf14d503fe51687e9138e2a8452e805301fe352c9988a6a80c33c740bd81eb145a0c944fd8149154229740308a690fd2271c00080ff0756290a07fca6900a62ed44ae800114860b3c07f8a5f1d4a147c08e417b945a3c7419289fb02922a8452e831f02f602e40d7831b074206fc998803f14d601841d5805314d20fc452141bf863e3c74516832513f606bc0bd801b1dfe08bc0a48aa114ba00ec28482010b4a06fc0e187e914b6145c4e389c5171631242ba841508f60f7c1fd840519fe15344de803108f201ac4228a5e837f28b419289fb063e3c740d7801b045e3bfc93641af82f602e40a486b9013e02c401f80678a1225545508a5d1fe6019c2d28a5a82f7006c77f823102922a8452e941d22721fa401e8903138a027c6248ff30afa296c20a85a5198d05be0b784ed007d058e78e81ef016a204479d85951e1e570c3f48a6b0c36) (ReplayFast.packedGroup 6 0x256808883323220f2c6d48095110108b641987490453061c52541c3858e20c441981c30a5609e411441c39066070c4188d1f06ca06f20e1cb21038506f60a281bc845314ac1b2856c83ef02440fb4213858e02a400440398e5e173c136400980720022019c2c70b2e3b6ca6c88e32a1210c401995690562163a0eac8331eca464404981d6839742fc1c689f70ec610242a18acb0ad906f60eb8569079e46420cec209048d020e08a878f0105066e76d94d90601025696e809128ce0b240ce85630502493407e8f9503a9002e18f82c700e2072c309819b019a0dbc00581bd06d63322005c31f00e2066c06682c700163b6c896400b80e2066c066800b075a0252081c2c7038208a2005c19b0396084c00580e7003e0c7c03880cd06de184c01682c706ce1f94362836902061d7c91e822d1ac615b41fe9509225a55a4ab78112851f4e8c9ca422d858e0be4114828f2b8e0f6c26387bf0f862a9a081c1cb0c260c7c038819b019a0dbc109800b058e1f94362836701ce061c416938105f21a04081421380e2066c06681cb0c2600b41c68c2705c620c2005c31f00e2066c06682c70396184c1b781bd062a100c2b2802d030200bc1b983a104260c6c5bd8f8103d6571c0058b5f07ba061c15b846308ca2a9c418400b805a08b4244800b04ce05c401f4213805a027c97c822f048e084c5bb825886e72a845218c8514d508be550822f14b90c56309814506d60f920dec373028a15a20cdc1cb0c260b1c18f8ddd0122347c0cd836f038215b41fe94932ad2385406f8217037908be4aa8f2083ef100c557419b839607dc6ee82c701220c7c4e5819b0fca072c0fb82c7063e3774017924d123200b410093c506320c5404f83a116c629ac9988ae92189040e00f810306fa08bc0f7918a839701c4163831f217e347c17e82fb012600c40e580cc86fb007c081823286f30b1c1b787e486e70bf42b68403217d0dbe295890d069a0dae0f58a0a86d308c429582c7063e4cb400f8367071a42fc1b4856d1ac636a41fe9509017e0c640f7821486d30b1c5e38247045208b4ae34367858e0c7c17e883110660d9604982e397ce061a114c1eb04520b8a147c2c70ac20ff41f2912d03d608a618c822902d60a3c1db4363990a290a1aec7e900e10d66336876d16e50d5e0fc8a0a86a3202c3138be8869f193c7878db70b2e583c0c5950304a10d1e1fc869a868b086405f43418fc21a243438d8a867b0824396433ba01a1d7219cc105066e3be412a4337841a1a1c393433384123522198c2490f2e1ca2196c77318690c46340879106210c96393820900610c8e41f8d030cc10c8628c87e90bce32ca12bc50106961fa43d5877315b2271c30085ff176a21cc12b881a806f18cc318883b107a1ea4b118bc3006e0482189c209017d0a963b587e916fe321c6a589cd0a36145c28e84d90c662cb4152431184321c9a187c10504c105de3118176853f387c14f430b86562632183c1430dc240144cc8c6e800f26f4003928885ff26f4a848eed1e1e165217bc52b0d6a36bc0e68e0d10662f1c2b642f3865626940c442f1a75a20bc11393b085cf19fc6fc42e18cfa100435742df8a563f1a16dc2552ad10b4e12a8260859b080c4e4411b8c4e046a15cc38d1c9a2f4c6eb82fd06020ca448c42158442085401f42b383f23cec0fd83131c0a074a158c1690225091e05f95b704c109062d28be2833b0e34164928482cf0cac16389c7138a2e2c6248cef0af201ac04f94ed0632037c10b8bbe81770aac0098731145a02ec01c8166807b01bc86940398766506401c803d058e24943cb9503048e1f9434395091cda0c741498e4d0e5609b401684b7022620cc17b95688177004c1558a2d0176059e0b68de081771cc4004cf0f058e24946f080090a563b6c4d494d92a1255a42e5859502ce4cc41d6884d09ce044c015900a80133784163892504821e541e6884d22ba134405e831706522efc0fe8469001a1a240ce872d04da00b40c080090175090678782c710b62c4499882b10fbe431479d8727230e090424680312aea592a158c85b26622c4416389a90fca1a1ca8485950b1e10c427381371bee402c0c490f71a2502ce9988799284a02ca157ca0b00c60c62063c6850d060b1c195949327ea031a155ca2d0e621e3c3408013043a35841d6805917a605b210ec6810f1e1ca408a8013058e24940da816d0fca02a41ec82ab2662087413685f72b750aae340878f0e52045416384e9283612342e7935b2c960a840158f72814f133428f8427125224b449c88bd014e41ec7b785bc854f10d46728ef4854b1094494892d10e2078c43f423d924a36dc07385972662094442d87571e1e583c11e826d0d0e1ca2151c501186e16dc334429d90be22cc6de429b8d5e1ad437f897885334c6c01f40c78cf2031a0dfc6eb058e0a4418c8315037e19e43418e9b11390a4634281f9182d0a3695482990c950a2e7fb883480bf19ec02f412182420aaa143c2bf1f6d06663708198819718b40654281805e250a08fc053023d01663248058838727dc0e141bf861606fa0bcc67d02f109fe0158ec684ef16d432b400b8b6a002a004c5b50011045e2da811684eb16d429e426d8b6a1272089c5b50225099e2da865084c3178452f42598bba297a12ad4fb14bd094e8148a5e848b182452f423b8c1a)) (q (ReplayFast.packedGroup 6 0x2e0469481d5030e021401c874910664ec41c884030a160604050856c8007000c1e18d74810b169412085692762023c04d4049846234a40c387491066072c9d8403b801600ec53580710402202c4868011278a1fb44e28b811892494c735876914b2105420f8ce714c500ee53580710076202c04280490016204c0088627145a29845218a5906ba0af402589c7138a273c1a8898317d62e044bb87691f8602fc08c869314c61e7c35689630cda4e643a18cea817f07cc05f403b80e2002c0088049010a1fb44e28b81046200ec310821514863fdc1b18bc117d20e840f78769055a02fc08c8749106605f41cb40bf8d02053481c408594d601c469481870e92021440580490ae2002c00880bf0b36036c69487eb17d227143b48b810c92210c22e83a1105214ea06dc59b233d02fe00580111a52061c3a4808510160cfc02487ed138e27144e78beb12ba2e044bb80bf1b1e210c41f94a107421da42a38375276220a424f81712696010404e831d062e064c10f821b06461f242f684f50976199c2b68a61227601ac516917505da06e443e8893118e227c07b84d703e102fe31380858092002c118803b044208541188d290492061c147874904124eca01dc03b04b202fc2cd903b1b52075a024ca6b00e206cc3a48049101604340058011145a1fb44e389c5139e2fac5c08c4912ee494c5d58a5914c20a2441e8fc3010a1ab417282e906ea04a441985e51c1a3d14099824f15e9021615d87db11320af458695be809308c408681b30016490c3a488331c1205f41cb8de504ca09bc024856d0aca091c0a2820d01b60374042868915fa1ecc1199618821b04e45358e0d0462202c0ea8151027a147c1678b0d1cfa04341d08c5083ab08c44058e0d071e002c0088b9d24a62eac3b483a10a7504e60d9800b0e9220cc9d8839100e2072c13380110fda2714624813914fa2a6c8b49651157104e600887ed138a2e040e5880b1756494c1d0876929be05c49a581390ad215b40a28da90976450438e824906c2110cab484f3053104e6a6f8085027105c634384910e4d04e60a281392076499c843856502e236a425d91410e3a092422194c48397082413081c38672042c9d141b3801629ac0c381b3038608c470686151fb20994038880b00222e749298bab0ed220f49b686810231070e0d9818714d6002c7ec882d1c1209cc574817d027e04d4405856d1b5210348f8892f001a0f2c0388a6b00221fb45f489c50ed22e048a081191e5209320d9c1871a51005e1978016833b18dc40594a082fb04fc09a856d1b520982050c83307224ec481d8561210e1aa46e0848d007e0eac0b840499b5247c4396403b840236e405f4039901600e42b4941f121a18dca504039a07600e409f838f254e094201ccf65133a00ac128400b801601c401c90bf07260e5430981cb0076024496e8049124a1fc44e389c5130631241638ddd065606a4050809f22964f145488d730ada19ac72540a1862e0c641da924d02fa085c06f4049807242fc309807100764b740fb80c103960e4c1c6800b14d6290c7fb8a5d14b21fc44e28b8115423034738804f07420b1c6ee832b14c6509c927403b807242fc02489250142039c01d40a180720124a338925217e184c0e5849f071a01c4005853f14c227ec5218ff714ba2a8453287ed0a3e27344e289cf141a2cb4624897722ce452c31c8755043a298c3368b5d22d210840bb8737014902561948378809300e485f861303960e34038800b012a039c0ce8a6114d627ec5218ff714ba2a843f6937b074a0e8c28f89c7138a28345ea895d18922b6c8b3914b0142028c82583c311920d24024419d807242fc04a84030c260e34100819d0ad9025601c8095036600ee29582c7072a0e344d48edb29b21f94a84803b2ad106ce04a8229058e00e485f8393071a14ac3f2875f0c2608243448edb017e54241108215051e548cae64095807242fc309838d00e2002c0a283e5030602543f689c51702312452c8a6b13f6290c7fb8a5d15422eac1d1851f22962f5420c80a2812b184c100819d0ad100e668f8a4b012a00e4706861307a22cbc41282c719162c3400e81c328ce084c3f280d70336098c11681d50366157423f41d5a416139c0ea422d8a1e12cc0eac7950e55070e005807100720b1c1e88e0d0fd627145c089c712ba292c4128f010c2a08c42f2809500662974535851f101618dc92985bb0ed2120c3958263033500e603888331eca40443988755012608b4163830105fa3b6c0d48329123209c401c8a632682298201cc689124a1e3c01c41bd84da1cba089c5cf192d02ae28f880b175618dc1d0922f0b7d026e04d81871061026e5f38832812b347c05580951c1a1d5c7808b2f058e084c76d8145013502ae68f8a4b012a061c70687571e020f4430a8231037a070c163830105423b6c13195092ad2075401dc2b10226165401d80aa83ab0b1c3d1813109ee0a3a0e1ce0d0eae2cbc1e88613028a15ac8f88da92b1e3fd490d41bd812a38343ab8f0107a2161a04acf65202220cc049809503aa06f43438d9a812b070c492901110661d243988a4b00e2002c96e87f1138a312404a81a1121a134c1a68195035203f42d7935904f1025680888330e6201c400581c325ba1fc44e38983138a312449283df012a09e497a8a6284f329cc54891691551) (ReplayFast.packedGroup 6 0x38045a1400b9d92002c11b81ba815f46cc11b822726ad02969d682f1046e0aa2051c02b112d028628c85f3274d026e3768098811f2e0c54a40858d021bcc0f98101182d020e574800b005e592a03ecadb113e225471983ef25e9012625784b119fd010e1c684a4804f312428b84191fe612b45068042803b509c600816b0445002e5748324800701c400e800b0022000c4928a2d00fa101c0e38a630fd6271c4e68beb12ba2cb43a789470cf62b0c4728bcb0536120c50a87290ed20f343cb884d1c3a2efc013804914ba2a84521851f12a63fdc042407d8016000c4928011003a29643f689c51892020c5319169278a297403e874f0cf630f44de840105c20bdc088407d8eb201f2041c00b000600743a780750cf61e3c39481150106419c373924512f2153c4de86c880fb14ac42f8ce11aee27d4706861304de09ac286854f0f9611043c68f0f007e377c8a64049859e4eaa01dd2a724ce001a001c00b002200745168a6b0076290c15e804b009229640018407114a3a3ca414049801628b4535803b1486012c7fb8011003a1fb44e28b8118920124313883f0ed2159c5318f9922d21d6437c93c500b70b849af40498076290c535800b145a00443f689c717d6012c15e801d046201243ac86f910660dd417281a90d45012600e8187128d00ee00e8765030e1d64535800b00221fa44e28b8100760d445d587690742537c2a3867b27621024317403b84020122015c2bf0a61009e29589a90b2e08f40c592d1079900760388a610056002c0088027003a28b4492853f1486298c7fb82bd0cda1fac03e89c7139a273c14e898317d624247778961165a25dc5329399011e2964151803b06b2026c0f1828702ea016a04dc2bd1f8a03bc4778c4b112d023e29589a90b2e023c11e842d0f2e057a047c52b124a039c2cb8db7011e09b41288757069e583c2c79327007d023e6db892501ce09b42cb852b0d121f940d181e50e5e105469c402b94c200743c7800b0022009c516892500ea1fb44e389c517d625746248a4314ba2a847fb82bd0a3e00ac8b38d3112c2243420a866f161a220446e8483142a02162e285bb1f6217a4077407b882a07cc92240758a5600e60549425016626f442d843b05ad00ae00689bd0d0a24948b3914b082a027c0678074804f00ac013890d0a561f8c00e8039049600349d4800b075a243c57d9615079a1e549d88aff02ca111c20191d5063a0c5c25981eb0326035c7c4407583f238b2015c071004e2434125852b003a4ea43ef800b124a00449e287eb138e27344e28983165a31248b38415005609e452c8cc114c500e63c7890e805749143c781ed01fa1b5a013c01d004e00e407385971b6e4ec459b88b504a200ac3ab807a807300740138d29116a00e403a859b18c602140478c2b0796193439d408f8b3602bc2c6818b15a502162cd8d2918c622d416f81971d863834414816f166e01ea03ac01d004e002c1d68daf059e22d404e8edb1f020c740c981ef05fe3c3c38f8b1080b7149c33688a321a23f1403a917480730b3c054402780e22974530801d2ca2002c00887ed138e00e43e8808f145a016c49289c51892452c04f851f0aea273c4bb89cd165a26cc4c182cf075a0c740d389a9062e07f40ff832f14c62d749d2842113f618e401381768073023c005801d145a00e4008805b124a1fb44e28c492296027c28f8575139a2cb44e3895d2ca2026c5548b5d08420b3c1d687e5063a26a40428e7d0cd6077409789610d82281415f876f0145026e00e9651001600443f689c7011e28b401c805b124a2714624914b013e147c2ba89cf12ee112429f8d31059e0eb418e89a91db607740208a6316ba10840528b6d10e221b409285ed1c65023e00e93a914c9016e00e8621059e0eb458887e500b60f3201cc03900e100ee39a8cd0807300744928a5d14b22a84685965114c50076535803b0892002c00e80710007080440588ab121a1f8c00893c500061fb45e089c5170231244218f21074207ac8b0401d80e200e401d800b0022026c0478627145a29845ce8a43057a202c2cb883f0ed200745318f990cda1ab45cd401d96d635bc21a903f287202f46738cbf04ee542400e8ed4811f00ec04d85970016004401c82310ad201ac04787d50fce20343a48a2b10660dd4062408f814200ec04d800b00222e7410a862104622dbc1fc85970ad2210c1d088e305d6023c4d4858b28b6001a050c03b013608c42cb8569001609647e7903a8137002c0088039007611243f689c7138a2e04624809b101628b45d5925314c20a245218a5d057a0e948b3851f20be2584451866d12560f1a04dc0390f5a002c00887ed138e2fac01c89c5170208c45508a2d0076210c530808f14c60464336874910660dd46118a4314ba0af479b828b1bb2148429181b110e1023e58689bd009b08341a3403994d600e4455890d040214543ef880b1a525284125818713d61d244ae91d52182120ca1f85c501d65852001c201101624340c1851500224f143f689c7138a25745c08c4917aa363c421883f18da39ac7908adb1146000c438892b009a109c35d8960807329ac01c8070810b34a42f28e0d105216fc12180eb06e100e60058011173a0124313803b011e039c9d885971016002c5d5883f07421da429d80850071023e024800b002200ec13387ed138a)))) (q (q (q (ReplayFast.packedGroup 6 0x24943f689c7138a273c5c5895d189225dc3c784790d962c5c52c8043004d00e641b851500722d2202eceef2286258201ec5e709f61524311916721da23ec04f83f2803301cc2d482e8801301c400289250006002416380130e9e19ec5a98c3d042609d40d3803d0082445400c8163022201743558405217e125202ec2c7187a19ec5718d4307b209340318729109a0c7200cc38d00320782020d10b039e01a402e403d84260b1c3c7821d022a2c441c684e91d0e194a013caa114ba3c84331814b0bce15242a5862322ce452c9858e0111f6112c0534009804e0b1c0028925007a018428c87e9138e2e2c2a5806b008237840548009104e20943ab8ae905fa0c043b08329249a09c48ae811702a901060308005124a146401e87e9138e2e2c2a589cf12ee2714624895d004e069c0208083101e2a8452e822f0cc6422c7008bec810714644e38b8b0a96273c4bb89c5189229243118c731c0205cc0b389f88083009c0028041036901860018a5a808300140d38027058e2494001878f0d02084410e8275104e1d5c574824d0e5e0f6403180871802374201ec003000a11e44924027858e0014001838d075a006415c400b8bce009a002c07114d60014005879f0006296c23c87e9004f189c28c880b138e27144e78133171625745c0930f12ee027c2a485bb1b1e42541de8b56800b002c0018005017e009cb0c803d008202fc33d87490df20b9c82d86a30d5e08145cb8ff5039a0fec0ec8219046e094c41980bd0cb203ec3294041840630f201ec0bf0cf61d244de8337041a1e0c3968ff521de1a8c3d98b66805f1df423540278cf61d245a981630dee3b7c104951b2c96350c059400580e2002c00180bf14b629ac5308a43101a030c53187e9138a2e04738881f000a004451682bd01490016001800b017e290c0618a630cda1fa44e68b2d14d620344e28b811832273c4bb89c714b61d243cf82c7000a0c7c01783a1007a20fc013876914ba0cdc03e912d019900f61d0883d266500be002831f058e02bc00580bf1486030c53187e9138a2e044e68b2d14d620343a4884119061da43108aa100c201f411b822710523a640664005858e002c05f8a4314d6000c0618a630fd227145c08e71103e19b44e68b2d101a3064451892b15b6273c4bb89c71716296c3a4879f00820e84041883f004e1da452e8337040601f477089fb2a1254d418b831d0652077450a8c13000a105480f8595007a00ba041c3a1058e2a8441e80c480830b1c001800b017e290c0618a630cda1fa44e68b2d14d620344e28b81183239c452d87491082320c3b4862115420cdc030820300fa179411b82271dc200c4a8480410b2a163c0788415026e380c8ab81dd0f922e641348a1502b60f9c7e4402f8e92592c104802f017e020c0d282932729020eb258209005e00b416383370106069434480f31ce503165b6820303ba3b843f2831d0d0e5422030d64b005a01843ef808281871d243be86811d361c9c5e08209042208d4b2540bf8e92070c05f82270412072c8ea8204817f1aa416793b1133a0db41b882050756090c01f8031043208dc18740bd80c20964059c2370061029633687ed138a2e044e3929f12fe44346434005800a06b4909409f8bf23c8a01ec5e5046e089c2a4854b0062093c01e407d840601f41468214804f2e046c78c491716145c6369049040e258479f8adb122e0b1416180271af23ed445480c30ccd01f695480b503ba33342ca400b801601c2030c2270625010e21a8ce71de9002e0c38a6b0006002c3a78b5316ce20b4008814300861da45168351014a290c1cb804b04de262a021c74f105a2d9c0a1867b0e521c9c1328e188017002c0c38a6b0006204c52d8a6514c23e6453187e92372271c4e689c5015e260c5f58b2d170200445168c1100862fa4b1a88470fa6383c142952f036206dc8944043870a1fa44e38983274a27345968c11138a2e044d98beb171619b4318863300861f4c4068e0f279a06c403e8ee304f6196a021c6330c6221041528285057a245a005c18714d6000c340800b16a6242c37286e71782010c3b48d87014a290a021c74f0e521c9c4bc951b11c9002e340818714d6000c4098a5b14c21fa44e389cd138a260c5c58beb126a2e040218d87015e0044516809f001620fc406825d1c1e29640db8b611429002e535800314b6299453080431b0e204c0c380af002228b404f82030d02188431880611486002c18687930f2221640e940618fd227145c0903500c1027e3f489c518922e044e68935138e2fac5c589831542297441f88472092203412e8e0f0742027c52c81b714622852021c00314b6299453087e9138a2e04340818714d61da43b887730166010c00880611486002c40585e704fa2eaa030ca2d14b61fa44e28b81138e2fac4068e7100960af4781897f00463d040dc9282808702cc5328a6b0ee2000c52d8a610fd227145c089c712ba061c8d98061008602bc2f28a430c4e14645d5908b0b76363479b8a0d01ea0ef443840b394ca29ac3b987710ed2000c52d8a610fd2273c4bb89c518922e044e68885138e2fac5c589830d021ae40c388131542297428b82072342105482a86d703ba07cc07e8a15089202cc0089159145a40940db8e0f041631b47cd40b38a2e1fa44e78977138a31245c091b300c202bc2f28c6d0642) (ReplayFast.packedGroup 6 0x19b44e68b2d0bd6035c72b8f4d2bfe20740768375152a0b3c2758769079a120492b402b802600660018015003257945354019802a298c00c8a6b145a000c53480530fd627145c089cd165a19b460c89cf12ee271c5da89830f3e012ca8f8051014e44ec01586330cce2974052901c8057014429f852b005501463f589c7176a07d2015c05300061fac4e38bb50cda260c025951f005224fc44d88f3112e22c44e28b81139a2cb40538893000202a460c895d17d618cc5f4884314861da41d0815304725284167802b00f6031450a80a100a20db48588109008500ae02980030002290c1678961012e00ac05083b91cc631aa06bc0530e7a17fc6a740c580a614942f584870b8101ee3ed815d00f63dda061c2450e96072a04bc0530bd6025a03dc1b70b8e2dc458383bf10d901d610a80618432020202ccb9f00a6276a025c0530e7e206c12d8696807b01848a7401594c20054492803d0fd6271c5da8f4d002a006402587eb138a312403a8003124a2a6403d91668097000c01e87eb138e260c4e28c49002a28b449280190a7e289c340878f009605fc7f887d72886000c4e78977138a31243cf86b91532188c8b383a7094e10540d786d7089203f2025c003145a54fc4928731022a120ca21800300a625744c18a990a3e188c8b38d310b7617142f6907b1c664394a98886c807b014c01e8015145a24943f589c7176a00040098a510bd6395c5dd87310d021e3c1ba8059163900f6001801500262af200aca6b018a28b400c80d7013e00540ff804b00a61fac4e389cd138a2ed400089b317023cc40fa8a4d21e600f4539850101b6030c6a78cd70bfe21ca06dc0532481012e0298a2d018a027c00a81ff0e661fac4e389cd138a2ed44d98b810096095c52c404b80a61ccc40d83831e621a040ff86f32cea226c47c8121147a1e9200ac053013e035c0628a2d0032012c3f589c7139a27144e78bb513662e044bb8f31002a287c52681f521e600f453985010946030c6e585ff01b62bd2061c7310e72037201ec0530fd627145c089c7176a00f49a580c31b1e210ca5083a104aa0db41ba8bbb103617fc39880dd95ea051c06440c38c4235bca5d401580a628b4062809f0fd6271c5da8f311306012c06b80190a7e1cccb3a881b0706225c44a892301ba030c12b834b097e0cb4319801481bb1fac4e38983176a59d400c82010a7e112401e8e231a4a4c1206dc5010c66562206bc0c5145a027c02987eb138e2ed465d8f3100a61fac4e78977138a2e044e380cf112a17ac313835128220cb43d08664819f014c39c85f51a9d031653580c514c903261888f58817f02fc3e240c59d362984532800300a628b435c8185013e02643f58d4f138e27344e289cf1d1617fc3008beb110a2e044bb8381142a224c0db903121d22684872852f160e063a04cc7310d021df4394872703221bac26f89510131030e58f8e22817f137c39340bd80a631245c0851f0c6e463c5ea8c6d1b1e32b2059c0530bd6353a00cc01900e10176029851900b9009649d84fe8033296c5308011013e009400c800300a628fc51d85fb15b102beb2882051c9e092c089943e814f014c1f0402580e2296c0088a61004a029c04f80198fda271c5c58beb176a0062053c00300a6004c51f8a41145e17ec3f692a307da46144e389cd138a273c099873f0e7a2eec3eb851d0a362e2c5968b8112ee484c2a88f45025226ec8bc8a391d362842012c01114b629843f689c717d62ed45c580250032027e0018a68803345ac053801900a6027a053c7ed138e1f643ed80a680331f5c338866f0b720062012c003002628fc52092a30fda014c0018a3f0bf6004c52089cf12ee27145c08f45138e2ed440e89cd165a2e2c51b873f02661e7c0658a33019228e405489bb113e3ea401240a980a61ddcb2c40a780a6260c5c58bb512fe25846ac92350582434c8d7854c814b014c3208c8302ae384a051c053070621e45dd40a1820a3a040e1409f8fde271c4bf80530fd2271c5da8d5913062fbca8a88931fce321c16090d3158e481a041c0830fd1023e02987ed138a31245c08c6d05a1021e1888337087e26f467382051619020e61089c680a7000c0294073840640da033c80b24a501961468bbf255100de28080368087080c10a804280c318e448b404d841a0202021c34504b2042c01f403d8402013201cc57700cd009e54a8637150e023c9bd89e5110e0a2426d81571959002628c8e84800b12d4136400380e200e401e8009000a28b40088027124a000c3f689c7139a27145c58beb12ba26cc5968a5b08f2298c532851927de3d242a483df0e9e19ec47286af0352010c172837500c2290c571880f05160ddc2418eef0cea01cc2f78871183618a42074043804e19ec3a78005001228b4492800305761f6415e8c3d14860eb41988065008609d475e4061859e0eb40328e4f1d79010e79d84f1121e00fc3b48cc322b900f601380050cf200f40218d76807b1ae400480050022009c34589250fda271c4e289cf171631244bb80610a32510c532803d14b9010e6708759060d009e03880090022001451689250006204c01387ed138e27144c18b8b17d6018428c80a108f229845318f3f1616152401c866d216e2bb41f38a650516374c05189128073004c002402794c201840018005001200e435c8011145a)) (q (ReplayFast.packedGroup 6 0x249406884070fda271c5da8e57058e1cc431e8c3c8077027c000809b014e034402c81110fd6271c5da808b17b6108c398867b01a64d9c35784b500750166068801501ba1fac4e38bb512ba00042118731106e0b1c195817900b22d2400089250bd62dd4550837501de2d4417d40dd8002101c04885a5068615bc486863d232e0b2a06dc083150d034604d8015124a03163f589c7176a028a053c0010136005449283350fd6271c5c58bb50146073c594818d08461cc435a83df17c2296a051c5eb0285026e00980148117000419582c71bba347c04881c902ce4764486805d8ada1004a49405ba8f6000202cc00106561762014c0b31249005604f8a6b00521fac5ef8014805329ac5318029007201643f589c517023a4c61c876b0249016653580eb00b600a402c80010fda271c4e28bb51702108c09287310ed219ec61d87290e4e0644a3f86f709bd016e535802901d601643f689c5170205fa02cc0290073080c01c4053839e0442025c001040605e401b403baa36236420540158006005201cc67b006f35cc0004029813e29ac5308a630fd627145c0866d139a2cb44e38983176a012c01440358006448c1d7911e8053029c52140258016027a00ac5eb0235004600080651bb9002e5318a61148629ac3f489c7139a27145da8b2d17024ca4053400385b200060388a2d013e00dc008800b014629943f589c7176a04240128a5b011621f44638029127e000452189c5170225745c5801508f2448c28c8375000629746778ba1006a045a001c003059e510c8808a6a802b009452d892514d6089400887eb138e000452182cf002a0b34001402580221fac4e38001004a290a01bc011057a290c0128a5b0fb600dc16e8d2100220af4521802514b61fac4e38bb5006e205c08c40378bf6056a012c7eb138a2e0400a8003006e026c5359651278a0674486400380e2000c5168011002a2494005809f14c629943f580cf138e2ed4000810900a6290c44b802514ba00dc52d84792246342416e805c806f0b3c1d689251db64a4c486890f1c9e58543ca814b026a09b406240258006002c0738de0800701c4001805b14d600dc01c809f03fe00443f689c701ba0cfc5318a2d004a036a01cca6b013e00443f689c701ba0cfc5318a2d0022036c3f689c7176a04240fa8038806f027c02d8a6b006e002c00880150076044429580f700b204bc31380d080772eb407f8141007500de51680110fda27145c081ff14d60dec07b8eb300221fb44e38bb503ea036c084803714c5016e02d800381ea002c0018a6a81eb00443f689c5170229ac52e800b1f32373202dc01114d603d404f80b500221fac4e3805b059e1fac4e28b81139a2cb407b8a6306a23acc09782030742188418e8c430b2903de0058f9881eb3f44310800b1f3204ba06dc00b14c900d60b984870c6a00d206bc8a701ae1da4310812e81af10d43728ce505de0a7a03fc6e5054d00e601b80f6804b00e43b58e9500721fac3b580f7138e27344e2812f176a26cc5968b810c6618c408481f500fe009448b40378fda27145c08115139a2cb44d9876b02ae01fc74a8633006e225448b8929050a13fa062c27f00610096014810d050a24b4012405d8be23d2402e40038272000a052c139018a036c06b804f814a013a005c0710022002a079c1eb0455029e5da8fa91ce2029a005c013001503961d591728137080476740798196297202dcbb52c7228b42fd805a809b17ac4e78977138a2e0431380f502b204cc07d8cac801701c4535804d01ca296c04f87ed01361a2c9518a2d138e2ed42fd81e906ea097c5e680cb14ba273c4bb89c717161e7c00586770142080c25584af133a19842a8862100d601e404089fb041a4d2c61f40e58fda271c06ecbb5145a016c04f85fb2c71016e06e8001148d01360388a6b00b62f0404d8a430fda27145c080eb009a2434455814481a30b3c2958daf1b4e19f4068800705b5013632f876901ea03cc31086270742028402680e48307271c5da80ed1cad060611d803082fb14ac949405b94d605f43f689c5170203ac04d805b02ff04943b4865e82fb027c04d86f90a56016402dc2cf02f901667b180590e62016a0bec6f90e8e30f4173890c82a31cc462c40bfa5c236c459b818b02a1026e00a807081131df434091710e4e02fc26f809a80a7014c65d4003800602220bbc0531905015e001805680ab000c02a413380a604ca06cc05301b105d60298d4e82e7014c77b417180a6560a0b6c05318d9059e001937882cb014c5dc416380a61a520afc0032bc9057600181da82b7014c5dd415980a6363a0abc0531a9505560018eb682a7000c59f408b80a6022a08fc003023d054600181588297000c11f4147800633520a2c0532941050e0299680827b000ca554139800652f209bc0032c8504be0298be88253014c9d041258006337a090c00329590466029949e822f014c884411580a643ca086c053178504260298f308203014c34640fb80a63d1207bc053170903d6029883e81e7014c42040ef80a616ea075c0030309039e001816c81bb000c54540db80062ada06bc00314f503160018a98812f000c30f407b80060e72028c053103100ae029881a80331cfc1f5401594c2000c00a8019124a00ac55b85eb03ce004c559402b800629a4015801900a624943f589c7176a) (ReplayFast.packedGroup 6 0x94000800b1a3e0dd48e881f7008f17940b2401d8016005c00e8204806b000404882010b4a3b942b5823b048a0fe40189537038a09540bd401b813e006c3cf80c1003e000468f8375005317ac0b240258182007e0418a5a8037006c04f401d8002028400e401b8002006c005801f0fd2271c4e68b8b165a00945588e9b0baa01f416a40258016005c1028023800207049084017801602843548016803f00041a68d1f0186474200ec24b133a1a248e8874b0679006e00083d70e0a006c0a480b9024e081452d800301821fa44e38b8b176a005c54d8ab102aa2d240ae81710e7e040467785b9112e011c9004017802e000400580a117b20e841d58177007e188403040178002002c1ba91d102ca1d2c2f281ca802b2e2c5da80348017000400a831f001603341638017039e442c63d813d027e01ec13580f3008230f2005c001002a007418f800b002e249404f8a5b0be20b1c0b2801f06ea07440e488fd0db223d200ec001003a005c682808a803f000400589250be2005418f81650fd20dd44e383031716156a00ec001002e005418f81cf031a03e459482c718f604f409086b5081601a461e40178016249400b87e9138e2ed4051809e802f004c005c015063e016400580cd14d6027c00b8a6514b60074521801f00020b1c04d401f94ba145c3f489c7138a2ed45c08c4902c605b41aa401d802e296c02c8a65013e29ac531801d14ba1fa40ab89c7138a190431f8bb517020d54521401d801601cc04f40178002005400580cd063e02446ee8d1f04de059c03d813b002e03748df8021121a017200bc001002a002c0668091058e027c02c831f1396007407e8016803b000400a800b019a347c6ee826f00f604ec0b38091058e027c18f85a51aa615bc238801785220252005c001002a0c7c00582c7003a005c8858c7b024204fc8eb801f0816083a00fc001002e19ec0a7401d80020054005831f002e073c885835318f604f42a78093003e571c593807a802f00040058059008a07cca138c01010a30b468d816b00524d1421f812a801701640058023002e0072005c001001600940e7910b01f231ec0bc813d00d6048435a83df2a36102c034805914d61fa44e389c517162e0452d8e930aa21884070404582be29aa005c001058e03040228b2907ae29ac00580a4811b18840bb40878fd22edc01540598002021c00a831f0196016406680c714d60b1c07580d30dc2029c0588021018a1d7419d808d01d234140cf40b180020b1c18f86e12112029c04f80cd018e2e5c0df811d0d6623f40fd88b7016205841ba82f9056a0e840718aa102a226b2069c0010196005418f808700b2027c52e8a6b019a0b1c05680911a3e37744e5812102ce00340fc81bf098610340d0405980020b1c376805903e6509c6008c2d25ae05ac65380c7268d032e00082c7010e005418f80cb019a026e7d9828d255230b470281f91e7602d45de809a8197000402c9427180200a46168d1a80b705e402d4087813e021c5358073012a2974056c7e90196296a04ac015019a022c005405d80ba037a039c001002a0334163831f00ca0624146864b001a30b47028073011f17ac17d837502c901ce05a820300e6458a043c09f0016014e61d8000808b0114000404d81062a1453f8a6d0c6e013a017ca29064e283a014c001065207cc6008023029a007c0819508802b027c00a802f011e00a4017ca6b005e1fb402680ad14c9013604a80fb009a005439880530fda27145c08a6b0072021c3b48124805f0054017804c806f19e401b40c581d632843c440b38246000204ac0f7012a02ca056c63b1485025602980950fd6273c4bb80f714d602b440b8a650c4e132a056d3cb138d0256000804d002a1b840538d7b0062024c04a8d4d000200ac1ba82cb06bd02560008015009a1cc480281c906bd023e00182aa805f1b8405381df1eae00ba03fc0950001013602680c500fd01360098a6b00fe1fac3cf80150d72013203fc07f124a005434080ad01ea290c53587eb138e2ed40a189c51702260c0698a6500563d1c81a812d14c2296c52e8541011d034eb3e8a60815b00041018d72803b0074000407f802a01fc3f589c7176a03dc49280eb0132108a04dc0010c964aa40fc8bf921ee55ba03fce9b0029014e00a805300fe000449286e50cf21e3c0698e8d25f61b5c7ab8433085e06f203fc01500a6071c056807f00121fb44e38bb508f201443988b0307be026a03fc01500a61b9433c84350db6071c03f82b301ae29aa056c01500a60004372867901de08140fc81c925f63a5c05640fb8fda271c5da842280a703ec02987eb138e2ed40a18a61084603fe399813681f7014c3f589c7176a028c07b408580020ca404240f7802a03d610080ef84220002068c001040a07048354027804e2afa053c0010cf226da04dc7ed138e2e2c1824059800207cc19481be80a7000c00a8053124a0aac059405381d6005402987ed138e2ed421187310dd61a043be8e9b26261f1c75d82b480a703ac00a803b80021bac340877d1d3640844a6931303f210bca15890d2b8e117c22b856a802b027c04d8015124a00ec02980e71bc217ac3f689fb139e25dc4e28c4914ba296c7008d0880a70004068809b002a24942f580590fd605d44e7873112ee19ec53284cb15424ae49fe82e100a6153a02cc001002a))) (q (q (ReplayFast.packedGroup 6 0x28544fd8a5d14b2107c55090d4800f000c3a3800b000b19ec01c8daf1e7613c400680fb000a4752001c09f000e003c0018925002a17ac08f40078026000e00c80070022003c00b800f000e002c001801b010e0dd4057401b8016000c012810b07562c3c1ba801b02c9006600187e9138e2ed400c81f30016013c0088047011e022c1d59345055e386c01f904d0d020214095942f2c9a419c9148e5701010066001800b009e011c0f98e1b01ca043c01f400f80060026005804f158a1a040088d7d049607e41ab8113052e01340984007800e008c0048003000e1fa44e38bb501d60264028801d02a9001e0018011001203343f589c7176a001c00580eb007617ac03040099d36000a003c00b003e003a001c009000e249401080110006005e06687eb138e2ed472b80150731000e005800700421fa44e38bb5000600ac1ba8e9f009e0eb4727890d01f1000e530800700061fa400489250e7a1ccc559866d03062a52004c013000f01140108011000e005c02c800900321fa400a89c7138a27fc5418a85143229fca8f847901b100660088021151a28a45588ab9141e00bc54d85f1174234243f5866d07de0f9c03b806f138e27344e29179130622145968c490d2e45ec8af8b5d00322b6a00bc007002e008e00a8a5a802f080c00b40078016001c010800f0f3e004406687eb138a00c40108011019a1fac4e389c51702257400585eb02ea056c52e837501562ac4336873d01d9003e02782010186028403d913f123203e2003c02101d6002c011852b009e26a404e8edb000e55a400781071d0200cc9d180d50f8a03c42718276804714ac02780c3014201ec457913f0086090c0c04021804200f449240218042008c0148153028e17ec0a387e9138e2ed45c5817100160cfc0288165009201f2014c023005a011c010801101a2005e00b8a6a804700d40108147001600540238e1b009e039401f80231e7600a4021810504aa05bc2608096806b00d401ec0210016013c02387e9138e2e2c5da8a5b223e448c035837500b500d600580a10053080c027804701ca1aa403a803e802b1fa44e38bb50be2014428c85f100160cfc3f481651b1a271c12f84af00290086010800b0026013c023802300fe0eb4343831700ae02dc1e64021808a007c5d180210e662aa40148a910fd227344e28b2d170200d43cf800b008e01fc95683ad0cd607746698056806b1ccc554879f0f010086010892500262acc555873d0cda000c54a81830fd100860108029005b1fa44e689c5165a2e04624802c80632a4c05e8ab8805b0044005833f14d627ec5308a5d14c64254054803c8053002c295804f008e008c6d7809d0d0e03dc18b80df06b50086532801f8402002c008804f0126030c050807b00620db4034823b1b550046008809e803703fca6440118052004400f8021001217ac00d800b01ce00d4535804f0fd205944e283751fa900860058011004200a400f801b01ce00d453587e9138e2ed40128dcb015a57ca012c731019100861d5809a803f0094005804f01063ecc05a80e503f240f41d083ad1e7616540468a6a802300a4008801b01ce0304005803514d61fa44e289cf170225dc010801f01b6019c3d092b4803f002c00d80e7002200d45358029003e00863f489c7176a019200fc01b002200a4012800b01ce00d402080bb003e0084605805c804300b41ff84050042067c08890dd014a02c2032d26114b50176008801b0016039c01a8a6b02520e84020801f01761cc407d820501de009488a833306363b04a494035875a38e46b0809b2279007e00f802981720dd40488029001602e403d8065124a091401a82010ada102402e4091801602e403d837500ca035c06381650bca17ac2b6820907fa0b4a008c011017e006c005802501ea06ac0884011802202fc00fc00b009e007c074804b01c2032c1ba80e30122021c39886b52a360ffc8ea80b0802302fc06e8010817f006c073800b017e010600d8c3114d50006020800081f7327c00040ab81560002019c033000103e60cd800081ef0d0400040f585e60002079cc7b000102ee18580008007000c05d405f80be0002077c179000103a62b9800081c7063400040e181f2000206fd4d900010376594800081af358c00040d380062312065c98d0001031e1a68000818b295400040b99a3e0002058d0f70001029e8358000814b2f6c00040a3a216000204dc4d10001025659e8000812756cc0004091a5360002047cc010001022ea13800081134b1c0004083a552000203ec003273d01ee8e8800080e7474c000406981260002032c0910001016e17e8000809f0b24000404d85ea0002025c1cf0001011e1948000804b0cac000401f866a000200dc013013e29ac000801b008e19e437089b7003e002c1648025018a1d6c18540478096007c00d800100160b24012879f018205e4185875b009e013468f8375008e0a52027c0010656002c1648065011d012e000801f00160b2400d8025009619e437089b70e8e0312025c04b003e030452e8aa114b2013c531404b8096006a012c001066a016a00fc01b001600040bc8b970615006e04f879f0182016400f801b004a0172030c0510e62022202ec0010122002c164832b1bba347c4e5891906ea06540b2808709861794398856d1b521b4a02cc01d14d50096535801d0f3e) (ReplayFast.packedGroup 3 0x2600380130016000c33d80e7009e0eb471c8d611afa0f340b49614800f027c004800700060044066800b063e012c05392928013001c18f80030022002c066804b014603cc03980c506ea10247328086800f29ac0018007000a1ae40068009002a003c01340158fd6271c5da8b8b00160cfc0678a5b14ba448c069933c801f02cc33c86e10efa0664141806d0dad00260048006801b002c01b820503f20252003ca6b001a001c7cc8aa1025d003600180058022002c027817d000a30f43a88f3b00f6022404a83091c9d001e535800d000e01e43f5400d94b6001c001867b0e8e1fac4e28d890006014c0088a6b14c6)) (q (ReplayFast.packedGroup 1 0x4c02a40018012001c49280030022002c949800504ea00043a8807b01e607843c28afa80034a4c1d680130cf6013c000911500ae0c741e6805f00c5) (ReplayFast.packedGroup 0 0xe2001c0058001075a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h53 h58 h59 h64 h91 h96 h112 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u117 := (R (R (R Z4097 u32 32) u53 53) u96 96)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3102 u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z4022,Z952,Z952⟩,Z1727,(R u48 Z2345 48)⟩,⟨⟨Z448,Z3331,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1851,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z612,Z3568,Z612,Z612⟩,(R Z1320 u122 122),(R u48 Z2028 48),Z2690⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3775,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1499,Z2200,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z3183 u58 58),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z987,Z4042,Z987,Z987⟩,Z1760,Z2382⟩,⟨⟨Z478,Z3384,Z478,Z478⟩,⟨Z1163,Z4136,Z1163,Z1163⟩,(R u6 Z1909 6),Z2570⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R u57 Z2078 57),(R u117 Z2739 117)⟩,⟨⟨(R u65 Z834 65),Z3818,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1534,Z2259,Z2862⟩⟩,⟨⟨⟨Z368,(R (R Z3233 u59 59) u64 64),Z368,Z368⟩,⟨(R u117 Z1037 117),Z4062,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1795 u67 67),Z2401⟩,⟨⟨Z527,Z3441,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u70 Z677 70),Z3689,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1429,Z2122,(R Z2776 u53 53)⟩,⟨⟨Z873,Z3841,Z873,Z873⟩,(R u1 Z1650 1),Z2300,Z2903⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3295,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),(R (R Z4095 u32 32) u96 96),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z575,Z3505,Z575,Z575⟩,Z1281,(R u71 Z1991 71),Z2674⟩,⟨⟨(R u71 Z720 71),Z3733,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2158,Z2794⟩,⟨⟨Z905,Z3877,Z905,Z905⟩,Z1695,(R Z2327 u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3112 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z972,Z4028,Z972,Z972⟩,Z1736,Z2360⟩,⟨⟨Z454,Z3339,Z454,Z454⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1879,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z619,Z3591,Z619,Z619⟩,(R u91 Z1353 91),Z2043,Z2694⟩,⟨⟨(R u1 Z802 1),Z3782,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2209,Z2839⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3200,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,Z4047,Z998,Z998⟩,(R Z1772 u3 3),(R u48 Z2386 48)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3390,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4147,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1920 6),Z2580⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1403 91),Z2086,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z845,Z3824,Z845,Z845⟩,(R u91 Z1571 91),Z2269,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R Z3237 u59 59),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1045 117),Z4080,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1799,Z2422⟩,⟨⟨Z538,Z3454,Z538,Z538⟩,(R u121 Z1249 121),Z1958,Z2624⟩,⟨⟨(R u7 Z688 7),Z3707,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1440,(R (R Z2138 u44 44) u58 58),(R u117 Z2781 117)⟩,⟨⟨Z880,Z3860,Z880,Z880⟩,(R u1 Z1659 1),Z2304,Z2908⟩⟩,⟨⟨⟨Z417,(R (R Z3315 u96 96) u112 112),Z417,Z417⟩,⟨(R u70 Z1095 70),(R (R Z4100 u32 32) u96 96),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1836,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z579,Z3512,Z579,Z579⟩,(R Z1293 u58 58),(R u71 Z1999 71),Z2678⟩,⟨⟨(R u71 Z727 71),Z3741,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1471,(R Z2166 u122 122),Z2806⟩,⟨⟨Z925,Z3881,Z925,Z925⟩,Z1704,(R u48 Z2331 48),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3129 u53 53),Z141,Z141⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1744 u66 66),Z2365⟩,⟨⟨Z463,Z3353,Z463,Z463⟩,⟨(R u71 Z1146 71),Z4125,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u117 Z1884 117),Z2551⟩,⟨⟨(R Z628 u69 69),Z3598,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1362 91),(R (R Z2062 u72 72) u112 112),Z2698⟩,⟨⟨(R u1 Z811 1),Z3789,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R Z2220 u123 123),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3207 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1002,Z4052,Z1002,Z1002⟩,Z1777,(R u48 Z2390 48)⟩,⟨⟨(R u91 Z506 91),Z3415,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1196,Z4152,Z1196,Z1196⟩,(R u6 Z1925 6),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1410 91),(R u121 Z2100 121),Z2753⟩,⟨⟨Z854,Z3828,Z854,Z854⟩,Z1576,(R Z2274 u112 112),Z2888⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3257,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4086,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1823 u44 44) u52 52),(R Z2429 u112 112)⟩,⟨⟨(R Z553 u44 44),Z3472,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1968 7),Z2632⟩,⟨⟨(R u7 Z697 7),Z3713,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1452,(R (R Z2143 u44 44) u58 58),(R u117 Z2785 117)⟩,⟨⟨Z889,Z3864,Z889,Z889⟩,(R u65 Z1676 65),Z2311,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z428,Z3319,Z428,Z428⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨Z592,Z3522,Z592,Z592⟩,Z1301,(R u71 Z2004 71),Z2682⟩,⟨⟨Z735,Z3759,Z735,Z735⟩,(R Z1479 u125 125),Z2170,Z2814⟩,⟨⟨Z931,Z3885,Z931,Z931⟩,(R Z1715 u2 2),Z2335,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R Z3179 u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4037,Z981,Z981⟩,Z1748,(R Z2377 u112 112)⟩,⟨⟨(R Z471 u66 66),Z3376,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1153 71),Z4130,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u117 Z1892 117),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z633,Z3611,Z633,Z633⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2070 57),(R u117 Z2732 117)⟩,⟨⟨(R u65 Z826 65),Z3811,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1529 u96 96),Z2252,Z2849⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3225,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4057,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1784,Z2395⟩,⟨⟨Z513,Z3425,Z513,Z513⟩,⟨(R (R Z1214 u72 72) u96 96),Z4157,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1941 70),Z2594⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,(R u121 Z2107 121),Z2767⟩,⟨⟨Z863,Z3833,Z863,Z863⟩,Z1640,Z2283,Z2896⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3261 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),(R (R Z4090 u32 32) u96 96),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1827,(R Z2433 u112 112)⟩,⟨⟨Z563,Z3491,Z563,Z563⟩,Z1269,(R u7 Z1976 7),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z704 7),Z3719,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2150,Z2790⟩,⟨⟨(R Z896 u66 66),Z3873,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u65 Z1684 65),Z2320,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z437,Z3324,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4110,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1847,(R u121 Z2516 121)⟩,⟨⟨(R Z602 u5 5),Z3550,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u48 Z2016 48),Z2686⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3763,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1487,(R (R Z2193 u44 44) u59 59),(R Z2829 u53 53)⟩,⟨⟨(R u91 Z939 91),Z4018,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1721,(R u48 Z2340 48),Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3103 u123 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z4023,Z956,Z956⟩,Z1730,Z2346⟩,⟨⟨Z450,Z3333,Z450,Z450⟩,⟨(R u7 Z1126 7),Z4116,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R u121 Z2528 121)⟩,⟨⟨Z613,Z3569,Z613,Z613⟩,(R Z1321 u122 122),(R Z2034 u8 8),Z2691⟩,⟨⟨Z792,Z3776,Z792,Z792⟩,Z1500,Z2201,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3184 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z4044,Z988,Z988⟩,Z1763,(R u48 Z2383 48)⟩,⟨⟨Z481,Z3385,Z481,Z481⟩,⟨Z1170,Z4137,Z1170,Z1170⟩,(R u6 Z1912 6),Z2571⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R u57 Z2080 57),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z835 65),Z3820,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1549,Z2263,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3234 u59 59) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u117 Z1039 117),(R (R Z4077 u32 32) u96 96),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1796 u67 67),Z2419⟩,⟨⟨Z528,Z3443,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,Z2124,(R Z2777 u53 53)⟩,⟨⟨Z875,Z3854,Z875,Z875⟩,(R u1 Z1653 1),Z2301,Z2905⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3301,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),(R (R Z4096 u32 32) u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1833,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨Z576,Z3506,Z576,Z576⟩,Z1286,(R u71 Z1993 71),Z2675⟩,⟨⟨(R u71 Z721 71),Z3735,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1465,Z2161,Z2796⟩,⟨⟨Z911,Z3878,Z911,Z911⟩,Z1696,(R Z2328 u125 125),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3117 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1741 u66 66),Z2361⟩,⟨⟨Z457,Z3341,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1880,Z2541⟩,⟨⟨Z622,Z3593,Z622,Z622⟩,(R u91 Z1354 91),Z2049,Z2695⟩,⟨⟨(R u1 Z804 1),Z3784,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2214,Z2840⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3204,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4049,Z999,Z999⟩,Z1773,(R u48 Z2387 48)⟩,⟨⟨Z501,Z3410,Z501,Z501⟩,⟨(R (R Z1189 u8 8) u32 32),Z4149,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R u6 Z1921 6),Z2583⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1404 91),(R u121 Z2093 121),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,(R u91 Z1572 91),(R Z2270 u112 112),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3245,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1048 117),Z4081,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1800,Z2424⟩,⟨⟨(R Z550 u44 44),Z3469,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1251 121),(R u7 Z1962 7),Z2626⟩,⟨⟨(R u7 Z691 7),Z3708,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1449,(R (R Z2140 u44 44) u58 58),(R u117 Z2782 117)⟩,⟨⟨Z882,Z3861,Z882,Z882⟩,(R u65 Z1670 65),Z2306,Z2909⟩⟩,⟨⟨⟨Z421,(R (R Z3316 u96 96) u112 112),Z421,Z421⟩,⟨(R u70 Z1097 70),(R (R Z4101 u32 32) u96 96),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1837,Z2488⟩,⟨⟨Z580,Z3517,Z580,Z580⟩,(R Z1294 u58 58),(R u71 Z2000 71),Z2679⟩,⟨⟨(R u71 Z729 71),Z3749,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1476 u125 125),(R Z2167 u122 122),Z2811⟩,⟨⟨(R u91 Z926 91),Z3882,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1705,(R u48 Z2332 48),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z978,Z4034,Z978,Z978⟩,(R Z1745 u66 66),Z2372⟩,⟨⟨Z466,Z3372,Z466,Z466⟩,⟨(R u71 Z1148 71),Z4126,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1886 117),Z2560⟩,⟨⟨(R Z630 u69 69),Z3602,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1365 91),(R (R Z2063 u72 72) u112 112),Z2699⟩,⟨⟨Z814,Z3791,Z814,Z814⟩,Z1525,(R Z2221 u123 123),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3209 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z4053,Z1003,Z1003⟩,Z1778,(R u48 Z2392 48)⟩,⟨⟨Z507,Z3417,Z507,Z507⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,(R u70 Z1935 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1411 91),(R u121 Z2102 121),Z2764⟩,⟨⟨Z856,Z3829,Z856,Z856⟩,(R u91 Z1578 91),(R Z2275 u112 112),Z2890⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3258 u123 123) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z4087,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1824 u44 44) u52 52),(R Z2430 u112 112)⟩,⟨⟨Z557,Z3477,Z557,Z557⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1971 7),Z2633⟩,⟨⟨(R u7 Z700 7),Z3715,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1453,Z2145,(R u117 Z2786 117)⟩,⟨⟨(R Z892 u66 66),Z3866,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u65 Z1679 65),Z2313,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z431,Z3320,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1843,(R u57 Z2502 57)⟩,⟨⟨Z596,Z3524,Z596,Z596⟩,Z1303,Z2005,Z2683⟩,⟨⟨Z739,Z3760,Z739,Z739⟩,(R Z1480 u125 125),Z2181,Z2815⟩,⟨⟨(R u91 Z933 91),Z3886,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1716 u2 2),Z2336,Z3095⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z3180 u58 58) u64 64),Z187,Z187⟩,⟨Z982,Z4038,Z982,Z982⟩,Z1751,(R Z2378 u112 112)⟩,⟨⟨(R Z472 u66 66),Z3378,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1155 71),Z4131,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u117 Z1895 117),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3613,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2072 57),(R u117 Z2733 117)⟩,⟨⟨(R u65 Z828 65),Z3813,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1530 u96 96),Z2253,Z2850⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3227,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4059,Z1032,Z1032⟩,Z1786,Z2396⟩,⟨⟨(R u91 Z516 91),Z3427,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1216,Z4162,Z1216,Z1216⟩,(R u70 Z1944 70),Z2606⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R u121 Z2109 121),Z2768⟩,⟨⟨(R Z866 u2 2),Z3835,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u1 Z1644 1),Z2297,Z2899⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3263 u123 123) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),(R (R Z4091 u32 32) u96 96),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,(R u48 Z2437 48)⟩,⟨⟨Z568,Z3495,Z568,Z568⟩,Z1274,(R u7 Z1977 7),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z706 7),Z3721,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2152,Z2791⟩,⟨⟨(R Z897 u66 66),Z3874,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u65 Z1685 65),(R Z2323 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z440,Z3325,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z607,Z3563,Z607,Z607⟩,(R Z1317 u122 122),(R u48 Z2019 48),Z2687⟩,⟨⟨Z766,Z3767,Z766,Z766⟩,Z1488,(R (R Z2194 u44 44) u59 59),(R Z2830 u53 53)⟩,⟨⟨(R u91 Z942 91),(R (R Z4019 u32 32) u96 96),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1722,(R u48 Z2341 48),(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3106 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z962,Z4025,Z962,Z962⟩,Z1731,Z2348⟩,⟨⟨Z451,Z3335,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4117,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1863,(R u121 Z2529 121)⟩,⟨⟨Z616,Z3570,Z616,Z616⟩,(R u91 Z1350 91),Z2038,Z2692⟩,⟨⟨(R u1 Z795 1),Z3778,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1502 u32 32),Z2203,Z2837⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3198,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4045,Z992,Z992⟩,(R Z1768 u3 3),(R u48 Z2384 48)⟩,⟨⟨Z487,Z3386,Z487,Z487⟩,⟨Z1176,Z4138,Z1176,Z1176⟩,(R u6 Z1915 6),Z2573⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R u57 Z2081 57),(R u117 Z2745 117)⟩,⟨⟨(R u65 Z837 65),Z3821,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1550,Z2264,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3235 u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,(R Z1797 u67 67),Z2420⟩,⟨⟨Z532,Z3445,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z682,Z3699,Z682,Z682⟩,Z1433,Z2126,(R Z2778 u53 53)⟩,⟨⟨Z876,Z3858,Z876,Z876⟩,(R u1 Z1655 1),Z2302,Z2906⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3313 u96 96) u112 112),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),(R (R Z4098 u32 32) u96 96),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1834,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z577,Z3509,Z577,Z577⟩,(R Z1291 u58 58),(R u71 Z1994 71),Z2676⟩,⟨⟨(R u71 Z723 71),Z3737,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1466,(R Z2164 u122 122),Z2797⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3879,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1698,Z2329,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3118 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1742 u66 66),Z2362⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u117 Z1881 117),Z2547⟩,⟨⟨Z625,Z3595,Z625,Z625⟩,(R u91 Z1356 91),(R (R Z2059 u72 72) u112 112),Z2696⟩,⟨⟨(R u1 Z806 1),Z3786,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R Z2217 u123 123),Z2841⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3205 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,(R (R Z4050 u32 32) u96 96),Z1000,Z1000⟩,Z1774,(R u48 Z2388 48)⟩,⟨⟨(R u91 Z503 91),Z3412,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1190,Z4150,Z1190,Z1190⟩,(R u6 Z1923 6),Z2586⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1405 91),(R u121 Z2096 121),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z849,Z3826,Z849,Z849⟩,(R u91 Z1573 91),(R Z2271 u112 112),Z2886⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3246,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2425⟩,⟨⟨(R Z551 u44 44),Z3470,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2627⟩,⟨⟨(R u7 Z694 7),Z3710,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1450,(R (R Z2141 u44 44) u58 58),(R u117 Z2783 117)⟩,⟨⟨Z884,Z3862,Z884,Z884⟩,(R u65 Z1673 65),Z2307,Z2910⟩⟩,⟨⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4102,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨Z584,Z3519,Z584,Z584⟩,(R Z1295 u58 58),(R u71 Z2002 71),Z2680⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1477 u125 125),(R Z2168 u122 122),Z2812⟩,⟨⟨Z928,Z3883,Z928,Z928⟩,Z1707,(R u48 Z2333 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3167,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z979,(R (R Z4035 u32 32) u96 96),Z979,Z979⟩,Z1746,Z2374⟩,⟨⟨(R Z468 u66 66),Z3373,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4128,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1889,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3603,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u91 Z1370 91) u123 123),Z2064,(R u117 Z2729 117)⟩,⟨⟨(R u65 Z821 65),Z3792,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2222 u123 123),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3210 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z4054,Z1004,Z1004⟩,Z1780,Z2393⟩,⟨⟨(R u91 Z510 91),Z3422,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R (R Z1210 u72 72) u96 96),Z4155,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,(R u121 Z2104 121),Z2765⟩,⟨⟨Z858,Z3830,Z858,Z858⟩,(R u91 Z1579 91),Z2276,Z2893⟩⟩,⟨⟨⟨Z391,(R (R Z3259 u123 123) u125 125),Z391,Z391⟩,⟨(R u6 Z1069 6),Z4088,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1825 u44 44) u52 52),(R Z2431 u112 112)⟩,⟨⟨Z561,Z3486,Z561,Z561⟩,(R u121 Z1260 121),(R u7 Z1973 7),Z2639⟩,⟨⟨(R u7 Z701 7),Z3716,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1454,Z2147,(R u117 Z2787 117)⟩,⟨⟨(R Z894 u66 66),Z3868,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u65 Z1681 65),Z2315,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z433,Z3321,Z433,Z433⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,Z1845,(R u57 Z2503 57)⟩,⟨⟨Z599,Z3545,Z599,Z599⟩,Z1306,Z2011,Z2684⟩,⟨⟨(R u48 Z746 48),Z3761,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1481,(R (R Z2191 u44 44) u59 59),Z2823⟩,⟨⟨(R u91 Z935 91),Z4015,(R u91 Z935 91),(R u91 Z935 91)⟩,(R Z1718 u2 2),Z2337,Z3096⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3181 u58 58) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z985,Z4039,Z985,Z985⟩,Z1752,(R Z2379 u112 112)⟩,⟨⟨(R Z473 u66 66),Z3380,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2074 57),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1531 u96 96),Z2257,Z2857⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3231,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4060,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1789,Z2398⟩,⟨⟨(R u91 Z519 91),Z3430,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2607⟩,⟨⟨(R u70 Z674 70),Z3666,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1427 u96 96),Z2112,Z2770⟩,⟨⟨(R Z868 u2 2),Z3837,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u1 Z1647 1),Z2298,Z2900⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3291,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),(R (R Z4092 u32 32) u96 96),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1829,(R u48 Z2439 48)⟩,⟨⟨Z569,Z3498,Z569,Z569⟩,Z1275,(R u7 Z1978 7),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z714 71),Z3722,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,Z2154,Z2792⟩,⟨⟨Z898,Z3875,Z898,Z898⟩,Z1687,(R Z2325 u125 125),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3327,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z4112,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1849,(R u121 Z2522 121)⟩,⟨⟨Z609,Z3564,Z609,Z609⟩,(R Z1318 u122 122),(R u48 Z2022 48),Z2688⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3769,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1490,(R (R Z2195 u44 44) u59 59),(R u117 Z2833 117)⟩,⟨⟨(R Z947 u67 67),Z4020,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1724,(R u48 Z2342 48),(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z3111 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z968,Z4026,Z968,Z968⟩,Z1733,Z2354⟩,⟨⟨Z453,Z3337,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1875 u5 5) u53 53),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z618,Z3589,Z618,Z618⟩,(R u91 Z1351 91),Z2040,Z2693⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1505 u32 32),Z2207,Z2838⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3199,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z993,Z4046,Z993,Z993⟩,(R Z1769 u3 3),(R u48 Z2385 48)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3388,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R (R Z1184 u8 8) u32 32),Z4139,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u6 Z1918 6),Z2579⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,(R u57 Z2083 57),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z840,Z3823,Z840,Z840⟩,(R (R Z1555 u27 27) u32 32),Z2265,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3236 u59 59) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u117 Z1043 117),Z4079,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R Z1798 u67 67),Z2421⟩,⟨⟨Z533,Z3446,Z533,Z533⟩,(R u121 (R u91 Z1246 91) 121),Z1952,Z2621⟩,⟨⟨Z686,Z3701,Z686,Z686⟩,Z1434,Z2135,(R u117 Z2780 117)⟩,⟨⟨Z878,Z3859,Z878,Z878⟩,(R u1 Z1656 1),Z2303,Z2907⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3314 u96 96) u112 112),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),(R (R Z4099 u32 32) u96 96),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1835,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z578,Z3510,Z578,Z578⟩,(R Z1292 u58 58),(R u71 Z1997 71),Z2677⟩,⟨⟨(R u71 Z726 71),Z3739,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,Z2165,Z2805⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3880,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1701,(R u48 Z2330 48),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3124 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z976 u52 52),Z4031,(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1743 u66 66),Z2363⟩,⟨⟨Z460,Z3352,Z460,Z460⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1883,Z2548⟩,⟨⟨(R Z627 u69 69),Z3596,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1360 91),(R (R Z2061 u72 72) u112 112),Z2697⟩,⟨⟨(R u1 Z808 1),Z3787,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,(R Z2219 u123 123),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3206 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4051,Z1001,Z1001⟩,Z1775,(R u48 Z2389 48)⟩,⟨⟨Z504,Z3413,Z504,Z504⟩,⟨Z1193,Z4151,Z1193,Z1193⟩,(R u6 Z1924 6),(R Z2588 u122 122)⟩,⟨⟨Z656,Z3652,Z656,Z656⟩,(R u91 Z1409 91),(R u121 Z2098 121),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z850,Z3827,Z850,Z850⟩,Z1575,(R Z2272 u112 112),Z2887⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3247,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,(R Z1821 u44 44),Z2427⟩,⟨⟨(R Z552 u44 44),Z3471,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1967 7),Z2630⟩,⟨⟨(R u7 Z695 7),Z3712,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1451,(R Z2142 u58 58),(R u117 Z2784 117)⟩,⟨⟨Z886,Z3863,Z886,Z886⟩,(R u65 Z1675 65),Z2309,Z2911⟩⟩,⟨⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1840,(R u57 Z2496 57)⟩,⟨⟨Z590,Z3521,Z590,Z590⟩,Z1297,(R u71 Z2003 71),Z2681⟩,⟨⟨(R u71 Z732 71),Z3758,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2813⟩,⟨⟨(R u91 Z929 91),Z3884,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1710,Z2334,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3178,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z980,Z4036,Z980,Z980⟩,Z1747,(R Z2376 u112 112)⟩,⟨⟨(R Z469 u66 66),Z3375,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4129,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1890 117),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3610,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2067 57),(R u117 Z2730 117)⟩,⟨⟨(R u65 Z824 65),Z3810,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1528 u96 96),Z2251,(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3211,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4056,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1783,Z2394⟩,⟨⟨(R u91 Z512 91),Z3424,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R (R Z1213 u72 72) u96 96),Z4156,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1940 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,(R u121 Z2106 121),Z2766⟩,⟨⟨Z860,Z3831,Z860,Z860⟩,(R Z1584 u96 96),Z2277,Z2894⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3260 u123 123) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4089,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1826,(R Z2432 u112 112)⟩,⟨⟨Z562,Z3488,Z562,Z562⟩,(R u121 Z1261 121),(R u7 Z1974 7),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z703 7),Z3718,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,Z2148,(R u117 Z2788 117)⟩,⟨⟨(R Z895 u66 66),Z3872,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u65 Z1682 65),Z2317,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z434,Z3323,Z434,Z434⟩,⟨Z1110,Z4109,Z1110,Z1110⟩,Z1846,(R Z2511 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3546,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u48 Z2013 48),Z2685⟩,⟨⟨(R u48 Z752 48),Z3762,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R Z2192 u44 44),Z2824⟩,⟨⟨Z937,Z4016,Z937,Z937⟩,Z1720,Z2339,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3182 u64 64),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4041,Z986,Z986⟩,Z1754,(R Z2381 u112 112)⟩,⟨⟨Z474,Z3382,Z474,Z474⟩,⟨Z1158,Z4134,Z1158,Z1158⟩,Z1905,Z2568⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R u57 Z2076 57),(R u117 Z2738 117)⟩,⟨⟨(R u65 Z832 65),Z3817,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1533 u96 96),Z2258,Z2859⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3232 u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,(R Z1794 u67 67),Z2399⟩,⟨⟨(R Z522 u67 67),Z3437,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3670,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2117,Z2771⟩,⟨⟨Z872,Z3840,Z872,Z872⟩,(R u1 Z1649 1),Z2299,Z2902⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3292,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),(R (R Z4093 u32 32) u96 96),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1830,(R u48 Z2450 48)⟩,⟨⟨Z574,Z3500,Z574,Z574⟩,Z1277,(R u71 Z1988 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3724,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,Z2156,Z2793⟩,⟨⟨Z902,Z3876,Z902,Z902⟩,Z1693,(R Z2326 u125 125),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3328,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1850,(R u121 Z2523 121)⟩,⟨⟨Z610,Z3566,Z610,Z610⟩,(R Z1319 u122 122),(R u48 Z2025 48),Z2689⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3773,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1491,(R Z2196 u59 59),(R u117 Z2834 117)⟩,⟨⟨Z951,Z4021,Z951,Z951⟩,Z1725,(R u48 Z2343 48),(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
