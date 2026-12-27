import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2476559 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 12885688384) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 1144036915530088654)) (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 127008023044291) (lf 1908841)) (node (node (lf 6715326495144419672198) (lf 16912449541) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957911) (lf 14966989007) (lf 131407411994799)) (node (node (lf 4228128799) (lf 17046839422) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 52232909840411) (lf 3227907))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 126458199326806) (lf 1400875) (lf 1400875)) (lf 35738356260921) (lf 6913024067)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 91880723694654925561987088) (lf 58829979623499) (lf 13355938164705535475754)) (node (node (lf 828746454143238280) (lf 12886007872) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558569) (lf 6107603027) (lf 1657385142991847472)) (node (node (lf 1318945) (lf 12214255656) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 53332555817045) (lf 3260685))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438178) (lf 128658296356966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 15638225061)) (node (node (lf 46732801187861) (lf 3441023) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 981897982156300482) (lf 7315742797)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719541) (lf 14765695124) (lf 1711436585126035516)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 121510733455517) (lf 3244315))) (node (node (node (lf 1679533) (lf 3490145) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 1679557) (lf 61029808365607)) (node (node (lf 30238247673875) (lf 12885426181) (lf 30238247673875) (lf 30238247673875)) (lf 103916265447573) (lf 15906513101) (lf 8523735147)) (node (node (lf 6241394717) (lf 14228267092) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 122060220711062) (lf 17114587327)) (node (node (lf 12148056227) (lf 136351656640566) (lf 12148056227) (lf 12148056227)) (lf 69823350956063) (lf 69825498701903) (lf 3195179)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 138551351017536) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 140200551866551) (lf 1144036915261587614)) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (lf 12819226791) (lf 13356277897) (lf 8121032745)) (node (node (lf 2214797335) (lf 1187975) (lf 2214797335) (lf 2214797335)) (lf 100617327796375) (lf 16040714443) (lf 140203773452463)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 35738222026781) (lf 12765561280206010400794) (lf 3350935))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 139652339056726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779502624) (lf 13060772241828601151522)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 12175256455500821782594) (lf 131407546245291)) (node (node (lf 50029859676187) (lf 14362402902) (lf 50029859676187) (lf 50029859676187)) (lf 66524279136297) (lf 5839151171) (lf 679987)) (node (node (lf 53330676293657) (lf 14362001448) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 51133398294605) (lf 3211535))) (node (node (node (lf 368657) (lf 3359067) (lf 368657) (lf 368657)) (node (lf 7315234859) (lf 136355146301546) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 15906709701)) (node (node (lf 99516339626131) (lf 57349) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 5436448843) (lf 8389500973)) (node (node (lf 837756402579759250) (lf 10201735192) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184567) (lf 1761367) (lf 16980484285)) (node (node (lf 11476983971) (lf 128654940913716) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 139103053717661) (lf 3457315))) (node (node (node (lf 647185) (lf 3408231) (lf 647185) (lf 647185)) (lf 1433647) (lf 56630687883331) (lf 13208337187768711561254)) (node (node (lf 47832446984211) (lf 14362001413) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 7449927759)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 8120967255) (lf 17114833089)) (node (node (lf 30239321546787) (lf 116560715481146) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672815) (lf 52232909938719) (lf 3522861)))) (node (node (node (node (lf 1597573) (lf 3326271) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 14227865684) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 6510338081)) (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 15637979273) (lf 2040041)) (node (node (lf 84122774184073) (lf 1105960) (lf 84122774184073) (lf 84122774184073)) (lf 828762948696850582) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 10805829783) (lf 119856968712216) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 121510733373595) (lf 3547567))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 12953575609) (lf 1859747)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 129206509478091) (lf 129207851638955)) (node (node (lf 50031738707987) (lf 1106016) (lf 50031738707987) (lf 50031738707987)) (lf 66524816023605) (lf 1744981) (lf 2039929)) (node (node (lf 106113677893785) (lf 15704342568) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 68725987057749) (lf 3326223))) (node (node (node (lf 630829) (lf 3490139) (lf 630829) (lf 630829)) (node (lf 7315365933) (lf 139654620758136) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 129757943185604)) (node (node (lf 117108525703317) (lf 327685) (lf 117108525703317) (lf 117108525703317)) (lf 11363464596172608782372) (lf 7315529805) (lf 15906726061)) (node (node (lf 981886983952621714) (lf 12080783412) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614280857) (lf 47834326425623) (lf 69826438225983)) (node (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 1135028616763637916) (lf 3227943))) (node (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (lf 3154468903) (lf 13893165251) (lf 131407277777095)) (node (node (lf 100615582834835) (lf 786437) (lf 100615582834835) (lf 100615582834835)) (lf 30239992635415) (lf 7449747535) (lf 69826438324327)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 6510256153) (lf 139654890193088)) (node (node (lf 56628540153895) (lf 126456320278586) (lf 56628540153895) (lf 56628540153895)) (lf 96114251522628260181950494) (lf 69825364418591) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 138552693194836) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 6510223393)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 4362477615) (lf 127557309087880) (lf 61030076801099)) (node (node (lf 88520954912905) (lf 12214919222) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558581) (lf 12396644407632502292496) (lf 7047094321)) (node (node (lf 14966579355) (lf 136349643374616) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 999920078253801626) (lf 3227913))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 129204361715875) (lf 15704342624) (lf 129204361715875) (lf 129204361715875)) (lf 12953526449) (lf 15772442819)) (node (node (lf 29139004465171) (lf 3539325) (lf 29139004465171) (lf 29139004465171)) (lf 12282405043) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 120407194837147) (lf 15704580202) (lf 120407194837147) (lf 120407194837147)) (lf 35737953443865) (lf 5704818709) (lf 2072701)) (node (node (lf 6644080675) (lf 100067638165556) (lf 6644080675) (lf 6644080675)) (lf 139101174472885) (lf 68725718556701) (lf 3211543))) (node (node (node (lf 1679505) (lf 3375457) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 117111747289283) (lf 129757942939812)) (node (node (lf 7822122132367603810436) (lf 12214255621) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608667668) (lf 14832738507) (lf 16980484269)) (node (node (lf 4093878299) (lf 12483436602) (lf 4093878299) (lf 4093878299)) (lf 1116998273120780440) (lf 14899929286) (lf 1720444884026638398)) (node (node (lf 10773096719422698307588) (lf 119858981978166) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356211759) (lf 53332690034767) (lf 3424553))) (node (node (node (lf 1695889) (lf 3244397) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 15503843527) (lf 1071984270166999206)) (node (node (lf 118209782161559) (lf 15704342533) (lf 118209782161559) (lf 118209782161559)) (lf 11437233557518980268054) (lf 7449862223) (lf 69826438291535)) (node (node (lf 8117414157133615939732) (lf 16644186232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 1794139) (lf 3162371)) (node (node (lf 88858040197222780681601030) (lf 139650460008506) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 140202699612367) (lf 3359031))))) (node (node (node (node (node (lf 286727) (lf 3359035) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 126456722931776) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 1004422578034032798)) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 127008023109831) (lf 8121032807)) (node (node (lf 7896026205551489900678) (lf 16912523388) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015777091751) (lf 16040730831) (lf 140203773485263)) (node (node (lf 6375612447) (lf 10200875032) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 12765570287955625001034) (lf 3260675))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260913) (lf 6913024035)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 50033081278531) (lf 13355938164155175485482)) (node (node (lf 828750302635278472) (lf 14227767303) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558553) (lf 5704933443) (lf 1657384043480219696)) (node (node (lf 53330676293663) (lf 12482723880) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 53332555817037) (lf 3293453))) (node (node (node (lf 9739988966106397196292) (lf 3473751) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644392003) (lf 15906660549)) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388643) (lf 1053955576194228418) (lf 7315742765)) (node (node (lf 120407194820755) (lf 17046683655) (lf 120407194820755) (lf 120407194820755)) (lf 101717107974297) (lf 14295793812) (lf 1711436585126035516)) (node (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 139103053766861) (lf 3277083))) (node (node (node (lf 918828892453732484) (lf 3514795) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906218149) (lf 1745093) (lf 13208364209916567371846)) (node (node (lf 30238650343447) (lf 12885991488) (lf 30238650343447) (lf 30238650343447)) (lf 103915996881045) (lf 14832738501) (lf 7449960527)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051482) (lf 6510272597) (lf 140203773386943)) (node (node (lf 12148121765) (lf 138550679928886) (lf 12148121765) (lf 12148121765)) (lf 69823216705591) (lf 69825498701855) (lf 3244331)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162431) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866543) (lf 6510338141)) (node (node (lf 270353) (lf 3539313) (lf 270353) (lf 270353)) (lf 16040452263) (lf 14027382921) (lf 16712016103)) (node (node (lf 2214797333) (lf 10200743943) (lf 2214797333) (lf 2214797333)) (lf 105015642742935) (lf 14966972615) (lf 1144045712696983758)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 12765570287405265141786) (lf 3416479))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 14630518874) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 1892579)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 3691421747) (lf 12175328513094859710530) (lf 130307900137643)) (node (node (lf 50029725442067) (lf 14630469639) (lf 50029725442067) (lf 50029725442067)) (lf 66524279136281) (lf 5839151123) (lf 203416228479026)) (node (node (lf 87045020344130017658339344) (lf 14630469672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399665325) (lf 68725718605909) (lf 3244303))) (node (node (node (lf 630801) (lf 3391835) (lf 630801) (lf 630801)) (node (lf 3288703013) (lf 138554169589866) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 15906709669)) (node (node (lf 117108525670547) (lf 1089543) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 6241755211) (lf 13429788191944845393964)) (node (node (lf 981871590655615122) (lf 327697) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 6376054855) (lf 16980353213)) (node (node (lf 12013854883) (lf 136351522422836) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 1135028616763703500) (lf 3178789))) (node (node (node (lf 253959) (lf 3424615) (lf 253959) (lf 253959)) (lf 3288719399) (lf 56630687948871) (lf 13208364209916567142438)) (node (node (lf 47832447049751) (lf 14362386518) (lf 47832447049751) (lf 47832447049751)) (lf 846776247694688404) (lf 1695823) (lf 7449927727)) (node (node (lf 14832345243) (lf 786449) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 6510272537) (lf 17114800321)) (node (node (lf 56627600613411) (lf 117660227125306) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672799) (lf 69825364451407) (lf 3522863)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 126458065109076) (lf 57727649128485) (lf 57727649128485)) (lf 7084410014100092207262) (lf 53332689952801)) (node (node (lf 1319057) (lf 3473779) (lf 1319057) (lf 1319057)) (lf 26941189365801) (lf 127557309087940) (lf 1925227)) (node (node (lf 101715094462613) (lf 12080021511) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552431766) (lf 1712209) (lf 1144045712428351662)) (node (node (lf 12819112095) (lf 10201333784) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 122610245001371) (lf 3383707))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 138553095848026) (lf 129204227498147) (lf 129204227498147)) (lf 12953575601) (lf 15772475619)) (node (node (lf 801725406134829203) (lf 3441021) (lf 801725406134829203) (lf 801725406134829203)) (lf 3959873587) (lf 120410282221763) (lf 1071986469458690250)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 5704933397) (lf 206716307046456)) (node (node (lf 864779649745649808) (lf 16643981352) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100906021021) (lf 68725987057741) (lf 3178773))) (node (node (node (lf 9887797121271134814212) (lf 3539291) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1459208065340948484) (lf 129757943185572)) (node (node (lf 117110136316053) (lf 1089576) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608782356) (lf 7315628109) (lf 139104127639757)) (node (node (lf 1286173) (lf 12214255633) (lf 1286173) (lf 1286173)) (lf 136902151184537) (lf 52232641372183) (lf 210015244632158)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 1135028616360984732) (lf 3309863))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 14430036163) (lf 127008828350631)) (node (node (lf 118207768879251) (lf 1089632) (lf 118207768879251) (lf 118207768879251)) (lf 93694038668630720082395158) (lf 5302214727) (lf 61030076833839)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 8120868889) (lf 17047716032)) (node (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 106115691405495) (lf 122610245099727) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 139652204838996) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588483047582) (lf 12986944728738600452128)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 127557309071496) (lf 61030076801067)) (node (node (lf 101715094446217) (lf 12482723847) (lf 101715094446217) (lf 101715094446217)) (lf 31339772813353) (lf 14027448525) (lf 1657385143260479568)) (node (node (lf 12819095703) (lf 138548666662936) (lf 12819095703) (lf 12819095703)) (lf 68723839311917) (lf 120960977551514) (lf 3178765))) (node (node (node (lf 1237127) (lf 3424597) (lf 1237127) (lf 1237127)) (node (lf 129205167055019) (lf 16643981408) (lf 129205167055019) (lf 129205167055019)) (lf 7121298999747529801888) (lf 15772442787)) (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 129206509461699) (lf 1071985919098699946)) (node (node (lf 102814874558611) (lf 16643981319) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023593) (lf 12544200348022960848916) (lf 208915598770268)) (node (node (lf 2886000675) (lf 102266661453876) (lf 2886000675) (lf 2886000675)) (lf 139101174472877) (lf 105180088500219139439820828) (lf 3227927))) (node (node (node (lf 1679493) (lf 3408225) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 13758931139) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 12214902838) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996995749) (lf 15906480331) (lf 1135037413930401964)) (node (node (lf 6241361947) (lf 12885426193) (lf 6241361947) (lf 6241361947)) (lf 1116998273120764056) (lf 14899929238) (lf 1720444884026638398)) (node (node (lf 10773132750418740527108) (lf 12214599734) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738356211743) (lf 69825498701915) (lf 3457321))) (node (node (node (lf 1302663) (lf 3309933) (lf 1302663) (lf 1302663)) (lf 7449600047) (lf 15503909063) (lf 1044962122311188646)) (node (node (lf 118208171532435) (lf 15704563818) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835849238) (lf 100949364644900102929465414) (lf 69826438291503)) (node (node (lf 1302559) (lf 16912449553) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 52233044189259) (lf 3187075)) (node (node (lf 88859811084653856798556166) (lf 116561118134336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 140202699612319) (lf 3408183))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 819750800901554310) (lf 128655746220096) (lf 819750800901554310) (lf 819750800901554310)) (lf 105015911309487) (lf 1144036915530088606)) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 8486466157489704943750) (lf 7047274537)) (node (node (lf 7896026205551422750854) (lf 17046741118) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091735) (lf 13893198023) (lf 140203773485231)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 35738222026805) (lf 12765570287955625000986) (lf 3293443))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 136353804124246) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 7181459523)) (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (lf 97318457409680) (lf 58829979639883) (lf 131407546245347)) (node (node (lf 828750302635262088) (lf 14228185172) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524816023607) (lf 5704933395) (lf 811091)) (node (node (lf 35736342732825) (lf 12885426216) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 68725987057755) (lf 3326221))) (node (node (node (lf 684626317392527492) (lf 3211609) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 138553901154406) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 15906660517)) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 1053962173398212802) (lf 68726792478797)) (node (node (lf 120409073901723) (lf 17046757502) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 120960574849172) (lf 1711436585126035516)) (node (node (lf 12013838499) (lf 12080382004) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 139103053766813) (lf 3178785))) (node (node (node (lf 253969) (lf 3195235) (lf 253969) (lf 253969)) (lf 15906349229) (lf 14295867589) (lf 13208364209916567371814)) (node (node (lf 47832447000599) (lf 14227767301) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 15906480325) (lf 7449960495)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 11584834534455803985946) (lf 8120885333) (lf 140203706269886)) (node (node (lf 810742502000967812) (lf 139650191573046) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705583) (lf 52232909938767) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 117661971955796) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866527) (lf 53332690051153)) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (lf 16040583343) (lf 15637995657) (lf 1908967)) (node (node (lf 1677893641) (lf 10201653272) (lf 1677893641) (lf 1677893641)) (lf 855785096552530086) (lf 16040714439) (lf 1144045712696983726)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 122610379350219) (lf 3449251))) (node (node (node (lf 1351813) (lf 3162443) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 126458467762266) (lf 102816082665643) (lf 102816082665643)) (lf 11806208974138999439392) (lf 1925347)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 3959857203) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 6107586627) (lf 1859763)) (node (node (lf 87046200935750735069642768) (lf 786472) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665309) (lf 68725718605901) (lf 3260687))) (node (node (node (lf 368669) (lf 3440987) (lf 368669) (lf 368669)) (node (lf 7315267629) (lf 139653681234026) (lf 7315267629) (lf 7315267629)) (lf 15235342531) (lf 15637979301)) (node (node (lf 117110136283283) (lf 1187973) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 7315497035) (lf 16980484331)) (node (node (lf 981886983952629915) (lf 1187880) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 5839052823) (lf 139104060407996)) (node (node (lf 15235080355) (lf 138550545711156) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 995415378645057692) (lf 3195173))) (node (node (node (lf 647175) (lf 3457383) (lf 647175) (lf 647175)) (lf 4228259887) (lf 12027664488512300269574) (lf 13208364209366475784230)) (node (node (lf 84022336846697872777953286) (lf 14630469637) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 846777897163456660) (lf 5436465227) (lf 8523735119)) (node (node (lf 10805813397) (lf 1187936) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 8120885273) (lf 16980582593)) (node (node (lf 30239724216359) (lf 119859250413626) (lf 30239724216359) (lf 30239724216359)) (lf 96111964126363120197550110) (lf 69825364451359) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 128657088397396) (lf 57728185999397) (lf 57728185999397)) (lf 9371810785588751548590) (lf 6510321697)) (node (node (lf 1450129) (lf 3506547) (lf 1450129) (lf 1450129)) (lf 35737416622121) (lf 114362498449544) (lf 59930565173323)) (node (node (lf 88520954929289) (lf 12080701492) (lf 88520954929289) (lf 88520954929289)) (lf 855784546461073558) (lf 6510223439) (lf 7449976881)) (node (node (lf 10671579287) (lf 126454038577176) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 122060556427466) (lf 3178761))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 139652607492186) (lf 129205167038635) (lf 129205167038635)) (lf 12953575585) (lf 15504007363)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 129206375243971) (lf 1071986469458690218)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 51132995624981) (lf 16712016057)) (node (node (lf 1335331) (lf 16912449576) (lf 1335331) (lf 1335331)) (lf 106115557138605) (lf 68725987057693) (lf 3195157))) (node (node (node (lf 1286289) (lf 3277149) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 14295802051) (lf 127558517031076)) (node (node (lf 117110136348821) (lf 12080021509) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 14027432139) (lf 139104127639725)) (node (node (lf 2214830107) (lf 12215001142) (lf 2214830107) (lf 2214830107)) (lf 864792845495992472) (lf 12617996332616565440534) (lf 210015244632126)) (node (node (lf 29139809902627) (lf 116560447045686) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 1826911) (lf 3375401))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (lf 7449468971) (lf 15503777987) (lf 131407143297191)) (node (node (lf 100615985504407) (lf 15435874309) (lf 100615985504407) (lf 100615985504407)) (lf 11437260579666835947558) (lf 7449731147) (lf 69826438324303)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 8120967193) (lf 17047683264)) (node (node (lf 56628540137507) (lf 136351925076026) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 140202699612375) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3522881) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 119861129461846) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 1859683)) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (lf 4362477613) (lf 1663051) (lf 58830516477995)) (node (node (lf 720660063086346376) (lf 12483354682) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772813337) (lf 114912791199888) (lf 1657385143260479536)) (node (node (lf 14966579351) (lf 139648178307096) (lf 14966579351) (lf 14966579351)) (lf 68723839311901) (lf 122060489179290) (lf 3195149))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 129205167022243) (lf 16912449632) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 15906709731)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 12148170915) (lf 129207314800843) (lf 1941613)) (node (node (lf 120407060603027) (lf 16644104312) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 121510330671253) (lf 208915598770236)) (node (node (lf 6644129827) (lf 105565196386356) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 121510733455565) (lf 3162395))) (node (node (node (lf 1417373) (lf 3440993) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 14295802051) (lf 57731273482279)) (node (node (lf 7822230220957885309060) (lf 12482723845) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103915996995733) (lf 14027432133) (lf 1957999)) (node (node (lf 2214830101) (lf 12886089792) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 14430027926) (lf 17114718431)) (node (node (lf 99517413499043) (lf 126456051843126) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 53332690034719) (lf 3522857))) (node (node (node (lf 1433735) (lf 3342701) (lf 1433735) (lf 1433735)) (lf 91277957943850287122169894) (lf 118211393151171) (lf 1071984270166769830)) (node (node (lf 118209782145171) (lf 16643981317) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 14027448523) (lf 140203773485287)) (node (node (lf 2214846491) (lf 16912621692) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 52233044189211) (lf 3195139)) (node (node (lf 100617059360931) (lf 117660629778496) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 140202699579599) (lf 3424567))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 136352327729216) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015911309471) (lf 1144036915530023070)) (node (node (lf 927837191354318982) (lf 3457393) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 15637995717) (lf 66527500754985)) (node (node (lf 1253401) (lf 139271) (lf 1253401) (lf 1253401)) (lf 105015642841239) (lf 14966972619) (lf 140203773452495)) (node (node (lf 4228112411) (lf 100065759117336) (lf 4228112411) (lf 4228112411)) (lf 35738222026797) (lf 12765570287955624935450) (lf 3326211))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 138552827412566) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 7181459491)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 105564995960976) (lf 58829979607107) (lf 131407546245323)) (node (node (lf 1269787) (lf 14362001415) (lf 1269787) (lf 1269787)) (lf 31339772715033) (lf 6107619411) (lf 811059)) (node (node (lf 53330676293661) (lf 14227767336) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 53332555816989) (lf 3162383))) (node (node (node (lf 237585) (lf 3342681) (lf 237585) (lf 237585)) (node (lf 3020251173) (lf 139653412798566) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 15235326117)) (node (node (lf 117108257235091) (lf 3539327) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 1679437) (lf 8389501005)) (node (node (lf 120409073868947) (lf 10200743953) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 120960574849172) (lf 16980484317)) (node (node (lf 15235063971) (lf 126455917625396) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 139103053717709) (lf 3277089))) (node (node (node (lf 385041) (lf 3359079) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1630279) (lf 108202919607636519910162470)) (node (node (lf 30238650327059) (lf 14228168788) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163571348) (lf 15906611405) (lf 8523735143)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 5839167513) (lf 17114833145)) (node (node (lf 1368103) (lf 105565599039546) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 69825364451415) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 31339370061863) (lf 119860995244116) (lf 31339370061863) (lf 31339370061863)) (lf 140200551833775) (lf 6510338129)) (node (node (lf 663569) (lf 3391859) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 15638077637) (lf 16712016103)) (node (node (lf 88520954929301) (lf 327687) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552530070) (lf 16040845519) (lf 1076488969238724782)) (node (node (lf 10805829787) (lf 117657945423896) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 122610379350171) (lf 3482023))) (node (node (node (lf 1613957) (lf 3195211) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 128657491050586) (lf 129204361732267) (lf 129204361732267)) (lf 12953575613) (lf 1859779)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 3557187619) (lf 120410416455883) (lf 131407411765419)) (node (node (lf 50031738740763) (lf 786439) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542169) (lf 6107586579) (lf 1851570)) (node (node (lf 106113677910169) (lf 15435874344) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021045) (lf 68725718605853) (lf 3293455))) (node (node (node (lf 630813) (lf 3473755) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 15906414757)) (node (node (lf 99516339658901) (lf 10201636888) (lf 99516339658901) (lf 99516339658901)) (lf 33538661834789) (lf 6241787981) (lf 15906726093)) (node (node (lf 981886983818403986) (lf 12080021521) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184565) (lf 52232641470535) (lf 2089087)) (node (node (lf 12013887651) (lf 139650057355316) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 1135028616763703452) (lf 3227941))) (node (node (node (lf 385055) (lf 3539303) (lf 385055) (lf 385055)) (lf 7449485359) (lf 12027736546106338197510) (lf 128108608643271)) (node (node (lf 84023517438318590189256710) (lf 14630821978) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1499191) (lf 6376005711) (lf 8523735087)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 8120967253) (lf 17047716088)) (node (node (lf 56628003282983) (lf 12483035194) (lf 56628003282983) (lf 56628003282983)) (lf 96114251527134608856825886) (lf 69825364418639) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3408193) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 136353669906516) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 53332555735073)) (node (node (lf 1712273) (lf 3539315) (lf 1712273) (lf 1712273)) (lf 3288719401) (lf 127556637982856) (lf 59930565173291)) (node (node (lf 101715094462601) (lf 12214255623) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 6510223437) (lf 7449747505)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 122060556427418) (lf 3211529))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15435874400) (lf 102816082649251) (lf 102816082649251)) (lf 12953559225) (lf 15504007331)) (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 102815008792731) (lf 15704342535) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119897) (lf 6241820693) (lf 16712007864)) (node (node (lf 2885984291) (lf 17046683688) (lf 2885984291) (lf 2885984291)) (lf 106115557138589) (lf 68725718556749) (lf 3227925))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 1614019) (lf 129757540286628)) (node (node (lf 6641530511650192507012) (lf 12080685108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464594523139899412) (lf 13758980293) (lf 16980484301)) (node (node (lf 1946378261) (lf 12482723857) (lf 1946378261) (lf 1946378261)) (lf 1116998273120780468) (lf 122609976533143) (lf 210015244501054)) (node (node (lf 29140078370853) (lf 117659958689846) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 53332690034775) (lf 3408169))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 14430101703) (lf 1071984270166999238)) (node (node (lf 118208171548823) (lf 15436128358) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947542) (lf 6375989319) (lf 69826438324271)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 1549304248285167640) (lf 16913465536)) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 122610245099679) (lf 3522869)))) (node (node (node (node (lf 873787397950718084) (lf 3547567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678565896) (lf 14362083414) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 7181492323)) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (lf 4362477609) (lf 58829040083011) (lf 13355938164705535475786)) (node (node (lf 828750302635278484) (lf 12885426183) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136309) (lf 5839167571) (lf 1657385143260282928)) (node (node (lf 14966841503) (lf 12080021544) (lf 14966841503) (lf 14966841503)) (lf 68723570810925) (lf 1810525) (lf 3244301))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 17046683744) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 15638225093)) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 129207314768067) (lf 8389501035)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 14765695172) (lf 208915598639164)) (node (node (lf 87650737709102135901454371) (lf 116560312827956) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 1679517) (lf 3473761) (lf 1679517) (lf 1679517)) (lf 15906250925) (lf 14295867589) (lf 61029942616103)) (node (node (lf 1237015) (lf 12483338298) (lf 1237015) (lf 1237015)) (lf 99517816152213) (lf 14832771277) (lf 7449960551)) (node (node (lf 4093911069) (lf 14227767313) (lf 4093911069) (lf 4093911069)) (lf 34638710399003) (lf 122060220711062) (lf 17114718399)) (node (node (lf 11611185315) (lf 128655075131446) (lf 11611185315) (lf 11611185315)) (lf 69823350956079) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 127007486173379) (lf 1071983720075411622)) (node (node (lf 118209782210711) (lf 16644087928) (lf 118209782210711) (lf 118209782210711)) (lf 101717107957927) (lf 14027448519) (lf 131407411994831)) (node (node (lf 2214846487) (lf 17046683665) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 51133398278171) (lf 3219847)) (node (node (lf 127005338427555) (lf 119859653066816) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 140202699579551) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2476559 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c239847b098225c45f0897517e31b7c30f866297df25b45dc805500b217d42e8876712f2025c04980910936126429e8557023a2fb25f4c96d00aa01642fa85d10ece25e45f48bed8aea25225f4cbb900aa01642fa85d10ece025c0488be917d7118c24a4be9812602442ab811d0ed20d5a5f3c63b15d12f8e15582d0977f0b041bc4359819a0baa1abc35701a60d625dcc05900aa2ee45df85f50b992f4e3568380977f016402a85cd0b1a2ee44b68bbf12c22f4c4aa8bdd130217545ed897117c62f844ba4be590d61e34460875297c71b9c30f875311821e344358691012e024424c84670cc61a144a64be180ee015c366862d0d721cbc16082c3047d2f4e4c089610baa2f4a5efc47b12e12f4e5e98bdd8ade25e25e9cbd312e22f6e04b809117b311ec347849897a72f4c2b78bd796de25e25e9c6e70ea622ec3c9889b062e2f4c4a88bd714d625e25ebc35117ab15c44a44bd3862e1b9c3a988bb0f26226c1558a6b12f21db44ae8bbb17952f4605f82d4979f07c43324bcd83e21cac3328b25964a223a5e5c3dd16e62f2617a8bc791821ff645087fc978b23045e1c8a110d52f06049809101f20d1c0914bbf80b201542e94bbd80ae23340e281e4977707c44a64ae59212233431a8ae4977325844b28bb90aca25e25dcc07900ea016402a86090ece174a5dbc29f04392ed614f871c97671b843a94bb1840219fa5d7c4c30b392c8e1eb8b22903b231c21387918f2220725d6c6f10cc52eae2ef875297531bc43324ba7841610925d2c0e517470f4417b4ba1857a0afc00f477d91561df2551caa300e52e7e15582f6973b1a8c35084cd09512e163788b849737068c1ed842a953f02f41694a77870a109a539c331055a0e14168479b8f36014a44fca73113d1e7653b879c8ef71dec54f4b9987321cfa416c0bf05a5088e11182270b0a160c0968131094e128454c475987ae1d621e3c8a910590f161e3805d07892e5e39f88ad0f2622ec54143bd815e04021ddc3bd07752e5627084dd0ca12e4e0ff8678972318ac32a4b8f8b3a16542b080ad0b8a0522557c5c5155d2e361dc82e6971711e433b4b8981a6047a5c3c3e316ad2e161ee875497072dfc39d4b81862e1cda5bfcb1311592df618b8b6e96f719443a3853e96f31af438f4b778bbe2dca5bac39916152dce1ee875690832284420483d917a20f25b8c35116df1a4439b4b6d86a21cda5b5c7ad10fe20325b4c62d0e5d13c627784f08f630aec1d182e48f1301cc3c487b096cf149c2eb858496cb1cb435a46f98df21d4a5b1c2ab05a92d861a2873696bf051c1c047dd8f221f723ecc8a10fb12d76538873e96b7118c3284b2187fe2c82538ca710fe52cee1f98b3a96b30b04204837a96af177c3ab4b5588f619da42cc753162621625a9c289010d2d465a7881689e313c43a94b4f91621fc25a6ca6b0dce2c5a5a5c6f10cd92d2622f853e968f1fe445e8814968b1e3444f465f8cbe1cca3dec8a90f792d0e3ab84f90ea91ea603981350f521efe45587be96830b041d4837a967f12fc2cd4b3d875e0dea59dc2c1061d2ce64518acd0cc92cde2328062966b0ae41a2830e8fb70e2c39f478f8f1e1f6a599c5f3097a1672598c6d900c52cbe3df88ab0f712cb639f889d165722c44574b298f1622bc39f4b2787f22a12592c78b10d12c8e2ed875696430ae41a0830e96132c243ed4b1f8bee158258ec6dd0cf11fde3c887f687770eec0314b1b913a22c43f882d496331b7c3654b178eaa2c5644d8b13917a22ea588c66315e6226a587c89f11422212586c5f50ac12c2e2d2873e9613222445147d191321f42583c36110071e4c4014b05855a2c0e012802305a92c06233855c95ff118c24d4829913220a257ec4670cc52b5656a87f095f70ae41a2831095f311ec2ae4af78f861f9643f87e495eb0ab41c882d095e722f44334af182ee174426c84e70d712bbe36386c900a52bb61da806295cf14345734aeb8e1214340434ae9847a1aea438c8bd10e12b9e146808695cb18dc00f4adb8c5e2b6a571c6df146d2b8610c8adf90ce22f43ea4add86de165a56dc631003d2b6631b872e95af18c43974ad591622272569c0eb01d229ea568c993017e2712567c7ff159b22244364acb86ea1672564c56114ad2b1e1688ac583a6195a561c40d0bfe1d92560c36d0e5d2afe0bb837a957b0dec55dc19f0b2d2ae60a38596956f07c417a4ab58ab2295a559c6330e5d2ac60f28656955f170c0314aad87662a2a555c2c70592007a554c6b50d76099426d8062954f11cc2ae4aa5816a150a551c7a90eff014c3bf879c95431b7c3324a9f8ef2002a54ec639097e1ae254dc6390c76007a54cc00b00a61de4454879a952f22a43bc4a9585ea2a4e44d8a91917a1fe2547c4590a7d2a36223853e95171b543698062951312f4543c5f90b292a1615d83a306f52a0e1f1875495030e6439e4a7f88f6156253ec4710972113a53dc1f503ee29e600580730efa22ac3d44a778efe29d63d4807294e71cec538c78d116529be22484470d6529b607c855c94d71a0c3994a6981a6150a533c683138d29964e98a6386762682530c6831425297e52b8a5d88c614fa52dca5b13a60cc44dc4a5b863e0c944de4a5794ae29645068569142129662b78565143d295e50b8a250ac628ea52ac02b0152059c0a4807500c5) (ReplayFast.packedGroup 6 0x25e402a80591883303c2e94c3f8e9e1dca338c67112c930f630f86f1179d30ee40f880098732b343314c37803602b45d74c358c662d52619c7310edd30c661587548d631ac41c04c2b8dce1b844b8863312e92ff603a8055177702c40a44bb98d9a2b925d0c62b10db0ae43974671879619c42ad80f9129215d44b64671879619c461547f9919a24245d0872e8ce3255461980df18622ee41e58559177626045fe8733113621b445e86dd0ff21d941e782f7056619c44ac4bfd80aa01645fe85d290db119c43689549777119c4aa86e7186a21b6451888910da2eec3354c358e660ca44a64c338796156a618cadb0b7e30be5f7896c985b01d44848101077a02b41bd4c2b94fe25c2614c66308ce1562613cb150ea530965ef875698470c5c610c68f0e6d2b6e02a805915b6174260fc2bb16d130763458678981f1a446034c0d8c821cba5efcb150e652ee604b80910d021a0c5ef849895b71d1c56d89790796025c0488055119a242402c896d0b9a118c24a8bb908c611cc2ad8543014e007c3188ad7038a195a56dc69115b53006444888695b7015402c8c070b992b4e15d872e95570afc3974aa587ae1d5254dc72705e9218617b8ad305e91eae3d580728f1b218c430467180b2015433885d08d5f1afc39d467192fa19c4204895507f225741e5859f1212016402a88cd0ba61abc39782a915560aec1b989510b3a0e6418c84470f1a1cfa357c62d079601e402c86af0f17006c0a38bae8d5f24244668ada8ce30f2c02c80550d5e19c43b3876b12fa1d944ae85d10ba62a6c552872d0f160dea552c9750d7e167c48488cd0e5e0aa41608aab057625544a8831915492fee22a8542953725f41e5859f1212233454d837905520b0455582bb12aa2b944a883190d7a2a961cc845d0e8a1e36459878d0fe62a941694a9b9212233435686a90e5e2b9455547f18b7e295a338c6af079601dc03a805700aa1d94338837906f61e2c0a5801918021cba3c5c14715361cba338c979057625441608955063e0b241638909119a2aac39682a907961d94357807700ea016402b805512da19c43a38bfb0b9a052c1be82410dfa25c4535889d0f161fc422e865703a62a9416a4bfb8b7e2fbe2b7896095cb12fc54e83770b3919c615d89510582255418f8909119a2aac1e5859f00b201544be85d30ba219c437e84bf12e216745358377113a2a743c586bd115e1cea338c2c712122334555872d00f201dc02c80570e1e1b6c120837d0b2211743288671089d1abe1e5890900b2015c02a88cd0e961abc3968aab058e0aec1b785d10b3a12fc22386db15611abe3a583cb00f2016402a85d10eca1cbc54d801b028e16741c086af09852a6e03c8077121223345728a9b0e1d2ee62b4896487972ee41e58965181a25e45f78bfb129215ac4b64c018d5a09025f7cc1d12aa303c5f78c0100b2015c02a8951079a307c4ac8b590b1e174260fcc0112fa303c4ae8399183a25546068979079625942cf87db055a22cc3c687f312da024c048856b12920d2c09280b5129a0cb41694c1d981e25745dc8c0d12f230044be83cb12ca167c4b6856b12922fec4a88c1b87320aac18c8c198e7e305e459878d0fe630561698c13816a3046231854297f7024c048835117f5303e5f78c0d0ed625e2606c3cb18122592605c3910e7d30262b4896c980f025c0488afe980b07c417c4c0187962ee403c80750b7e180a54bc00b152e1f125f7c3cb00f201d43044be18dce1d4a5dec75315d32f143354ac195e622b2542c7270cc91dc645c87f705a10f2e5608be117de17542cf807900ea181c2c6858f0ee20f2c4bc48bb91761e4e45e8880879725544c0897d18020f2c39a834f086210dc4a88a8511761e4c456873f0e760e4435e86bf12b225d41bd862d177a194a542c95500ee24243a9875717661b7437383e312ea25c44ac86330cf22ba410243cb930225f439b8c050e7622b43c988bb0eae0f2c1e783e3150a2562602c07900ee1af435f89750d1618b4601c7130d6530064aa898100ee01d44ae841b16e622ec3c988ad0e7e0e0c1cc838b12a225645f5c2bb06f51dc65f0807900ea181c2c7858d12da2b044aa8bef12fa26045dc85d50b3e1cc43b88bfd17d610c421b8c0117fe1cca600c07700ae226c44e87930f1622ec45787530eae1cec36e83e30d7a25641bd837d0e5a0b1c359824097ff025c048868115fd2ff60498091062e0c7c195895112922fee069812497db2dfc39f4bc196fe1d4a560cac112f22f845f7877112da2f045f64bf7913e1cca560cbe113022fbc4be85d50b3e01e403a8909119a2fdc39b86070b1a1dcc56082b90e5e2fe41c1842f166a03f454d89750d7e2ecc5bf874097f319041724ac192fa02540498951079622ec3c988ad0e7e0e0c1c8843b07e625621e5c0950126015c02a87530eae2ecc36e86e7079e25d44b8843b0c661aec56083ca97ef2f844c08bef12fa17542cf807900ea015c02a8349068a25741e6895107321cfc456879311761d5c1e783d712b20b04303858f06f52fd6049809117e703e41a5812297df2ee403c80750b7e181a5f0c05500b217d42e8896d0ece25e45f08beb97da2ee404b80930122048c092855717d314f424a4be19772015402c85f50ba21d9c4bc809701220c5c5f7868117d21ccc44d879310ce2fac340807900b2)) (q (ReplayFast.packedGroup 6 0xec01e831291ef00fc01e867e91df20d433485518aa20be2473c6571157070c45548e38d121cca46fc985069626e246dc5430a82138c467c58d0b8222f4031489991321cea466c3d10642109245ec6b304b61aea458c1a9067210b2455c257005922a615983d1064207c417a88a1968e109244cc9ef0b4a27b242fc61b10be1c8a00fc8eb003d225e4738896912b238c44a489391b6224a448c9031121223e479888e911b23fc4464889920a222243fc8fb10fd219646b886490c7233c431485791ee215a428c8d310a1212e46f884a909323bc424481387e62d02043c8cd102500e60148038808b00a40224021811200c40104017802e021a00ac015010d004e0098086803f24a400f4897924a007a44ac921003d224e48c801e9123250400f488f9262007a446c93d003d22264a2801e90ff24e400f4865922a007a431c90d003d215e49a801e90a3244400f484b923a007a424c92d003d204e484801e80fb01f400f407b80f6007a01fc03f003d00f601e801e807300e400f407f80fe007a01dc03b003d014e40980528017204c005481190262042039c85700e51e1642b87848f4321fc3d0478790fe1e1a3c1c87f0f051e0644c87808f9f22643e747bb91321eea3dbc8990f6d1e6644c87988c5322ac314482f915620ba3f0c8ab0fc11f3645587cc8f6b22ac3da480b9152202a3efc8a90fbd1ebe45087ae906b22c4447481f9162212a402c8b110091eb645e87ac901322f4424427d903e09f2129c81f04a51fae40f88088fd3218c42844fb911213ea0dfc889037d1cae44b872a8f93225439547af91221caa3d6c88d0e551e96449872a8c53219431444fb906a13ea13ec7eb04f9094e3f48252837f1f240df40738f5e01ca3d0c7ad00e5014e3d280528f3f1e7c02947878f42014a005c78700151e163c2800a8f071e0c00547818f02002a5b5c6e716d529ee01a8a7a94bf1cc452f4779804a1de2629c62d19792d2e30f8b4a967b00fc6314aeb858631aa573c34718a5147615d8b3c8a3300fc57540ef806603ba0d5c08b035506b604581ac8187008c06142a1811a0a820edc02503b5076601281d881db00cc07641fb806a07ea0fcc03503f111b601b846c88df00dc2374453804e114a021c08f0a3100860108042890b0d3c3d843bd80760ef2152c03f0909035e04b851c805700ac06b40d98056036206dc02b01b5025604a82a4854f0254153404580720112104c03f15cd040601d8100820700ec0814205807a0812082c03b0209037601580dc8367024c0d94207807a08220f2c03d040d00b601681e4994300ac6504c4389ae310a3bcc6210c46002c0ec877911521f2a66dc1a9065e109a66cc1770ba6335e03083cc99ab12f42ca4cd3897a1ae2668c4830cfd333e25e86b2999b19ec0f38ccb85ea2f1c3aa4cc9897a1442663c4770ab1331658b873290ef222443b4cc38d52194a660c6ab0b351fce45087f290e722c44394cbf88ae113a65ec6cf0d66135c3284cb78d021cda65ac47b14ad22be457889c95df08d41bc479d8dda1bbc5778cb50f3a32da3d3c7a700e52bbe65a8cb915dd32ee12d8240997316d41d0873e996f1cf439d83a1073e16cc029427b84f609e417a4cb587d632ce2f1875695df1e7457740bd817a0e841694cb182c60b4a657c1c306f11e8e02988570f4532b65a2873299571af432b4ca98d7e1cf2443c5a5141d217e443888910bd31ee63d871a994f2ecc652cb7f0d5d1df63be800a994716943574b6596ca0de261ac6dd0dce1b845098c3514293286054816701b5327e0e581c906f1327645d871c9937169439d48af916222bc39e4c998a92295a64bc283070132560fa86230cc92dae37486eb00e62dac1f74c938de21d4a648c23d06f1323e15d8378991b115c3284c8b8d7e2852644c4730ab1321e2fa876490cf1c6c3c9c79310cd32162b58a10990726342ba8a10990312ec2274c7f8a4e283a63ec71d18f71cf463ccb2b110531de230865098eb0e041bc8169155131ce35e8722904b22a4412486b914221ac3324c7185660f8c1b14c6f95061d54636c3d713a531ae100831498d311e433d44178336067c2ad4415882e020420a4c2d8e4e30b43aa4c678cd621ac45088c10ea931964d68a3f13de0a7c1eb842498c7101c5734c61850e090262fcad505a131762e485c700c5316e21b842f06193166246855c98af067c20c4c5585d20b940b980d898a70ff407a830e98a327cc1c58a04989f0c841598c4d87a20bd2447c88f0e552d4e01e8b52989700ac017854298930ab415589d0988f24f40434b258e562c9433147a791521e9a621c44709853106015802f0a8930e63b283f90eed30c64b6880112f215a43384c2b855a0b4256dc29f0e4520064b68adb0ce230ac4be85bf100130ae02a80590e72310241dc8a110752f6e160872e9003158c4b046718ce225e4621876712ca19c44bc8adb1002310c4b685bf12c22fd45ea480193020f2c56d89650ce225e4621855908ce156c2df8093012201dc03a805700aa2334484805912aa1db44ae841b07ba1d2c40087370d022f6c397861d0cde30c46158971185b30e44614bdb815e0ef409280db05760af452a801f08961672400c98112aa037c18b8c2d05ee200440f88c717b625c43738754985b255415582b312a225641a88c2c988b0d5439b4c438ce2) (ReplayFast.packedGroup 6 0xfec6234dd9802a22326e3c9e11b8e26626b7c2ad0722302c2cf8dd70eae35bc4604d79855a0e446bc4dd78c16302a6bcccb9116622b43f988031af1374e4af88e50af20ab41c88dd30eae230445f87f30ffa2cac40282f718160d8c0c285b31b71374e491895f11ca15e415685df1ba628345958d5c817b32e453880bc9bab17842f182ad0722374c45988ad0fe6200c58982d306c60d843aa80b71ad5374e2f085e3055a0e44605873d0b662c1c3bf8a750dde1d5446088bf0fe620146dc8362960f0ab45834dd18baa177c6a689a89b9f02d416b4dcd8de2290a6e5c1d705ad372607c830f0aba0c4c16182c50a7e111401e4dc78baa177c6a68a249b8b247c48b862586922dba24fc3e507ce0ab41c885e10ea21eac53a87810efe35dc24f86c50c4a1a7a34bc6970455370e4ea8dc1931a35345064dbf88c619626dec56912752a660ea8a989b77117429f4db9855a1a541698787013a1f0c09a469b855a22cc45687f30f5e200c1b18361037a1a6c115804d03ae04d405d82d69b6b0ab41c887a10f4e1f0c6da8c0b0e7a16dc2dc879b160f1a541248b070fdd36d615688b3115a1fcc4018db506c536de06082d69b6b0ab46bf82d3017604d26d9cacd0f49366e4cc8a07068e366a6d8c6e7138d36be37089c89b5b18ac3294dab8dc228e26d4c5230a4a1df26d3c62d0ca536960e4823e9abb1fec45f82f71aba1d5a6d1c021043536261c28d889b43282c1e889e49b3f367410085610be635ea6cec201090635ea6cdc8ff0a62295c6cbc0f91b2d3666044808d043d365e187855d05860b1423988fa84f309bc13c82189a1f0bdc13d8d0f01dd36566ca856f140d365646087f30d2a35fc1568b03118e1e4445f880507ae0e146c3842506c60d8461582d3052a06dc05d856f026a24ec3e087c30f021f946c5822a97eb25544a48bf512c9364e3738a0295ef04d457b822a9b231b845024d8f86a60d244c34d8d8e3a1c6c14b8cec9b17148c31287ae9b1302fc66d8b5105a536161eb8d850ead361e1c281a3084d361646087f31afe22fc40282ad07ae0e141b1836118560b4c04e81b71b0704d43e087cf03b1360628f87ae9aff0ab41c78d7d81820b4a6bdc017002600f26bcc2d302ae0d8a266c6a1099a1a8a6bbc7bf0fc208ac1b3809d026935d631686d10cad352639986810d0e15a42ba8a45144e35244cd4d738356186a6b8c7b5018535be3f982d31adb02d42a04d29918e1e4445f880511821fcc15683d7070a34a26b5c2750f5135a62838c429acf1a244d64d658dc22a0a6b1c68b1ac31b9c51b4d3d866a1a561568d3c8c4f0b1439742938aba156c240847d0c0e02040f24253888622fc40f88c70446189c25084a50d2a1df43bd879b14ea0e340eb829304a5357e54b81aa9abb175406f855a9ab714bc3c04d59841633f26abc5751306355607c8af89aa7340c4d08733162a25126a8c96f12662a8a6a7c8b1119a26741a589e49a9b03e42ad4d4b8c4a089e2968834837f2b34156861f106a14bc2968d4b0cca1bcc3d58781044e07540df4d4b83de07ac53c4c27984e1cca6a4c46315f211ec2a18111092d351e53f8af916aa143c0ce86069a8b195432882630059350e14f84249a830d1c69fc0f9061d34f61c68d3b83ae0b4269cc29f116134de01a82ad160607ac105878118560e3c3cf4d358f5e160c2c28d250c421324276812d09560f1c3cd4d33900e213411183609a631e444634d2f928a0f8c18d81f1178e33f2696c3e3156d34ae14f832d084934a6169836319b6109c0aa809d02fa04d406187b70f81349e1f182f69a4b187c37888351a4722fc3a94d218c561a2c33b4d1f81a2151a68ec45d089d346e31586509a330f9c1f28aa29a2f1cb4187496982622a62424c969002e004c00a88489a2b0a7c4544d1388a6002c4114d11855a20d2687c7bb0f55343616181e49a17251441a88be9a13270c2eb89c09a0f288c37e8a209a0b341419d8331133d34164d283351379340e6818329066a26e2681c99f063e268267fccff1a0228ac2f38a1e9a03176c2ef8a1c99ff28fc51485d7146933f615982f499f708bc35b4cf9947616945184cf78bfa17fc00b4cf58a02142c24c4cf387a20e2c2124c75847a31d2678c9ad19df15a44d44ced8a2e14545514ceb9446288436f86a099d303541db82e699cf339c4d0833f130d339e195832913053396143828b03a1338e0ff867e99c327844fa894514a1337e04285070d7622f411f4cdd8a16141c2274cbd807e00ec2ae4103833a040a636c1a90c352ea630f8ba898d728e42d28a2e94ab2d1c52a4c6387ae0f8c4e94b478eae25146364b41928a2ecc4ef4ae38dbe1a7a52ac9e716e627424a2c3e30ead25062878713127b02043044605857a1cba300c6050106180249cc07f00f6182249ac6390e5d24262b68908926318d433b492d95c628e2494c2bd0e5e071c17244918a86150427185d102e212440924925924a26841918982924b0ce41908986922318b422e84bf0a8a1acc45e859b0d9e29522b6c911143e15b44c94915803a073c26086ba9133226448a873a9243233c2e8853e923b00bc22e88fa919f150c0ba853e87970f2c2de88ce923303f418749158e7a0e444e285a5138524462b48575131d24364478569003d242651d8a250ad62662481c9c5138215a44e548fb8596))) (q (q (ReplayFast.packedGroup 6 0x3b451e89ad14760cd414985d5037e264c2378cff1a9a276c70887c688df26b451e8579188106fe2ea8a3b066a11bc67f81bf13b60f8c3e3ca7f1a5a28da0dfc5d508de28ac2f685eb14760cd4479896b11e224bc53f8a370d0e1ccc44e88a3037e28e42ac855b08e603f465e865f8586132e31d872e88df041c2df835f8b2e0c2670e8540852728ec4d6833512da23cc4b588f1125e14c41ae89450eae1d4c4ed83cf07ce0f941eb86dd14021a245d986ed0dce1ccc51c8dfd0f5628dc44e889b10522d3c40f883d1a7a0c244c9834711d637c45158a1f0a4e0d7c149838f825a16121afc5270f6a0ab43bf846f05a60d7c2c284cb0b150c2651b896d11e60d7408388db14fe3882076c27b055a0d7432f89450eae1d4c1e783e707ca0f5c36e88a5149e23f447f8979127625dc6708a0717661bb43738a491bfa290c319830913320d1c4758a311be22894293838f01da091462e872f0a7e0b141618455111911be0618009013611bc2aa41ab855a2d3c40f82d70186002409884ab0b1503b629387a10f8e1eac41487bb03561dfc42e885b0b4621043d7881f0b061614221813108de03b42aa438f855a054c2d3838f025a2a2c2c286b510a608843f5836691d718cc2df8b1f11d61cbc16282c31c3623da184c35d19c21d4c3738a4317662924319897911fe1b7408388db1c421cbc16282c3061223da710c107121123ae31985bf0e5e165416282c3097e23da46dc63311b6180439782c5058623ac47b48db8c6616fc39782c5058623dc25f859b1c3a236a452c8a50edd33be2b48a26914b197c3a986dd0eae0f5c1e7894504f60d7445289a1134a2ecc37389b1135e15d44c183471c4235346774e2191a638846f886009c4318cc469894d0b7e2c7c39782c50586214470dccdf097e18246e4c1990b350c262408561061219fa475ccdf0902181c465c19d0ab9229613d865f0eae0f3c3a9894506ba0cd447585750d121bb43ba8733113a22945a7878d160a34f470686011196312c710838f1b92251c70d89529b930f5c1f283e7079e37f43d087c7035635cc4ec89910b3e3722710c335182935ce6768d729197232c48589171c370d1c6f84e0d8b7e29726dec7a10f8d23ae32f827b1c1a15d44a283351b7a1a24399889d114a2d3c40f878d1a7a23ac4a389531a9a386a475cb050ea61b9c3768bb30dba1d5c1eb83e507ce25146fe87a10f8e15a44758a7f13ba35344ca48eb92ca288c5108a1d11d618cc0d581530b4e04b45458587093a1aca0d5cced0efe06ac2d1861a9b7b242c48b8d4d1b79387e0fe830c9c3b059c054802a9c3715a44b14e0d866a0ab41ae8e0c9b7b36f44934e0d8d121ccc44e8b4f14b1197e13d85d50bbe197c5278a251b3638343aa4e1982ce151270bc2ad070a336c1b18805102d371e2ed8a310bbe28942ea8dc70636296470acb4f1ab9383e0f88a429b3717542ed8a310b7e165c2ef8a2507c6371c4f081070ab6366c2a0465f8aea197a6cdc0fd02ce00aa32fc5df0baa09ec32f89b51336289c19a8d4d14fe278c52283e31a5b1a1c0f88733152633f232fc5df0bb61754156835d188226ac6f089a9130629646a68a7f0fde1fdc4d089af1522229c1f18a830cbe0bd2620c33511c61754156835d113a226c5a78a9114b233fc4c88d4d14fe27646968a2c94b316fc620853f0a82165c2ca80b502ce02a40a4844709ae0b4c04180750706130c545874c85270ab46cd427b84f628ec5088e0f128a1d5c3a983cf07ae2804373857313b628dc4b688f306ba264c1a38a5901f22c7c187831315d60b14149888e9c1f28442b98e0e9c271a345aa4e1187c635344ed4e0f932617547078a109ad70ab4169836306c202ec0c48d6a9c1f29646a689db15061b9c53f8a369c13176c507856f1461381e366874c9b370e3c65844d389a61dfa687c7e1045509ee1ae8d9b04f6251467086298ade275213dce071c12177c2f085e3055a383c4af8923142e275419a83e31506238c44e889b1522343c17b8cfd04f6001c00480a503e229d441a86e10c51383e2ef85d50ade27845128a831c1b1b9c53f8a429b3738246cd4e0b8d9a195a704c5710aea285a54fc2ad071e2a7a6c4c2ad1b11381e4d98dc18ade269a6cfc8a3159a19aa6cdcdc10ea6366c4c686e71426355452b4d9b8eae0f5c1e7835d1b352c7e07c830f06262bac162820311f6367c2408b1e9c0b088435a4dc18baa177c6e08e038baa38062b78a571a9a26626cdc56f1b3537fe2858df487270e4c39e824906c137f61f383e514e9365e1eb8df691af235c6cb89029bf71a043438ded138d37e62ea8d4c9bef0e2c0d484269beb25440098017002a21926f9ccfd137137c607c8313061e0b0c162829311f5221e2d888869bdf0b4c05a8c17181537b63158b5a9a8f18ac6a34dc9868e37226f5c5a50bb6302c5bf87569bd31b9c5094907895620cc02989070015379e0c280a3026930561568c14982f167c2a04b07830e36e242aca1b055a0e4460b8de714351ea64b588f1125e0ab41c88855116622b43f9880316260b4c1b187550eae2d0c0ab809d0dde06243d44855855a0e44605873d09a62c1c2dd815b02c60d8c403c2d30fe6201a2ddc5bb0f0e21526f3cc0b1bcb167c52e4de3802a21426f0cd03066e37444c14ddf80de08aa6eec2d7013a030a6edc5f70be6) (ReplayFast.packedGroup 6 0x1a541698c2b06c60d8404e815703aa2bda10fc98b13fa353463786e7043d06fe15681bf0ead09ee13d88c70f2222942b889fa84f70ccc15681bf0eae2d5c3aa85d50dce087c6c48a0d14261a3c61a421f93fa29fc50141bf87ae318c4fd88e112b6247c23785d50bc2177c3a88dfd13fa156c2ac80fd08ce11cc23d8895140606d416186851b521cbc30e8b2481db0ab42988293043e24fc4808a330bb603b450483d7070a0cb43ab88c1117e231c3f988050f2230ac169869506c20d8c452842503aa04b409882950f6503b60058293043e28cc58085db01da23043fe8333055a09ec1f182f71a5e037c07288ea81db176c4a2875301da06fa17fc333153e1a543bf421f80160bfc42d88c70f22087c57fc3d715fb0e14695421f8eda23043f987fd055a27fc4c585db11b6318c4e9831b05ee0bd4697869501be07a450185db123e256c47088bf103e230457c89fd0a4e1ebc1c7821e91b70d2c5b747b381861ecc3ef877b1a9608aa42dc2ff055a216c1eb8385065a0a7c3ab84250baa176c67f88191322156c3fe8d4d01be0bdc4ec485b80161db417f835d13fe262c2ed875310b6295227dc3d70ead0bfe005876d020e236c4638791114a25740228afd0dce0bfc27d4afd8d22231c3c888a5118630044608bc3163e2bfc35e8ded1406118c32884970c3a2bf257fc71b0a262bfa17fc76d0dba1b8437382ff14092c7e3428a0308c618ac24d8651092e138447fc4ff01ad236e199876d11fe236c63148ff855a1d5c3aa8b430bb6178c495896713fe0e144528e170dde20643d087f30f862a7c16980b70269236e3b683d713fe176c237cbb30ea6281436e86e705ff280c61086330e6a19e417f872e8527002c298857908de383446d88c105261ff450488ff1603266c52cc35316dd23fe15683330c4a278c17b82f501be03940f888eb944e2be452248db96ae289c3ab85d50eaa1b9c53f8a4490b71b9c255c34b095513ee1aa84ab9842280a251c5d50b2d0e36156838d1b9511be00583d707c63834504827b81da2dba0dfc6e718422912086c55b0ab21cdc07e835f0b8200ac2438542821737242ca40ed86921db44f1400b8016014639c876e801703b44608b45001626b40df8a3a801703b4085810d1366293c50b846f062e0c6c196833313c2380c4cc8a07142e25dc49d88fd1366230c60088bf103e23045e182ad0946290c34286e714ae09ec51885210b4220d469285830b0a13ec31186210262014414d800b0e4220cc28a84aa8fd7195c3e3c8ab0d71128e50b8977127623f44d988bf103e0ab42518a310a42168441a838f0b06161430e849d026204bc1298a490d9a1ae434685a79156194a251c999140e0d7452b897911fe169c6ed8b1e88df042c076810d142e25dc49d88fd149e26cc45f881f11821fcc15686951afe11bc7048a310a4216842b888350b06161430e849d026204bc1298a490d9a1ae445586530eea107c27d868d148511be07688c10216043450b89b3149e1ff4156846f0baa177c5128571133238044f084a307c6383c17a45a781f20d1c4bc88ff0b4e2c7c2b08ae706220fec6ce45a781f20b14161856109022232237c9b3142e15e46ca88c1178611bc5218d2f0dce27842b8899914ae09ee1a389b314861a1407c827b0c3a187c52486cd0e5e0b14161888d153a22ac22b865684f725e4331866508ce079c2b08311062617dc2f982c505860fec13d446f942e23043fe82ad0ae226642518a5684f7005c446410d91822d140df8dc0821703b446087f3055a0d7408585d50bb604344d98a4f1462366c6e3833314b1043607688c1168a043423789b4821b03b4460810b0bb617543f982ad06ba09ec6f08a591355042e07688c10fe60ab43e387eb1366293c47f89791462042c0868a431a5e27842d38245071a075c62e8d6d05ad169e4cc8977127623f452788c3180222fc40f880511822f0c3ba841f0d0a1b9c2d38d25106a0e3c27d8a490c4618842cf85a30f361e8c703877b10f61b2c1c181311b1a0f9c1b145a78e4a149c3318a2508ce29b227dc8c50f1a22fc40f88c1106a0e3c2c28d350c461884098812f1abe186a086c10b133223043fe82ad021a289425189b3063635544f044a395f23554475410d9462149c086438f8b4e0e3a10fc527118a1e3445f881f11821ff446183e305ea0bdc0f6854d01d203ac676821f0b46160c6b98443152d087e3bf879b14ea1dec37684a309f5043645f82ad106a1874346885a821728c44bb88fd136623143c688bf103e23045e187f30fb20ab408383330d2a236c52186850dce388452e859f0b921d1c58082d5016e0434085821b043e186c69a85170a5a34da580c1d308c6150c32b802b0c3a029c580866291b725e4083804511b63882475c0df1a4e278246dcaf914fe0674303868d19e922961eb838519b51fae3e380ed11822d143f589b5066a1ccc2b486810d0e289c6a38a448fd703b44608b450f8e15d43f5835d04f6234c3ba88a5135e1a0c5358d53062e15a44d48d4d01f237c42ae83fd0a16181a452c8a51aa615a46ab89a8914b234c4a6868108c618ac5c8865104c61d1c36b8d1f00c509ee13d80ec90b7118c5bd47eb93060cd4399856d0d021a1c6a389948f8f03b44608b451c1a26d4527846f866a3522149c32d1a5109ee4608b45037f0cd447140ed84f6)) (q (ReplayFast.packedGroup 6 0x1cf436486bf1a3229543d189b10dda1fb431682a10e5e1c8416282c3123a1a046a240bd91a61d4c5d986dd0dce26c44d786330e5e0b14161891111f502de076800b016e08446f58391055a02f417f85d50bc617842ef84910b62302c45988ad16561ff458987550d36127c4b1835f0636357234dc033006a242c49382fd1a9a245a24fc2ad115a200c1b0827506c622cc3f98b0100e61e8453a87e70f861a6c2928da9026a07546db4491817a0bfc2ef85d51bd6283c6e1831b1af2374a17fc391055a1d5c46088bf118a1fcc59588050f1a2c046058cb90e7a0d8c1c982ff0b6616c435e879f0f6e1afc50a862d0446074c6ee42238d22194a05ecdeb07220ab41118757017a16c410a838d94e2302a05ec33309220ab405e8deb11ca248c6ea42238666124415680bd0722230445f87f3165620145808af50d2a302c39e836306c207542d986bf0f4636e43f38dde84231ce41088772842b0ccc416421187c6088c2ea85df071a211c6e1835f0fca0ab41c88c0b11661fcc4568803116a21dc600875110b6084410a86c90536183c38f4215855a302c456880307220f9c06085e11bfa1efc2ed80bb026a0d9c45987f3160222d443b849f037a14cc3d7421185ae0854108860f0e41216e15683911602176c57a82d30d2a35fc0ea80bb093d211e2d88dc2871b0e44156833309220e3449185b1017e302c3faca7105a512462b8895e871b0ab419980bd0bb60e441c68c0b116622d445687f310ee200c5808af505a61a5457b438d855a0ccc05e87510bc216cc2d8860d11ca1fd2111c3e30446216a17fc95f0b622402111c3e307220ab41998223116622b43f98b1305a61d4c05f89d506921b9c6108a1284470ab419980bd07ca0e44605873d0b6616c42d288e512be248c35f86c91a321e8c37687e70ea6230445f87f3100a2bd458388ea816f03b439c8773001603b41c88739055a088c2ea85db016e33fc17f88a513221cdc6a6849113b202d41f1831b1c2a0b4a17fc5db12ce24ac47685e10bc60ab419980bd1baa0f8c3a888991bfa276445988b506921fcc6008cb705fe1a543638d8c816f177c2f185db07220ab405b8847071a0c6c6eb8d79116622b43f987fd10060b4c17b8363013a03bc5978de6871b177c2f085e30bb617541c882ad06be1f943058c0b116622b43f9880316260d8c1b087550dde1b8403987a10fce1f0c1c68135009a055c11581d505ad0e36003809d071a08aa423c5df0bc2178c2ea85310e620f8c1af87e5108d2c06011802505ad211e1f28789108e15da3f2c90b122e3534493435f928e254c6a68962816f178c2ed8391055a0ccc05e835f1bae22cc45687f310060b4c57a869506c60d8405b81d5026a1f0c3f28b130eaa1bbc370822a86bf0ccc15680bd083e0e441f1835f0c16302c45988b5115a1fcc600887710062c0c1698af50d2a02dc0ea8dc50ea20f942f185db14aa127c0468cb70e411fd66fe8d1905fe0a6c36487f518021c7a1afc3e3055a0ccc05e81070bb617541c883491896245c46c895312aa0d7c2cf85bd0b82302c03188b3116a22b412287f310ee200c1698af515ef02dc0ea849e953f21042aa4901811e022c30d489986ba302c65c88990b66169436488ed12ce3462452cd8f06a60f8c6f589908447002c0768223114a22fc595890116dd29560478cec92030c5c6c783e31add23ae1b381d5045522964a2885b9b1e2dba111c0ed07220ab41998223118222fc3f98b2b1bdd11be05a8c168447002c2b587530dba251437386251682275c4ee81bf8c5a094a076c00b055a03b44da894b121e1db44d283d7070a06fc4d382230baa176c2f085df135211bc4c18d4d0ab6268406f83191aba0bdc5a78805187635fc6b588c70ea911be1978d8884471db44d2838507ae243c468894b055a1d5c46088bf100a207c1b0822108de26ac29085a10f5e160c111861d093a26c436686b888df26941eb8757118e1e4445289830af211bc18c87b288df0ab41c283d70eae22fc4028361118e1e4446087f31856361c1238d84837f03b44da835d037e17542ed85df135626a42df855b0b2e15040ca80ad1c3a03440a441bf8a6203b400589b50eda26941eb890f11a21d5c46088bf118e1fcc3c888a5130606fc4d5846f0f67236c4d0446f855a0e141eb880506c604c4096836106322f2c61582d304e206ec12387b2837f231c3c888a513060ab41c283d7117e20141b181270a6215e42df8d290b36165c2a0853f0632111c28380c71886268432f885081db002c07681bf143211bc3b944ab86961cda237c57116010a4e1a98c2084f7158c51342538d1e2d520dfc2ad0eda06fc12983d7070a0cb414f84251032205c40a87f3100a2c4c1698c2b0d2a0d8c3ab87551686055c0ea81890bb61bbc370892b12ce35dc53a4253855a27ec4ff88e112b6247c2ed85210b4209ec46088bf0f5e207c30e838f0b06161424e8131025e094c50286cd0d22169c35c427b8bb60d743a98a550ae21b9c255898a843f0d2c61041bf84f606fc463879115fe23043fe82ad13f6262c10f85d50bbe27f46a6855b18c6274c06f831b05ed087e1498b7d11821ff4156821f13a634bc17b8a0301be2be42b189fc8527318c10fc8db131506fe2bc82ad037e17542f185df043e0f5c1c2832d053e1d5421286ef0dc2206440b87f3100a) (q (ReplayFast.packedGroup 6 0x2c961df83c100c52c7e61d872a95ef098457b4b07827e166a580c44505492bde0b483cc95db0dec12c838095ab0e2c68a4aa18e362c3c399427184e206ec1144a7197d60dfc1428cba923b0a7c344872092230e740d2842c920b1c9c1684901868a0d0c48448eb88120de246fc96d002a004c44748d7868a0c32469c34d0f6123462fe87070ec922960ca8100913315042a18177166d216e6748aec90ab187c5504847802a005c01d48338bd61be2416c5eb0ea5201e29085848fef2b5416947ed836e091c11547e58aca269a3dbc0bb0f011ea631087ae8a6f14dc169479d915a20242c147958d12238c584821c8d371a046564697865e20b22ddc75317661b9c52045a7906e010a2bfc08f011a1c8229ac6d71661127e3d384918f2a00821c4c61f10690a863158e12837f0cd41968a0682b71854213405180a206fc39c815b139e27144cf8773071217542ef89c10ab2156c233847b08ee11cc4e386850dce12443aa88c1178619ac0f882a089230f3c1f189b9069203fc07e8df510ca0b0c70f4389837e1ce43b9815b00a2273c1c4899e87cf1b2439e438987121d5c46087fd0c4a26e424889c703e20f9c5b744918566308418b835305ee261406f80e515f227021f3c317069237ca1c4c3e3054318944dc405180a206fe0ad89cf138a267c4e681bf0eda26f41eb82a10baa177c4e0829f0ab2119c23d89c70d0a1b9c3aa88c1118e2f0c3c8866b07ca07c446f8b6e854326f44e28b7d07ae1d5c4638791133e0a7c21581a3084a0e1c1c483e51186300446087fd0fb2253c48988d505420f9c4df849107ae1a144e38c2111be0acc17b80df15f2158c4e043e7853e253c48988d507ce1246390851719da1dfc3cb8021043a07b40f788df1842271a1f3c29f129e244c46a8685138e30840c488df0d7a0acc5e5871f03da33b21f2c339035210aa0dfc15b139a27144e581bf072715bc4df435f83e233f217fc62303d61992150c6dd0dc21b9c4e489c704eb18cc366868d0b4e1ad20dfc15b1396267c1ae81bf062e3414681833f130a240c46b8d4d01f20ff41fd8dff0ab906fe0ad89cf133e272c4e28a5d0b7e1d1c4e18dfb0bb61ccc44d8b130ea61b9c0c489c6837b15d44e241898d1a37b20adc00b02b626dc0c48a5116fa28fc0de87f71172302c2cf85b114ba286a0dec9b7031229441c88a3f055a2bd40df8a1b0b620854605899d116622e43fe879116de0d4c1a581bd141506fe1c88c14837b27940de83d11ab1062651f83350ade21520adc00b147e294c0ad89b70eda282c14f8385031206fc50d89b70eda282c14f832d070a0ab410a899d0ac606f4514881916de1ff41a589e507a20bdc45480df15f2291a0dfc9b70eda282c14f8385037e06265a78817031106fe4db876d14160cb41c28c14837b26dc0c4cd4f16dd056e0058a3f14a2056c2b78a1a82b7002c5288a5302b6002c4ce89b7066a1a24399889d169e28fc48282ad14ba1d1c23185691452150c05a80c705aa074c32b862f0c6232f20adc00b016e2942086c26d043903b62df8540817b03442a040b78aea28fa037cdbd0359002e05b800b017a28f44d6896b11e224bc3b981bf021a2844037875716861d54377815b13260d4c076415b87220ab419982150fde1fdc40188b906c6302c0c485ab1b6901be508839112d623c415688c1117e1fcc595880518161cf41b18361072616ac2db85b90d7a1afc3c387a314721f0c3f3862d0446074c16b80bb0a6a04d43d7806f026306f434b410d826217540ad831706660c6c4c989db1a9a1cdc67f810d115a2c4c6b18754821b0e441ae8c0b0e7a167c086854107fa031c06881490b2d056e098853107220ab43d4857919fe056c60588ad16562c4c6ae875513b6358c0d5c3490e6d056e156859f0afa15041b180b5100d04c6298839112d623c449782ad0eae230445f87f316562014605873d07260d8c1b086bd0d8e1afc0ad85bb0f3e1e8c0298a390f3604c42bf87b70fce20cc31687af037a08ac3bd80710c4228dc345865303a62bd419981aa84231b1c38d410d8d7e043451c41bf801602dc05e877307c618944ed410d8c5a150429f872f018e0b0c48e40ed8dce308451b40bd935a25ac49782ad06ba1db450083d7070a0cb46328819102e20543f9880516261a54615836306c21d5c5a1875503aa062413a8a750dc2343a05bc00b01da02dc05e89a70b62302c4568b13021a2d5c3aa89a90dba1b8437389b1037e26ba086c3e3134204342ea85df135235340fdc571130504363a98bb30dba1b9c4d889af0c66094c2b189a8817b02dc07680bd1bd6243c468894b055a04343ab8b5716861d542ea85e313521bbc37086e70ab2156c3d589b1135e120406f87d10c661cbc0578851036a0b0c0fd89a105fa1e7459587fa821b23444a58391055a230445f87f3165620146058cb90e7a0d8c1b083930b3e16cc35f879f0f0e1e8c3e787c30fce043409a8007013a076416b410d80de08ac2a081b71b9d02f600580b701da0e441f183d7134226941a4810d1306374405e410d816e002c1eb89a507c626841a480ed020e08442ea85db0bbe26ac08689a884230f5c4d283e313420d241c880bd817a302c4568b130ea61b9c61089ae817b0f8c4d083d707ca0f9c1e7890f11a2252c1ae859f0b6616d42d289ab017a22fc4618b2b1802) (ReplayFast.packedGroup 6 0x72c10247f992b22ff41c8859b0ff22542720cc0f0e721d3c3b74b1d83ce2c7271fc66b0556343e687886e9c7b35bc02d4e3b875e1d3271bce37129138e606985449c6f25b42b78c311bd625823fcc643097e1fe271ac2ab05f138ce40f85829c63006c0154e2f8b621cea716c96d0aea35544a44e2b8c861cba46bc2b911ad21ae0f8886a9c53176c5b94e278ae225b2712c39905560b4a711c7130d6938861f38aa29c3f024c0488055024a048c05380da9c370d446104e17864a0bea42dc29910b53856364829d0e3934361878d0d06252bee57d841a9c2707841754e1187161cf2707c4ef09f21c6a705c4bf0b29382614f842c854b11341524e03849a1092617c6170859190e617896d0c8620064008978985f18fc3218979186230ba700c14706fd37f66fe8964985f14fc6174dff8ade25b26fec07700ea01e42fa88490b4a25b2400cc0717dd190e400864314ba25826fdcd6f084d37ce2d886ae8c87190c4b64df1828e166a321c62d12ea190c4be86910c5625c436f8097012216c435788b309322f0c233894d0c3a1a1433146438d221cdc18b862d12ea18ac4b8862f1002187404b809100f21db43b3895d12da26044a68685053e126c24c864308ce0a943a68bad0a920e0c4378791084a22c41ee8bf49bdf220c59586ae852f327c102427d87d21bbc14b81ed04f937b60928123014e04126f5c0d30a813786367845b0d6614342274ddf875e323a2a8c7290aa137764e889f9187a27ca6edc3111af20c3a6ebc23d0d71374617482e502e637426eac2bb05ca0eb61d583ad00c5374e15e863105d20b94329865502e613946e8c26500c5373e16382c91125372e1a88044918b1fa44624dc98c62195a6e3c4e702ee018a6adc52d1ab5371615d8b30844b08943514dc392aa00540098017112536e631786311125182e6dc860b0e7d36e645c87910c22109a137c2bd057e2fa20c1c7551686060c1378a74982f305c2cb4db585560c6417a4da98dbe27226bdc99f138e26e44de8d1513750d7e510835f13d5216e14e8aa2801b003442d4b25801a2c92423c00d108d14d6006853496f700345bd4899801a226263ac00d1af531760068c7480fb003403e4939801a24e21e5c00d079501ee006807a8077003401d48fb801a23ea03fc00d00fd00f6006803c807f003401f48f7801a23da62ac00d18b92ac60068c54877700341dd4aaf801a2aba556c00d1561018e0068062955300345544a8b801a2a2a431c00d15590b760bb816b06f900a600682dd0052021c29a8be9003e150406888630ad6223a65ec5e70ea50b763a3802980522fa416e801e97d3003465e42dd801a0b742e4807b0b8e1db40d9888f00fe035c2df803b007e00e45f4811d0ad6218a16ec74d1b521d9c0068889010e150429f817305ba117c03188650762002c4254da98e9a36a444a8db5111936de26b84c09b6b0034396803d007e150416e8db510ca2d3c198889d14d636dc3994db587060aa405a82dd10ca0cc41694da9801a0ee42178437075223ea68cc169029100a6014888c91e7003401e803b1a3223cc15c831091e700343b4876d111a223c1dc807b00fa01fc6d4841d11e61d346da8607111a003401d803f1b712fa60ba8be90b9936f612b823e9b6f1a0433d885691e734643b488890eda22341dc88f31b6e0b926dcc561121936de0068d190ed222243b6888d077201f404388f304c60b9c29a809502da10ea6d4c00d1a321db4446888f0772021c15d87b105ce36a43a686cd14e2059c29a4da9801a0aec03d808702ea36d40a5837f04ae31746d44db58b7e36a62b788969a33223c3b68d1898bf05ac0a54c4b863e0aac62f873291e7003415c88930e5a1d3c366887f00fa01fc38886e111ee215c30f8683167221423a2c0d7092900a60068cbd121900462f883e10eb5003e1cc8744801b0044007800d189600a4479438d871a2bd2632c6330e0231926cec5e71765366e07f83149b2b17bc37c4d4983ca0a2c6a44d8f8de21d526c4c5951b0f143c3594d858e0617e43b241838302060c3ab4d7d868e03e459d48f391e622326bcc28903c935de14f839918f935ce39e8d6f9656205a457c8af0e6535b60f383149ad71b7c38e426b84ee09ac2124d638c5a382a6afc2b70a4a20d26aec3af05d535662d5873e9a770e5469d4d5788160de26a9c39505a2353e1258424974f08ec1c042f385560c6445988b90fe61ff43c882d1174e0bca6a5c81716562e626a4c2830d69351e146841a9a7b08ec20583809a6f0e641ee82ab0632230446387f30ffa1e4416882f51a6b082c697c399084934b6155831907b603ac17b4a9983ae2a62695c3971af929de18c83d114ed34a6370875480531a440144d278fea1cf237ac2050cfd13c637a87a6808713c4021418d87d60bdc0c6875687cf0e7c1f34c4b801e00340088c4a9a3322341a6857510c5343e61d82f899db1eb444d4b3983e20ca459c88e299c30ea41bc4cbb87460de265bc6df0c3e2f320afc42b02be1092479c56f11e5319611d86b49897312c44b48cd87ba0bd20c8c19f03320df202dc29f119900be0928121032206ca014c02f0052016c620c49711fe126a61ac76b00a130ae3d688ac982f141c2cd4c15832e104a5bdc6d10d9e018a5a0c1f10c420be40748780966f0d44598c0d305cd2cbe234846b14f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff43d7862110c13ae62128b5105a13ade1a5804495df0ec45774eb58d122a825f2c6f117ca2ea2759c6cf0d16348433c8e5103921aea758cb2b16153abe14f83e49d5b1db45134eab808a1252754c23900293a9e3b480509d4b22743994ced8c3e33b2751c37f032e052a750c3a7074a018a74fc68d012d3a763a68e9b87663a661d880629d2f12845514e0387e60c326a7c9a9067627f2128c2511c05093e1278d4e9d2b20146384dc78296018c0cb83b104620de21bac3751cb1015602a8dc69b9701546e54dd180aa37426eac0551ba9374e02a8dd2801b01540064b2580aa2c92423c055108d14d602a853496f701545bd489980aa226262ec05518b9005602a801480270154009401780aa005a67bc05519ed315602a8c54967b015459e43bb80aa0eea557c055155d146602a8518808b0154022420980aa0822031c05500c52aa602a8aa895170154545486380aa218a62fc37f06f2065c62f4e938a46149453d4a958d0e07c454a87329d2311e433e4e8f80aa01dc0098017002a00fc33e4e8d80aa17042de80629d17034c744c1710a813a1e1988a6a9d0b0ab41988ced99da29aa1e4c34301a60f22741c62f0c6222326ecc055002e3762623c0550bf217ec6234e8180aa315436d4e7f8e4e0be273ec9db03e228da1d6c05507590f2602a8b3105d200341308177079139ee132826305d939e66b78e109cef1a3c2494e75879e1d92739c05515161ad2738c05500c62abc25985949bc7015400b8de29cdf31e438d4e6d8a1239ae2ce8b0d0b2a39a60b58c749ccf276c2b789e09ccb102c1bc82870ec9398e396867b1262398614582049cbf0f743ad4e5d8d721acc143823e9097015400a8013002e212a72dc6b31cb61ada3dcc7b50f71396e31d8e59850a08fa72bc05508c629743288655119e139c13180629cab194432c8e538c6200b2728c50508961302727c0fd06293936384876498eb065463a4e4b8d7e2722724c19f1c8f065c2cb4e45827e0dfa0dec1bd1309390e0cd855a9c830cac4dc4e3781f601ea716c19b016538ae1f182b305f92f065e0873a9c4f01444dd4e1f8e762dfc5b94dff9b8626fa6fec1a314a9378611086a09baf2a945bf8e109b87158c4e24dbd84c20de26d9cb7f09f536a61a4830c9b4b26ec15989b89af713642614ba386322e8a6a8c51f1a7730ac39d4d1d86320cb44d04ce3937a26ec1c58d7a99bf16742ca816b029132de02e85d298eb02b40a44c6780aa004c4234c31946e303e2b88994910f36a44e344e9910e28442d58a2a8917122424584e89813301c2ce859502d6137c2e94c0789fa135406b4bef81ee156a5f1cdb317e12f762b8899a97af05cc1e64bd5870207240f24bad851a1c3a5c5c28b00ed2d4e07f855a967315c44c7407780aa01da597c0550bfe33dc00a80131b8600f401d83149303221c39d49198d0a32da005c2cd001512b631c84ac8e1b0b1448c470b80aa059c03145cf8e16021438645cb8b96017c2e7497d8e9e01424bcc687167125c601b8b2e92db0b34028400b8e9e002a256c4ad1bc12456396891492cb23d46a84961865a34ea4aec50f19bd255630f8bac929b18dc67148eb8c76375a124c2c111d504c61248130929318bc68e48a585063692400c1c31b7919c605688a48c87125c27f849a812f2e2c048c0550026005c00a88f680f301545a94077802a31d203ac27b143101564b680550d2219c44bc405580aa25b46038979181e236c5ea896080ab25b4400895512da257402a897d181e258404b80910ac612644b2846708f625c43b3894d13021a140f883dd0dce319a02ac95d00f201dc03a8be31bea25b4321805507321af4604865312c2074c2d8894912aa2d744ac494980aa1af460489611c4e25244b688db17b925765f78979181e25844ae896d17ae0d4c5ea4bd797de2f5a603cdff180e2582604c64316b52fbe4b68671981225943388bee97ff0d041ff830c8ce315243388a5c97eb0f8c67e4be392da2f8c4bc8c0f12c215c45b8894897c725b42ba8e36956300640f08ab092eb0e644acc31917c522be163872e8ff3177c5d947438582102418642f3857203e41a1831080af006401540559c56015c4b0896d00aa2f72049c3911a4d0156154805712c225b42d8807700ea01e402a80ab059202bc15f82c512b237d44aa83910e8622cc3f98093129202fc18e82d28127024c048811c80ab1a444b6805712c216c402a82bb12b21cec45c8791115a2c4c15c895500ee0af4102894d0c86021c4ae876b13022a0c36e86e70cf225c2043c38b00b501564b6805712c22f5402b805501b601e403b80751bea25344b0896d0b62024c04887f91c3e0d4c4ae8399001e04744aa8097012201d406f810505e60f444ac82c7010e115c23984948ff3041c4b682ef0ac62fd237cc5e10df11dc61cc87708aa30e4439e405797fe303c4bc805712e225b44a688af12aa0ca4399889b1522228c566889d165607c4321807700ea01e439e873b0e5e167c2d282a910920bd41e787f912ea187c5d483890cca19a44c085510dba37f43b247f98c861cbc3fc82c9058e36ec04348af8c861cbc03b807500f20b0415c89591bea0cd41c888ae80af303c02b8979186238b452f405985822da202bc7391c822604721805700b21bf436d81889c8701dc321872f12a22ff6346867892a3) (ReplayFast.packedGroup 6 0x67c7bf869108ae3e5c7b64f9b8d6a0dc45b44f99875a0baa7cbcf7f17d13e5619287329f271a3c3894e4788c6391a7c8c8bf0ea9391e20c863f1e8e074466a895d0d22067c00980171eca3db266ac4190c7e3d1c0e88e0b090e1a447238cd50076157c7b64cd599aa004a7c7c28d19f6396a7afc3b1076611840314419883218fc7af8ef29f1b224c444887f10a23d1442b4f8b978a363a7c4cab91ed616527bfc0130a0e37c27b6c88d112e159400f441988c61062771c9f51492293c77189ca86b30afc1ac400d85720d0400682e488331a4420c4f598e7e16c46548a149e83227444d8b2b16261d5c4fc8f7f14a510667ac8f8903a20f3c7b684190baa1a0479d8f1d11360144589875713f110667ac8f411f1210740428c4308321934217843105da3cfc2cd4f6d8c7e3db26eec9f11bba268a7c4c69108323d040e88f811f06295a7c3ceb10aca225a7c2c71101213e0e1fd8f649f033c8452b4daf9b5e273a7bfca4d1dc6273a7acc41903a23d642328ef31e823cfc20c83ff0c9a18fc0e8872f01620b2c1da843105d93d66200863f1eb10d7e4eb835f13513dee51b8a3913b63d744d64f6f876a0baa7accf411eda17e42fa801700263d6220ccf410c7e3dbc20a8419010a310c7bd874d0b3605a431381489efb34143994f7b9ede1dca7bcc9eb001627027bbc6bf14993dbe3b08f6e9e83020c6218f409eeb0ab41c283629ee701444fc4b05960a23727b8c08508253dbe31f81d11edb1cbc2cb859501623dae621844700fd3da615c82e89ecf279418f89ce9ecb17cc00b801317d13d8e1d4874c9ec32fa449c4f5f86e61cba7aec1f110a93d6e15c8b8c9eb3225c00f856311bd3d5e02889e89e7f02a479f4f558a3e24627a9c0511ea327a47a7c9ef159315c44c44ab5943215bc51e41d1956a392400a8ac90c6219340e84ac9956a392400a8f4f1592020400c85411e7e3bca7a7c63b1e8d2b2655a8ac90c6219347a681d1002a05140cf8599188608f435a868d0e2507461638289046e07427a6c40b081a00527a2cd8f178a30f2564c63f156a121c340864d0d1a1a447a28c431e8e00540cf8f47002a066c5644f4b80a23c744fa4f498eae1d543738f109e8f0a3414286b49e8b0f3c2ca85d5033e005403c828503a20aa415e82c31e863d143ab88c1168a3c744be89f49e8b26dc52889cf066a26dc5238a51152a27927a1c5f514ad3bd677a8a1a9e83067c0cb85989e7f059c0a44f058c623c1279ec05113ed3cee02889f49e0b0b0c3974ab5956a3c2c0418019182e05240b38540956b18c43268f050a0a141c1118ab49e7326bc4f88a0315fa271a090ca431366281c5248a4f053e1b7c35f8c7c81b70484091816d01b53cde30f86649e6b285430f8a129e67293c52589b513c62914798c6df1e5f187c4bc4f2d9cfa26b2791c3ff0eed3c16326863104463c2c5438f051e453cae1dd874c9e530ed4793c34105c93c964f5851f13d13c8e04180190b3205240b4874d0edd3c8624385589e3f293c51e857513353c7668187329e3718dc4574f19869a2cc26e6cdcd14913c5e2b78a129e2b07c45f24f1394a6289c2ef8a3c9e2328dc2ef8a209e1b3c345144f0f944e28642b3899a9e1b28fc2b18a1a9e1718c44574f09944a177c51d4f078e9a0ea43ba4f058be6295a780cf011e0a3216642898c9e0b158c781c56713253c0650f8b3914193bfe540873b13f616c45004efd827e05cc1bf4efb94f60bd2722c3ad1c893be60cd8195070104160ca80ad02093bde52285ab14593bd62b78a3e97c7187c5f14d5d85763572779cc171886166a1dbc063076a0eda778c4e307693bbe2b489d69ddb1bf43b24eeb8e5e0af415f803e9dab03dc6334dfd901e0fc24b4cdfd085504b609689689a870cec6a14e9f8512081203bc5ff00ed363653f8af90bfe17f463340778bfa01da597c62b1d3d2bae315868d1cad211e44e88a31656300465c83e71b1919d610085ff0bfa1d843ae866f165e1cb4048466f8bfe17f433782030cea1cb41618edf0cfd19d610183151daa155c4a6466f858a004c1018e4e8403080400c8ecf0cde103c2088cd08cdf3b3c16287650cea393a100c2010eca3b745758edf0ac1080620784110ebe0804668866f00fe18d467b830b0cfd19be423866e9dd30b0c03d4ee59dca0e02773c0f9068e0c4a772c28306291126224853e9dc70e446544ee18a86233c0154edb9d9e17fc76d4cf7802e11f467b4e918e0e3a4276fc481007d3b7607f8eba9db73b3c2fe80129dab366c18a8e4f1d763afc76a803a9b3710446cd4ed98732109a76bcb8b0cf53b2e24183fd07f63b2a76ac4810cfd3b4e1f9837a9da312742c14ecf81fa1582766c3fd00f20ae41a083fb18ce0c42765c01519a13b262ff80ff0cea1582763c4bf1cb93b166f083789d870a7c63e4cd18902120c009803e8403080431b80150e0e3342758c0170026005400f466f9d1e024433785609bef0e2c6fb8eb1102d3b0638187649d7f18dc31a803a9d7b2cac64d4ebb8e0e1c246334d2f83c6374432b4cf799ee158242cc4770abd1bde20487648503216430d409585020252278c6f709e1134e1a38b3a876f033c17343b5876e0ed4031424d8a8214fc0b984e500c5060e2cb8595027e12dc03141618732206445988c11a5e109c5408b99049a060c0b084d290c3)) (q (ReplayFast.packedGroup 6 0x376400a8f86a0cf118c80b84e3196d41964d381f113a941761fd82bb04ae41721b6cfb3046a164425e8f9715da0db41be5063807e00ec2af503f8b3a3e5c57682c91ed53c0e7818a1e9f33291c4db8a4d141627944fc8f5d159e313a7b0cea106f921963488457202e0744053903f0baa1a047b08f990d1a0b241638f4310c93d862c78e8d1f2e2bb41648f609f2f0b1c11883809ec32fa403e8f971ec134663a6859b02161cbc1b78d189eb33d646548a38a0c3143c3884bdd94322f7451e50178d22405a82fc9db0b62275281dd03b14713fee7508ffb00c536a61608da89d331d3422c8e98a0bb0eb41bc4e239766388a7fdc22d1ff5416e4f083dd140d29965329055864a0ca44d24e23940a2dcc4ef4d89821636247ed80168d630ddc35c45938e5a164c3584c91858e3242432c88d10ca215c44490550dce309a1b6c2c906da01f47115041858e410282cc51f1a49415e4ef83dd1409415601d803d062e0c7c1898892a0a705141c0505185921cba64ecbb30dc23272827c50b0a1e19fa826c72f20970b1c7c25049936e2794823c2ab12313396672870e9f0b01f403f807b1f09411650183dd13b9410e1cc8ca89c13281470489b0a08308f41c0503f814e0aec7cc503d85760e8c78c503b8b62285281cc8eb00fe40de3598fdb0e2540d62b18a20927b021449e5025a04a294a819cfe11bb540c64d08afd13a540be56086ae85fb2f1c17e502d9b4a3bcc621902b81063cfa814ca0513be290468a89b098073f6c6c48c02a04b27e452389b714162b544f24ffd93de27a47fbc56313d5029e34880a69fbb3f745094fe79fce289a7cecf9d14113f767ee8a448a9b0bac172835101b1029e340863f0c9a405c7fb84870d1a1d8c0538f3b14a2290c37389b313ea2abc27183bf0eea3ca44f08fc303e20f8c1598a831ffa23047bc87fd17860bf433580df0a9a157c51240a78b7e029c7facff51ead029e2e28aaf0b7e138c1df877514ae09bc81282e5062e0d3406c80a70abe17cc2fb858d00263f6c813c5d520163bd26d9cdb30fb540961378f6ea0471b9c5524c4f83e2313a810c73f1f4226ec5cc89e6a03f3e847f689baa03b34c4552501b9136229c589879118de268c4f389d107ba350a80bc7631fee405c3a6501989f6364c3a9501788c20eec3ba5015987a2f145415013942640462b78a36a01f1afc38e4fc393ea3f0c7a2500d94a2293452389b71e622792805cfb9184d40264f9800b1391401e056803a9f4701444f74121824227d47d18a4e9b4336844fc500593ee400e4f785b113d140064f883d714053c267848a509fff3f5c3a94ff580a23fd26c4c4bd1b113ff61178ffb8546099a6c3c4bd1b0d3fe60fe8d489fef1d8c3b74ff58ade27ba7f9c5970b3617e46214367931a269c69c89fa86c7280c70489ae84570d9c1b1827304553fc64f58fe718153fbe009813d1faa018a7f6c39913cd235658188d48ec7118c3b14feb93d6275c4fe835f87a20d7a7f4ca3910aa28da602ca1313aa30144d34fe7943e16c45064fdf9fbe27527f2c2b313c12536048894d11ed3f8e07489708fef1fdc3994fe1814e00ea7efc3d113f53f762d88a369fb71acc14386b89fb30c7c19b89869faf1b9c4f8894513b933ee3828cfa9fab1c1411786b49dd30b147744fd393aa15bc4ed4fd1857a2b627e7c9e707ba27427e6cda50a813f0631d8ea90d6936962ca8fc70b350da61b383691f4228241e889e2989331246d24b57944628e47e08b569f970f8c4ea4fc99de603b47e3c1991e7d3f1651d89990ae2285a7e1c3e313c13f064f983d714093e5e2fc85fb1f2d3efe00981489f7b29247ddca150ade28e27dcc6e70dc229027dbc5d50b393ed61a782e683a3074431f864d04453ece11a86b89f6315bc4d641d188c607427d7c41b19ab067c66a4fa98e5e0b241638be89f3318fc3974f65802a3d927c6c5f50ab10fee15d8f9883a307441fd86810c7e193434687631f193e6e7a382350d6a1ae425e87129f1b3e347d48f471ef23e6c25e8acb95961ae27cdcf470e263e6a7d4c3cf19a63d1478e88a311362b345898f7b0ade3ea27a2ca51149226cc5218f4513c13e9635f89de9f1b138c6ea8f8388621dd2669c3f30ee91d8e3b18a56952b1b7c6bb47638bea3c821fdc69103a21d8c1fd863f1e8e3e0c7468a95033e0f2c669850f1eca18227c1c1d10ec60fec31f8f470d1a3e047bcc58d0d66143c389476387f618fc0e887631f49338e67189cc9e9735bc39f47638b1a1d8c3594f4193ea302c4e54a9588c63e0220ec32915290fee22b83fa883328fc50d84158ae226721fdc4631f4a067c0e8864d0c7e138c11184870d1a1d841fd8aaf082a106452b4415882a10741dd8433050a099a1fdc19f0baa0f3c3408f8d1e823d5c79d8f4b0aca1ccc77a8d051ef23e0c1fd85f300293e361e7872f05720af415f8f8c9f5328547d48a1a9f5b302c7d5c6af13913ea66c78a1282eb05d40bb82ea9f4b118c7d24fa78d5e27ca7d2c64d0c7e088c7c04f2985723ca27d1c38b140d3da61a18f6899a708cc00a863b19a53e761c28f9c9f430e441c589bc9f3f2a544d14f9d93ee278c5048a451a2a26d27cbcc471edb005c00a80131219391e16182c500fd33be6778a3c99ab020c0cb8c430b39106639783070ab9074623184190c7e3d1c72381d119aa) (q (ReplayFast.packedGroup 6 0x35341798d3f0be617dc03c50bb917a415273dce7b1d1940368068a36a17329a4778845504dd3bc65348deb1de23c62811ca09204627da85bc16d02de0b9a85acc8904dd42ce163837ea1630a141bd50af855a1eb2856c22d06f1237e00b88dea15727ac15689c0a15327bc15689c4a14f0b041f990a59d4209da763c01d0c723b1a851c9f10fb6280a835c4b711d538b6164906b1c5a004a722c2bb1c8a018a850c5711331427e5768f7ea12f051c164906b16660e042fb823b0025317631d82c718b942464758c91096e3a82844c2c920d541ce20384051bb141567468182a04f18e425f9072a03703542a0500d8aea26527faca010aea262a7e1c2bb075a09da7c1cd4d1e393dbe2ba89469e8b15d44c44e678026378a13ccb250e9909de1bd8379027e399a136c2790eaa09b413b82188b6b17842f18a750efe16d41ce873e9ccf08d40314d43806e00d43344d2f955e060a2a7c4f70a9e11042364cc5866a427c3994b1781fa11cc01f464b80c234ba19ec33b067a260a21cc9fb0ade2802103c4390ede029c325862d0d9a081c32b84a31ee5192e21c876f0eea2c5c325900c962f10e47b984390ede1dd41038535027e2c5a31fc0cd0a89128e31f8d4288731dbc05384a3087218b43668657198a27d43ba8e6700a13cae7958774998b029c3b784390d9a18b432b84a30eea3314733c3b91a87078c5578e06998b1b3431688ab0d7212dc79585bf1fe918fe13086cd0c5a078459284b71cb910e631f876f08721dd432584a31e7518fe21c876f0c7e1dd4325c2b906820ee4172864b178b078c58acaaf0e9923ce2df853e8c7f128c3b78e0d1fe910e625186811f863314251876f014e1a0421c85350c961b641e0907511e63ee48488733162a18fa479c317212e339a31fcfb91506399a21ccfb908721d341c183b920362f1431f8c63118e1e4447990550e6523ce4d08d4313a510e62e18aaf0b7e2c940f186570eea1cb431786311ede0b944798317087202a41338243010a130c813859c998b128c662463f98de18fa662cfb90d023c74848889b16264222251c76f040e14d436b864b027e128c6ea8f830a39128e3b782070a6a0ecc2e2813f0d9a3ee436b86bd0d02128c5218a490c3e3314160837f06f608841e786a11b1e378643b88c2998b290c524861f136627847a28f5d079e3e1c4348f6110e63782251cfb909460b04409837b1a0a0f3c66244a39a063ee42518c26978b37745e2863ea13f2b1444e509d8b3a05ac5bd4ec387163b0a078c0f10075426e52b8a69121140ce15c865705d218bc31890329ccf399c4ea509986523ec67d889a69ba3192c3678dd0a12f033c17650958c42198a849cfa506521afc4d84e0f9c1e13dc4428bc312a942464f889a313e63cbc4e84ac5969e2cac2a88af50d7a2b12847c62d10d941d606a9074a11b0e4415683609683188c5a0508b866a0cfc4c2410d83de0432844ca8312da26e2843cac505a906960d28aa2814f19240535085938e25b44f8508387222e5a840cea11da541f63ab87530dce411283bcfb90ea941a61d2825b06f1416e7ae89e09da70b047694f87a0b629427bfce8d0b2d3c862618df099a73dfc55c488986e612e42ce420783a21dbc103862d0cae41dc1b68aaf1c0e0ecc03184b71be240e21b6c62d04c23e6c1b68e068b9f22ac35a42078b9e18c4103862f1112051c3b78775162f204c80645cf840e1dbc0e8865720f222ac80682c11e0e2abc1308cd306f1081e3b78681040e1cb42e78e83028e3c1c5578aed20d21dd22e7c2070c8218c4317872d0ede1a047838aaf07621dd42e788f31e421ec22e7cfb90b9e0f3c1f98b171e39173e3968f87051d081e83e876f03a2195c83c85cf11563c1c557826103be38043ba8207111941fe2038405002941f63b781d10cae41f40ef8aaf1e0d41f632b907911563ee42e7802d04c238043ba820710fe215c428861f12f22f6c4494207915600b41308e0114fa081c1fb83f5002d41ee0f88c3d05562b3c4664e018592380283cce3b03c62aba103c02d04c209744558379170a0b040a28206a0ef12fc22786b30a1a40da5c1cb830ea941d674685449ed70aec0a38f6b157141ce239844ea0e3165c2ca813f0966018a837c46717e141b65f88a4a851f0a3c741506b828e2ae4576837b0b3a3a340bb84d90ba50a3e318862f0e5a18744328857007a214418a89791b71081e103828f002d29f653e807ea0d30f3c1f98f44970b22ac5c2802c876f0d341db4dd980263762833c2dd0ba5373e1608dce9b7b36f4016503f873e1cfa7c0c2bb0032051c55c80cd1ed616f40f183fa9d9f3b3c7c0501795da3a327fdc4b9002d3e1e0a3837a996f018465b4f8190ca15827b5c59d09b20eb47aacbeb06fe0a141204f21828e10c45764b8584c20df2432c62f0c6200ea0e8c0a70d1e07423b1c017028a16720e8c46310ca3e02053c1d108ae029a326cc631b4118fe4f989f913e2279c5c289d08a2326a45108a2313ae07c479b41d18d221d8c34881d0891f28444d68a391eaa276a0e8c64d0c7e118c432901709c607447b58aaf0b8a1dd47fd8487091e115c1b685cf0a22115c3c58f2120d13dae2318865202e138c0e8906700c604fc0bb82dd06f60b1c164859d1ed612fc25e823b17d201ec7c345118a22164481f50699f0e05147cb807a9f0f) (ReplayFast.packedGroup 6 0xc9c17c4215949e1afc30f8a17149e28ec1338d50829300ac1038769140e050c51d80a7148627d434089b3048615b48138a1702920a3c2ad85991d061cbc1548215139637d41534215853e0e1468a89e101f226644588b51042905262b69027142e26cc3b48a0713ea2924521861f04de05243878bad171609a427e89cb10da0ae47418599062913f6512851f140e290c36f861f12ee24ec47e82ad037e1cac5f18d810f5a0f5423588850fde1e9c5da8d7f0d2a1b043cd4149942e289428f89b313ea021428685090a0616542ce8eab0b8a31d40a48bbb003207946ed831506860f3c39589ca848700ac4d982070ed2281c0a189f51492290c30f80a70d0239d45d78a2504de39ac1218f83219e165c2ca84b91c8e285c79f84fd0a0a1cbc28f8eab0c821cac7b489ca8e570ab457e87910e5509be52189e11c222b3c7ae4143814e00ac4fa8a43040e18b40a186cd0ed210cc32b8a070946272c1c289b31156345454e86b513c21c146ec8ee90e5d09765e1866a828700ac053820704ba382c54485970b2a12dc13787051bb2050c09c888d00c6077c6ba426f840e09745448777014e43647918a5684bb1ddc01580a7040e332413789f5149e1c0c3828dd9080626cc12e8a5684df1c1438180a704dd09762cf8e8d1aea074c130825d03c6272c1c68317066610ec0d78998999318b405390db199218b486d8a5690e321c44404f839cd639b46ec4d5193c20acc2d88d509b0336045124e438db2077c32b4df5955e1d1c6f1c1e30cad0a9e72185948057378c153856d1bea00ac05390271f06295a7d6c9a3176a279a7c1c5950a12390e7c185969beb081c0158de3014e0a9c2b690271f59303628484c294bf290450289df189e26c2153c2a70056378c5d78a5e8fe328e40d48996854f00ac6f18baf0fe1090e55786d90b8a170c3b48e6b1cda3efc153874b1bea090c7238c0c975f081c3b48c871c862ebc2cb85950ab640ec7998f82975f081c7218c870ed2170c2e2855b18ea167481d8f33175d40ee6438e6d01fa0c1c7fd8ad70075409e2df90ce9f5b170c2e28a57051e2eba7c1c55b18ea017c2ac847309853dc636f8a209e67020c7b84e6d881e1d92721ce43190d39ae20887649beb020c00d84b9029216726f1c02b0d9a18b40538657094622ac35c84b71bc6381c2cb826102d2018a6f1c02b040e18b43668433014e195c25188ab0d6a1c142df8aaf03be295c2ad8de301f703ec6334de3a04e418a667c4b70d6533166289028986f1434284844f00fd15b604180810e1d10ce3818cce851f1434736402b8ada295c2b684330056378c5d686dd014e1a042ad8599051e1cbc662889d186e2ad2662c573216a3e0a61bcb2b10e630dc2cf8fdd2076165435f90f0986f3314644803a8b3302b461b859d09b2165a2b6c4330056378c387828b01022eb405382070d02433c2de80d721ce1664261862f089633bc7d688b3168a424c399856d062e150c24a81110625378e2198207010614342848e6b0b32295a662c73b0d7a195c0f08fa68b33029c2ce8f3f0a8500ae0158433040e1c1438180a714ae09be31690270ab61cbc633819501f600ec2ce81c50d4e195a015c433040e1c14381862d014e00ac6778207014e18b421987030e0a00ac34087030e0a09bc662862d0e5e3ba4849889d1656166432b81c500f602ac2a14cc59e661b446ba884b84ae2a72137c62d219e212c0098e8d1bc635d466281e31be900ae813855b0e5e150c467826f18ce03dc057802aa13b3fc44e045998d7a2dec353873b0272167c2cc4f33897e382c84e8ec68867081c133843321ca3cca878c49d15c543960538f2308662ad2791c62d21c910ce21990f11e46295a878c207086643bc52b4bf98e5a2fe2877c4771f1933267918477181233227f7cfc11fde01f2791c20721b21dda219c7770866081c0538f230ec92b8e30f8ae29f5b167c7d68e8ca1cb297486dc5c11d1a2dec6ba82570d693c8e86d8403080217042de8f231f7d436664390e50ab510ce10380a70106433c74685c10b3e099c3408777198e10cc4598b452127426c78e4433810a10cc3b24fad8e761af432b81e31f4f3eb47d34f9f897a22f2219c3cf086610bc791873b0d7a424c7d2824303c63eb46248f9f13e13c8e5bd90d884cf3c8c3b242439aea195c12182669dab3b542ad50ed93de15bc4f450eb98ce156a874c70f0ec9439e2de85c1175f156c7c68c7508e62eba872c4011c86319a871c4e70b2938467088a42a1c31034844807aa1bf13642ce50dd93d2419467e89d487930ae41e450db8b2e15140cb8f3ea19f433c2cb42438c62090a86cc62d1e8e1ad44008656a1af0b2480b50bb897a42ea708cc4f13c138161c58b2b100a38441b086bd1c0923be44d8a9111462b3444e832903e20acc47750178b1e405a178c66905e21eb281dd03b14953efe7df8017175d43567fd84c29c8717d472150d38816317403e50d19f421cf2867cf3f0a89433605485429b1318e425f8d88a0eb017483a50cb944e3f9c4fe87db13d543262068f4d002e004c44b476181e600ea1bac76106ea1672863c17f035936966d28544903b20746c74c838a3e34422b9cc830ae615bc4c950c5980e035c28186b29a4708d47004d119a22348a861c14700fd43062ef8e5ea17f12dc74d4cc1827e330472250bd8572)))) (q (q (ReplayFast.packedGroup 6 0x40cc13790330ed617543b6851f18fa40b46888a3e98fb31f464150338ed60b347ab502d8a3e302a44bc013002e225a1afcffd059a0d7c02850198ece289a7f8c56314790d7e7e4835f1fe21d9c13d4ff18baa27ec7f88a1b07ae4064463879115fa269a7f8c35f1f431d9c50c4897802a225a34bc6df14290d7e7fe8fa10d2e40b47f889fd11661ff446d8b6f13ae0c5c1af502d8a3e302c567c8db159d3e8673a8f0089c3138406b4e7591b6085234bc2ad0e720b3434b851f1fce39d450f4697859a3e8415687ad18161fbc34b4de790ee1e923e0c7cf205a1e0227cc7c10fc6379c11544ef89f213bc38f50318f361e7c3bd87cf205b02ec16982d7065a07627e4c0ad14ad34463738d10829f00640a74e6b803239aa7aec2c920593bee2df8fc88cdf103c3374eb38d0a3d72126c0550499393e1628e4e81d70bdc07580e91df523be34388ee998333040314e2d828e38b26e3c6371d652eee01c8bba86d31ce41b4414f9b8e053a735c2c51cd540b6396904a9eab0aec7aa4fc99f9223ca337c7090cdd29c615d8a709c7f188c71f4fcb80c241727cec53d2059398e00e8e6281270ab40494ba385562e8a7ccc5c101793da61a190bc9eb71c148694baf8cb62eba126c26504992ec631b8bb097fb18ac5fe4e8189ce3a02326c35d0c993d4e20f8fca9c8718c47214db786823d6a615c4471b6d0156132805498170ab42d88c2b18153ce6045808d08593c963668da69c7f1bac0f9866484d71bac135866498131ba453a46f38de607dc79b497d813a08aa098cc2b204102b60068131015a14dc0068131015a25f42ad87370c5a1b34111872f015e0c040e282ca92fb00347ce8c091cd114de31686cd0946194a056c00d015a156c2ac847308ee14da056c0ad001a12ac00680ad16da25f2652ca471f321a144db497d981231247868e3f181225f47864c4f989e26a2056cca5001a3c042cb8f690ab602b4432872f06021cda74aca0d13f626345d289d49c7f27c44f789eb1e4a40ca652c00d1c7e2db46524e3f9c7e236c6048f52962f156c58b85589c4f389c5144e3f82621db46048f732012014484289e7137627444d18d1d0d0a41ea713c563147d329609885c31e02156c6528558903b0f5c40e4c098ece04c2450c2d3215e1fba098c1311d2a0c5c4508349069e1dac842855b0ab2037c2338e271ee6014437389d1134607c43428e3e91433a54098800d1142372c2ad85591812082c24d90b508ee2da462145378a6e082a450ce95062e04c4006855b0ab2037c23b84730ee6082c29b862d0e5e0aa418080af20c6071432986bd0d4e1d941e78ce3198a338c4508fdd214635bc79c48a1a062279c4e889a3073207c414f88a0a063434445988b90ffa1e4417b90308a6f166462184c310ca14da82dc9e3189e26d281dc9db189e26b281ac415147d1a5e5008697132514de26d86508263003429b81311f230d3c39b4e6f8d0a26b26e9c34f16dd33260f08dd2972f1dac78641ab89c61942098c537001a06ac0984b878de20e247c8413180ea3ff481a813114423f9c4eb89c114521b9c8414131a07640d42bc8f0d170e147c2b188f112d6276c4e286e707c61d5445f8805165623041c88b970b7216dc0984b87942226fc4ea8391170e1b9c73788bf0b3e332281dcd0f142540d63b58536a06727cc2ef8d24a04f1a1454dc1f106422a6c5e7413187ce15443cd87bd0fbe04c27e5cf130646261229bc0750a6e322a7dfcfdb10021ae229bc00d0a6e3e765b68f008a6f3ff402885371ff93e0e1a28b6e8a6f14dc580cb6f06963c0229bc00d042a2dbc18b8c091602372c6718c491f423e0c3fd8b2b169e14dc8104f839fd631c62b18ace9603126424d8b010a1a3ccc3b241318ffa0acc63887af06c2379c09881f71c552e96159832317493c4e18c831d13152c7e1598b1f189d320e5298a271e26320a664ccc90b2d3da6338855a9e4715c44c540d98152059c06c4e95801a1cda73ad02111661ebc28f8b389cdf28644f48a1b172e2752606c01b181a1672735c0fd1bb518f6053863c9cd33d5c0288e4784de27aa6fac9fd13f635fe2b18a009aa30c845e5400d8d22003231ec3450c7a21b2687c563146d322e5099035146d0a9e64582a6914322846da4cc9824e3a52662cf9d13ed329623b84730986082a63ec6e714a5159e50d8a290ace2672302c6310c092f8e03d807f00fa3efa5ddc03f00fe1d125d7cfb90dbe29325d6c43b0ee518f6320863d20652d460b58bba959f26b44ed8ad514012ac666289f28e570af455844fd9cde1cea153c9a71d8627ea13dc27b147901d603a8a3c84df158c4f74215934e275456a89fa829332943fc4143978e0bea090cfcb13d100ae18d89ca801b00ac0a18a490292293c35f80a71486081c34089b3024215b4006828f0ab61664741820b093a2b8c43a8877178622d4771886d20b5082e2ca8e690b3900364d98a49149e1afc52186df13ea289452b90cf0b3e16f47468215140e082c53481e3001a26644f080e5064e07c47ae82b31a1d082e5248a4f0d7e1b7c4fa861f1dc6272c45982ad07221fcc5e18c7d0cca082c10782d0842b0e2c5da8c790e81048601589b30286052405382070d02048410a8cc721b108565248a4313ea289410a826713c207c47ae82b310d221bc5958c3b1dc629a44cc824381ca) (ReplayFast.packedGroup 6 0x2e1c69287af1a760fac1f485ef116616dc2dc8e2084ef00443b5821500222a1413b8a1311ca257c50889bf134e286c4ea90650dce0c6c34282ab17562c5446083eb07d21ff45e18e3505fe3f8c33542779a1e3c3410a8011095a3a8443082770592324457d862d0ac6223c37384bf12821af45bd813f0b3616742cf85d517812186786821500220fd41fb83cf0a3e2a142b18f49138a23c4497896b13b626b446f88c105560c6c2758860962b2f247a44afb80221db47f84941897e2b944a086b2950b18b41f982c1069224d43138b3b061a00ec64f9091074e2dea44aca2103e23d24373868511821ff45e18a8505e91fc650287f11c1121fe55c907110fd1ba63748a4690a33ee43ad463d990600547a68d0a82070aec1d781031a462bbc01e807d00f600ec57d4103955e38ec3698cc0802308540088c1f16022c5434886310c5e085400884330c7a1cdc1a8810300c232dc6f88ab90a0e130a31ec6310c5e36e443f889110a2225431e8856962b085456980109577017c02e86da8c7b1b7c35f863c82070aec7b5814702063d5417080b294e30eb4031813f1ea9225e14f8c9c8dd3282c5298a4d13ca26dc7bb8baf0c7b1a1430bceb30f262ed2266c351093d12b631686cf096e3f6c81b8c031ef212b42ce81472071127e15d83ad1baa0b9c0f180cf00c510ce15d83af0ece0db4219849f0e8e170c2e28aaf20f215346ea81471c021cd428e822d1f5e196224fc3af1c7614d436b86d9027e391428e8a71046e2aec20d443386da0ebc15d83450c7a332417290790a6a04fc538436d8c5a1b3483c82298cae07443294011842a004450689fd138208a43b38fe7144e0e6426689d706da1cfc4598bc31446288475989a886db18b4641849f081a3ac421984bd0e061b441b644cd943e236c59c449f990636146858eb0845300444e089fd144228a411486e7144e3f9c5cc88ad16261d541ee849e845300445148a0d138227f4510892712c623a410a835d0086185c1ee82ab06321ba4511861f1b1e230445f88c70fe61ff46c588731abe1e446958db51aa607dc0fa87810fc61e7c11484cc8dd318b436686e90e9620de55782351f663e6c3dbc59106f91ba63668e071b12354474d46178022127e58089d68023127c0088d0e86eb167c212842b0706185c5bc874c8023127c10a80110086225c4e286e7147e280451e839912d624bc47886dd1bfe1bac374892d1dfe18b445988ad0fe61ff41ba89db05821024313893518ba223a1bac51f05560c6469687ad05a61eac31086230f6d010e3b38043175d004624f80111afd0db65f383750d75010e366862d0ece1a44792865108ae11841b68e9b162900466e188c11166221444b89c5042a004451f8767147a37fc540401180223654497896b0eaa0f7c3d38837135a1a145da829f0e4213440214f5b872e1dfa7accaed04813ab61cc8d389cab395432886590936098412b8e430c5e380401c4e9587b20a642154e7591b6278a6e1c49f1afe127c6e18e750ffa225c51f8b01135a0cb44ed8f2d1d2911a623490949ceb127c6e18767093e3fc410a849f0ac639bc3b38dff1aee26b26ffc6bd0d7e28e43168c830866344446f4c2f9602276a44bc563093f085450989fb137e127c40c8885116623046ff86e714361d9c44b8a19001e39d45088399134e0cb414f8c2f15b537fe4fd8a11134e1a145da8f0111b6275444b90c11435225e3b38896893f284c4df87d90ffa37fc73a8a130dd21bac4fd89a7053e3c0408389a7065a248c4af88db13aa4194696849f043937fe10a8a131bfe286c3fe89fb137e2c044d3832d13aa419474ac2ab119937fe6ff89be8c1b0e64216881710362cac600800f0c1a1c7a6ffcdff1ceb1a144d34dff8ece225c4fd8a191aee269a44bca190d7a1afc50a862d190610cc6388d0b112d31e636385170b661c6c63c800e90f71e8c3cd887b0ef61b2c1588d249aa312dc8358df1003d34f614c871c9a2310346854c8399060b240a38d3c9a17051482080810bf64384645c4bf0ec5320e382823b1eb618e463ec4bf0d7531c620590c897ab0b045ea831498af0aac69d4c4f912e237c2b18eb0842b085452b427b8566342a053c6cd094614dc0538656849f2abc2cb4215849e08546e9827a97473fc450c435f9786144213dcdff138108566458ffd049e085413d835e959f1a144d4427b84f601443e0c3450c7a1cda1afc24f042a09ec05685d506be28a44fe89d720fa23043fe8c4e86bf093c10a827b015a17541af8a3f1402276c4d68f2d0566354227cc9a51d66274a1afc563042909ee3b3827b06be13e450f89fd21960e2c45c879113520a7c45884fb91b6263a27cc0ad0bf617e46e185631402237c20788d703ce13e44598bc3135a1a148478fe889f30e2c8478f5886bf09ec63889fd13ae2b544d44215815a175412789fb137e085449e8a1b09f6230462b869106be0d1446b8cc903c90d7e3fe8b711d2908567d08f830429093e1278a5684df1b34526424f84de322c7fe896d0ed61d9c1af8ffd0c46188430f87270af23c0456788e9124e287c4fe90cb070a22cc45688b911b61fcc3fe88030f22275c4ac8ba314ee0f4418c824f034e1f0427c4acf9e023fc42b18ace86bf27a47808e751f4109be6458fc90baa0b341af876b04de28a43738753117e2cac84e8eac84df)) (q (ReplayFast.packedGroup 6 0x1a2c61641838f6e2ae40088e0b03060e94648803d007e23dc03e8f930cf530be04280831ff616524a6cab90dfe382c62e807e906f422441b8c65002e005401f894c985b19ec33b828b0e21253676b894c9807004431986370c6a2ae42ca8f89007e301c73b4be988ea398a37ac7110de92f466d58a3e97930f746654ba38cf207fc0e490531d1d007e2e18e9b155e17145458235003d2b763978d2f15ba1b543a64b9f95162b925c3c67b171619da3dbc7b70ee52df628485050ced1ede008868b0c562df41b687b696fb1a2c3158b87155e098c22b8f5d0e5d1ede3668f2516fa1d2c45587b70d712e1e5be8597027e14d43288f0b1f112df63668e071ebe19425afc5091e1616740a38aa7186d2d1e28284929673187c3504b158d0a2ed257dc1f119952b2e3428d76959318bc318807c954f18bc318807e856b2aec15a4aa385922d7a542c1f114e31b9c6654a5f957208dc116907100f92556316823516f61ae24a0c2630ca2136c03148df949a41244e742638caa098c328486585560c641394837815a0514844904100f502b604080831915004600880430bea02b47c6855b08ee11cc3b3825d18ce102c8448f0b20c509760418ac3081a342c2b641018c5e21b2021c011020202b42f985d500862dbc52c869106920d3c8428f7300a201143738fff1346274426e88c103e21a14233825c8203004443285f70be620dc0218b6f1e16296408082c9028e004c44bc43704ed21960088865106e010c52c80a6912b23e449b89731545223e27386da90cb00440218865112a223c2fb883701b6296408048958ab2156c23b847301b6418c7f0909707ea38b2447c5f70be6425c1fa801290cb1db40214851863a2f423b1c0830102051403d8763048213647b0483780860fcc1a480110e1a2cec4328bda842b03e41a582151a7d1d6e4f7903b1401185e4fb905b1411132e50a8a390ae2265a1f6c4571a8909de858837e84df156c2ac80f308e621944578be882032fa40808aa681b70b1c26540a78ab2156c1f684770c2d010e06d804304de40947b980a7194909be41b804501b6004402180ad0be617543ad88c1118e1ff45e1879104de21445b78691062e1dcc29b8f5118c6297c86e84dd08ce09dc5a58685130615c479644dd8932125c26e80d690a328dc5019001135e3abc4ca4837808620dc5b88f72906f010c05685d501b61d6c4608bc300221a445b88773106e0144804908513463acc4e848378be618b43668f250e5e40dc0e2802d0b1a20da053c62d014d1d6e7eb8b471f9e1d6a40ec9fb131a0c8c4ea47c193f603744df40db8ee6010c008885101b61f047b98fa316fa22544478a13142a26344df89e903520e1440e40db81f20d2c39b8c591ed203e41a58e6b01b521460088043015a17cc428489580a2279a447c0511591214631686cd0e5e189c81b82c3097e2fa241bc2611c0d010e02187728ce309041be46178ce217c62ce8d7b0b2d166635e87491d8910ce2f985f71ec909de7c5895482930c64190899e81bb0c645cf4043808618c4317872d086605240088be9028e16642f985f700260374137862f0c622fa40a385990be617dc009872d01e602cc5b78691023617c46f88c43180e126a06ec14704ee03f420280b306f605cc06e45f1955e1d2c1168e008bdf214482288511926415a2ccc5590ab61664282859c84df0d545b7404380220524219872f058e0b242f785d50be6010c2e285350b86035c5f4869108ae3952021c72f05920b1c5f48bdb055210cc2f886bd0a6a04fc2cd8c43089635142ae868101be20dc5238a0b13ca26dc13780430c2d21863c98eb2906f3ee441b88611406269478a8a0490c3397c1ee88c111861ff460082f7176a0c644cf483793be274c44b89a08be334643a684b31d3517be5f48559088a12b66a2848f8e6a2dba1f6c5590ab6112c338859c86bf1ce43b942b584ca0f3213bc2c11a9a03e41a58d3f0be641fc6ed421580f20c420a4c773095a18b43668e9b106e1d3200fc7b71f650046008876b0292004410a801f13520d3c15d83a305ce12140f181e114521db45138fe714421b9c342827714463d5435780d91166236c1af4277935228a454284ad13ae3f0c26683cf131e0c9c44a401f829200443b68a0d1fce085400f89c084e71fd439f401f943e28a43b68a271442249c4b188e9083e0d7400f8a230c3e1afc35788b3116a22b45e18877162633ac5d98f4904e6178c2f087ab00e620a440783ed05561eb4749854f1695007e3b68a2704ee18b45148a210dce0b1c164801f097e250435e8b7b178204fc7db4277895a18b450f8a29214a0f3c1fb83f51e923ac445f84bd165638bc35e8d8715950526008876b002209dc1a7821505760e8c173848503c607842f78f5501b205245098a11142a269c50d868511b6177c8328be4829300443b6821504ee12140f081e3074617bc7aa8147174629c40a4856311e224bc4b58a3f125a28e44d68b01111e1afc73e868513b6123c21e862f0966116c5f282b7056a1e0422785f11c1e1eac23383e9185917be15d84ad076e3c022dbc4bd0b3509de008876b04ee00443b68215029216dc5088a15134e286c34285df17ca079c83283f31b51052651b8a47148229147ee81488b6f00443b682770ac62714478892f12d628fc51c8a3d185e1afc30f851f0556) (q (ReplayFast.packedGroup 6 0x2bb20b6c0a70bea118c84d816c841b2b8c4d9887517863aca0b6c0a711de29240b689f50bea272c1568a5d0b3e3a342df8a4f1dc60e4445987f3178624242318aeb0a86290c05a80c70dbe09cc16b8e8304c61a0479b820d13650d5e35f88b510ee2b8a0b6c0a711de311c231816d085e0aec31f8d2282db029c4778c470816118c52e8e8d0b7a163c1ab9017045a0b247b0816d1dc123be23185f5014e426c477442f8b1e16f474682bb085e0eac13b825c91df17d40538909168e029c52e85bf0b1a16f42cf84630bea2bac2a180c704ba2b2472b868111de1ccc481833519e123be44e88a316562b347d38a4b148a41b447784671e0a252403e425d8bf617e412e801517752d1e52e858f0b7a3a342318b4707f23d8480b825704b61cb432b4b47814e17d44848a5d06ae17ec2fc85f502da3db21abc409168d05b62318543018e16342fd85f5014e102c5648c9d1cae2524246835702d923be5138a4513c626d44fb861f11dd348e564872e9a3318ac3974c9d8b1e3a347cb8c9c97272e4c31a863700f9343e6888dd89a17078c6ba4be78c5a098a5d1c703097a2f9c5d14ceb9ada19a266bc343061d334e1ed8a7a83bf18c40ef865299a314d4031874d04c2194a62dc2c118b6092211bc2c7002a08dc7a6837890e321c438d4cc189022aee105855a88071bf47768633014e3a342df8f9f19821ddc2018090928318ac5be8c430ca22aec4a041d18c920742660ce4d195f10043bb442f819a10ba64ec40b21ae01f2014c2c7005100f6315845d1e1600f43974c758c563c2c32882630e5e3a04838803d859200f2053caeb014d318e2b5898289871bdc102420b8416130c2f8805f18e92c5e0d38426885f0aec1fd83ab04ae0dfa0b6c16d1bd9029e053842f0bea3c1458b442f885e029a321c53f0a8616f41e580c70c722eea217cb6f0d22118c75b8643085d2d1e1609016927b1cb4227425d8bf217ec00b40a7927a1d9c5a385f50ab60974631826f014d318e64180db1746319a3fac39910c9003e1cc800f05560c643fa4b47927a1a442318e57085e17e455381470b3a301c5a34c3787362952617c793162930362b58a22974717e438184bd2176167431c90c282db06cc0b68e88927b24f40068c0d0e6e2e8c2ad81131821303649e800d1746029c601c62d1cad2e8e49e800d0ed62974231842f1cae16f42a180831e6618b45538f3f181a1d925cfc6d10ca5253600d801d059624d249ec5f50bf21a442174939818e150a498cdeb01a60d4473d835114d2074439b4897947a266c2b58a268ce334544c1442f94ba118c72b85bd054a035c2494097802201e404b85fb081a1dac77687671e36051420685fb0102322c15d8597185e32dc3384097812e1dac03c409780221a3c03c80970bf217d40088931112e006c1648147002609dc6418767085e386c78049318c6e0b1c00a8f4d0e122e8a44bc079012e17e400887b70eba3a3a3dbc70900fa11d4498409780f200440c187b70d1e025a41bd0b703651ede0088079030600640a38ab90026167425e84af0ece2e7a0c1c40b1c99025e0c18015002218dc03c8707012d19f61b38a10830701e4008862b007a060c1048e4d002d060e383847f0ced01e600881830f6e18d431b863300f205140cf8bec885f20dc66c8f2080f30044347867d00221edc31986370c6a1cb40c1842f0be601e401f8cd1028e225c39b442f8cfa00443db86330c6e18d43968183127a24e40a38cd319161db42178cb7186d19f6008868f0cf91c463fe80dc8cfb00440c1867d0a1611ec304467d80221edc31986370c6a1cb40c18079010a143c03f81471916253420d4079980601e4388867c9807300c747867d00fa0a0c5514c03a0c20a1c551807c97db020403d82c9191523de5f687528f6f060c60180110f6e17dc47b4c038022060c3478b3f170e18242408fa8967f142c28786768f6f004478d80110ee6414463181830f6e05140cf807b167e1a3c6014b3f803e2cfa601cc630f6e00448288c0300f51ede008818320a21edc3048edf170d322e7ac838098cb0a0c143867898c7060c0088085209e1cbc5ed8950986f0904700478b828e1e2c55c4c2f99b2165a41bc05f19ad1bd669b87548307004437a8085106e18d431b863300fe051c55c859d09b2060c5cfccb70ba609040bb8e0083071bd441b80110c6e18d403f81470b3a141428480850106060c3b6841b0d1e253633e83030e6d23de1498f00906f20dc1638ad900212226118837e906f060c37a90510e5e222403f46f5929a1bd23c5d0df0f151bd6008868f03061bd4008820907ee1dca3dbc68f002108265c38079041219e237ac0110c56060c0088f1b0de91c4614687108d3f1a7c6f087548deb41443978bdb06e6165c2ce85c50f6e3e1422586f5051a0a2433f47b786e21db45cf8e7300f6351a01ec03d007e19ea0c1c0110f6e1db4844894d030620dc0428cb70d1631a447b888f0ca619440e084e30482419a47bc6ff18ba348423f88f6929b18ac008483783061edc3b69089106e00443b68cb7111e2532601c4751859253634586530ca230b422284e31eba00fc7508cae906f060c00887b70eda1a2c41b8b7b027e0b74355859c83071edc0088ab91806060c4a68c2f1f0a16540428509095e14145d88ea1052e19fa0c1cab9002216540c1904d0896) (ReplayFast.packedGroup 6 0x4f407f8558827b029c6c28703097a2ccc544856d027a32dc2e990e31cb503fe3ad8a3b014e285c1478a4f0b62007c4fa850502e202c46ec831d01fe10443bb8b2113960e441568bef133202fc23982731dd20c5c187431d8eb627843ad801f13ea0acc0b88dd904ba28ec0538a17051e293c2d8850501622fbc316899908e63bac4e58391063a02fc139430786ae37ca12ec0b10a0a156428284770a0a02c42ac875b0a0a02c40b88dd904ba321c38785050162007c660428f8eb6007c282817101621464041828f190e1da43c58477161a2e3c76d830709722b5c44645198eb602c428281711bb228ec0538a1717de4282286cec91b35007e3ad81710162007c28687b71a1d143600f8505016230e428680b1187205c428c870e803f1d6c28281710162156400f87c108ee14aa3e0c483090237642f8c1450be11ede3818c388f170a3c7998c868a1b14342ac475b8eb643bc28247638f8227523adc0b102e2141487580a717de15ca33ac75b146d190e177867484bb066c0cb825d1619146628280b102e21e2c3218c87014e1ddc28c81450be2165c00e8cb70ec5190e2068f4d002e418a28ccc670a322c320fec1c90409024677686fd0c66104404840ad83e2087200fc6431bb202b4206801f03f9190e3818642803f0514820801f00f61ab4551401f803e2b72321c4bd150e34bc3a382350d6d17ee0af89688bf3095c120452b8e1e07f46ec43cb853a1b0c38e429b827e14d2133c2b901ea335a101c6c305361c720b8c0a702e2004438480b11c9a0a245fe41718102021405880a70a5605c451d8a25142e080c5278267080239343b28a430e0a2e2c1438a491be61afc45a887715c612741e58c5b1c9e337a1e5c4010eca1c145248e4d1486029c50b8df311662f0c44f89e084cf080c3bb424f8b3a099c2ac42038a5605c451282030e0a321c31686cd1e8d080e0b88203016214ac512808519122aea101c171016214ac6418a25010a1e2c7858c89111905c605882030e0a0f2c0588171040617e4006824e8bf302c41018705014e39343198289196a19fa101c171010a02c41018504841727bc4ed83d11401080e7c6855b08e6082a0b8c1710816020404280a714ae321c5c582870eee316c2fc80b10816029c641820314ae321c36e81830ade3cd44ea8979134d17e610180b10306320c4ed8a390beb24b430f89791359080e05880a70306404a0b8c40b0162080c37b82c1050e05c455183b3076239c4785807c840717ec2fc80b104061da4295856f14b602c40c18c83143e12bc51c892d14d6187c2fa45fb8bf202c40c190108bf3029c058820303061da4641852b141a284c50a8f35137e27ec5308e870dbe17d64518acd185114ae0538c98895f1a0c51b4403864a298a127c081010a1c1431686cd18a63f547638fef049d080e15d83af02e3297c5538aae8163029c2fa85f90bf6313c2fa80a70162320c3828403002218cc3b587670a56080c72380750d1e05c463286b515561af486888b90f2212bc2b189fd13ae021c4d444af895e2802101c0a7002218cc38282028c7b0e2c71e44af93b626b415983d1095e021a295c0b10806029c00886330e0a14ac101c203183914ae0538403002202c43b589fb134e320c4f4876714320e2c319870513aa3f7c159805b095f381440b41ff8d9a3c940e88656816302c43b5840282e31c245c987b68163100c05380110e121a2c3158d21095e19e410181ff0ece3514244872f0f6e118461080af016202ac1aa8ff3023a05c42e944af814e00442fd85f9095d14160538a5681d714ac394832519a603aa257c62b0d1a2e1c23a8eea8807029c7a1420981020214776863304110976133859c83fb10343b2416d85060de207dc40f03fa0b0c18a40a788c6097429f84af02da029c66380fb0ab5029e053816d127224220b6c25d0a7e12bc0b684030b7e16f4282800d180515b604184bd19bd14160b68ba30c7a34444a444af82da16fc0538705079732bc3b2425d8a7e097405385f5121109762de816d0a86031c12e8705079618ec32143ab9fb239044c2416d88c605b2106cf9d01d905b60b6853f0b7a3a34106842f001a098c31885c10c5e2f8c86683aa885f1a343158262875716741338c070925099e282844b0be108de2b681970ec908360b680a71122118c7c088ef20ea2b2413382370b2a12bc24e8a491486293c4f086bf041908de23182bb1d1a16f41d5842f154e22bc11b8948895f05b4448846320ea2b2413388ef1f020aec2ca85970a8a0514257806107562a9c45790d4895f051438584af09b6215c43fc1e11b91215e838887f112601f442b861f0dbe25e47334ac98b7e14d471d4aa7881642b252fca5f1aad22460b680a708c614fc2cf85bf11de099c4488a49149e290c4f086af11662f0c44fceb31365099e4778463014e099c16084090e5e2d7c3879089159122460b684630a8622444578147018e167460385051d5522462318543016a05b429f88910b7a3a343c5889f0d7a3e94725831f05562a9c318862f17752a9e1318a7d8cae1a040e98b1b0e65252600b8bba913f05b43c584630a7e22442de8e8d0b3e3c2c5dd862f04c61a0444f8f1c915f118c55388af14f9224647785bf1496291430f86df136a25e44f182c108123c1439790890c5e2242477c4630d1a31d2217c40d028a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142435c4c9d8d6a1aec26d84c099330eb41708b50974f10145d34c8786a61cda641c463119d106e3b68a0a832f0dfc1bc8197083531fe3738cbc98ef1034205801298eb176c5e04c6f8b820042633c0cb00f5214615588509573382c55c807a98bf1dac51f4c5b847a42ca62cc5a50f3a326a113c621044d2cde2ae8b370ab1313e5758572970f267437089968ae715cc7e24b3f8c561a3459f8b86985318cc26d8e511851311e2ed8a1087ef0fdc1bc4c3987ee004a272c4e509ce14fa614c6a70ced301e52788f714a12fd65138a89131e27044d48bf3973235bc7564beb8e6e3adc67a4be3868634fa5ecc6dd19992f5e00d8ee09777282c00f89fe974b17fc2fe8012906f3a346d24645806600d471a891686b3279465e89d682071044009407f810a106a03ec07f075e0aec0228359020601f400c872f16d2191409d80a90a6a0b9c6ae8e3b0e6a191c2e684df0935191615d83af06fe3d5402e806104b6173471d463f868a0b9a1acc07d075e03341ac81e318aa1502081c07d003600643b3876d00f220dc55c8df10c7e040c6b4407d8c8a01f471d86d90d9a0ebc15d8ba500fe036456b8f548c8b0aec03e8e3b1aba19143974ba580fa1d1671d853501aa35743278546889b0354545413d8a7e1504272870a80fb1d9c3b6807f05760ebc41b8c5f027a31542e485c704ae08c402282e502ea01ec1a2807d0e5e020c2268744827b04f40e1807b172718bc39748378b7e01e203fc2bb075e0d4417380cf1b8a025c0628b9305ca070c12b876d0ece20dc03e808104822a2c03d863900c6020c25a86b318421c4a03ec2bb029609dc20d8bea80f701fc03e807b00252e4e15d83af172520de1a883af1b8a1db441b8b009747158c50e483796da20dc07c8c5897273a8c6ef4b8f88f61a3c53f8b5f99ea13724b8cb6d106e03e4246855e8d8b1b1439d490d88621ec2435c32903e22fd23f5c3f31b9e0c523a8c7290e4a1a1c5e7875108391b4e36f8b1489231b3431687ea807f226c54881f10652228c56686870cca1c9c17c82f50316188433582ff0f1e039407489710ef6124408640398da6333a00bca8b0e9900560f8875519962304393886a8027243400a8017002600fc01c8b5f16de24325afc73509b924366ec8015002e004c01f8c670aba24325a8c54309c615025a3ca1b0b62294a59bc557033a2e1a465cb3f11962e1a41bc35105722fcc69f8193106d094e23d8bd904a6140c6164b339cf233ca596ce610cf505d627182eb02ea14f42e64b21965a1cca58dc45d0a8a2c3602a865695c3259c00f897e95bb177c2eb89e5003e27620acc1a702b210b2564c05d0ba12aee3198ad2954728044ed8993174a27ba544ca1f144e169450e4a87a0be278a52fc57114311e2e52f878b141919366d0864d1f9d298e4ec83dd13fd297e3c58c7e94b7233c0314969941216ac4fd49498c9a33f24a0c38b0e8124e632884631e0124560498fed1a4d06ce5768bd706f505be0b7818f831e06ca388cb7307ba1c4446040299d3600a41bd48ef98de3f3c3aa4889858e2222457c1e300c500a61648028913f125c24d84ff01ae137c52e4893946e2f8451f489189d228cc51e85a11431223659b80d30e962c9422f8546852b2ed445d8c6e834b10942138295034921960ce860290af018c29a8c768c1311cc23886038c06007c30447b788ee1eda425ca4310aa29223e0cab5149d1ede2fe8558840f007c103478b8a42147c50e475b8c561a34328456d81aa0d4474581248a570c840f88ae1179d13262908a34815f14c42e9875b13ee15b415f89bb058a274405780ab003214c4154872d12ae246c46e89ef1c8e15c42ae855b131211ec2ea869114b227c400889a31a8a279c4f68489073214ac290811d10ca22cc45688b70262068406087f310121e34310862312c2160c30d84c920611d6e16289d1015e0afc154875b13de391c2b8855d0ab6262423d85d516de29644f883171346279c3b381f117963dca3adc5310ba743b44fa456d8a62400a2a6c399053e352c212416187320f745cc816111721fcc3fe879105a234d4466452b883e0b34810451983961cb463486790e021a9c0858014807715642ae85fd0bfe02bc01d8c670e0a2452282c84b1d8d0d5e1ab88c10a0a26dc523861f175e25e2282cfb9150627c479789a286af3c5c5e1856f1d66269a195c1110abd05c60b8832b003e29442ea8a49176623045e189e114ae0d5c44f8a428657293c2df801f11e603b477d8ef31e0e059c29a4171865605c452b8357097312bc2b78a6082e33f4c2ea817114ae0d5c84c900a86af18ac346831d803e0c720bfc18102fe0bda195c5d51c1a292c4f1832b0d062bac522432b803e294c3708c27063e0cac23189cd14d2266a18ec5f308f630b20b8c01f1de904e600f877481ff078c32940b18e0a39b2053c221167101be0be815500dd02464d2833f1315007e05380b102e2007c00880ff0dfa348418e809102710c760538479002104e600f80a700221a2c07f86fd0c6619e40b88951156503fe058801f014e004407f80970d1618ac4a0872f0b2a167409c8b50854f28644f489d5134e0a3e1c58087035735bc3a04139814e007c00880ff0d16250431580b10b2a167465b888f027206ac031425d854e286209ec1750a9903fe3b3801f8a0a02c4147825d003e) (ReplayFast.packedGroup 6 0x54200cc0190295097650989e90d2e0972125c6bf1d8506864d585ab134d064e4b489fe80ef0ae45f180f905e6103c03b855a830f061c6418b7a830f1b3401d87c08163021404086030161048651a89e51436282c2d582ab06321dc2057c2c916d1024e46d8418807731bc090803b015e2dbc52c84310125054e4d58a851459024e34886cd0d7a18b45b7843700a2024c648813587da2da2049c09313dd03ce56589a0815f1b343b9803b8242010c36686bd18de224418082c718921a4439b83170ed6338c662901f0a0222cc45c87fd0f22016c01d8685134633044d089a5189a1974098403b86020b1c348876b02421cdc1aa86cd19c6331480f86bd008631bc4488501062e22cc3fe82bf0cea18b46248b5703a619542b18feb115a202440188b51802245405d80b5078a172c5bd81930a6600ec09a405b93ba26bc501805b13e100ee36e901f0d7a010c28088b90f22115c45b878d115a200c6248915016a008c5bd81530d9e18b4042826909821aec397822104720a1401d82cb0eca122407980af0baa047484683690342061c30d8717085a247c4d281d714a904d6624901f16ae1af448a80b50046054c3498c7b1f5a15fc38e85170a2a183c125877f0f0e1e8c3e187e7032609a43f6908d06d2061c09a8a750b06000c002890683272e945808765082630540c9817896031c0c76a42c78d2218b4163872e959f2b3c51042c7824218b416383ed87da0b22180cc6f16020484316872f0cbe0b1403d84ad0c92111439b83010ab9361645987d9176d31be3488c028a03407c3a0412196e2048215fc2a713f504865b482bd057e01ec15d82b902421b3c022876b0a021a4422b849a95ab0f446fb4925924a262c4d2832713a52aae4eb8a27144227ac4d48ad513f9189e50c8a0f13d226344fd8df71421140606b85011e663b022f3caab126a01ea28cc5e713ae0f744fe4121983e2dec367812101aa14641a783b505da193c467461793e228b44d78995140628dc14f83e482431b3402186bd02420ae46e9864d204a185c4488626968f26b42ed89aa852b264c2ed899082431b3402186bd0242374439b4121862e0d3c1a2864d204a185c3138a71024216ac4d58685052904868328120852b26ac4f689ff0dce0a52538cef71425189e39d8b831172364c3c886e713e2277404389ae8c2f291430b8bc71b0d02fe34289aa80872dec00f80bf1b52189c0218c6f2035189e6d480bf0c4e20de1a78c208c4f007c28cc6cd0ee5032e5a38a3e817f36143168a71017e1b446d288370c4e3a345bd868b0e5e146406582ca9b0b369400f8fa3017e2dec7cc801f1b4a3dcc6c285751e75032e06585408c4f189c32f807a817f36ac6dc8fc50d7a1b3400f8da51b7229c46e180939e7a37144fc8a1b133a26dc4e78333017e024a6e2cf570ae236126e1c9ef138a28f44c98a11017e308c0494db99b5629c43668da51b63007c5ae801f1e7536ae00f86cd186529c600f86cd18661b445388e8d14b929c600f8da500223cea090c9e9143604844ea8a13056629c26c2cd85130920de25f845d106d36966d48da5012d36a600f86cd0edd36965bd813f0da23a342cd84bf0d560b241bf8efd11310b2616382c89adf0d3424f43118e5a0c440e68dda953f2a7c4604c758b4a31d2106c7390419347e0c48bd988c61d1c68f853496bb0a4c3b9431d8d1e2be418e80f31d7d2d5e5ae82d08ee31dc45cc430d8d1e2d543b3830c95bb1a3c23d8bd916a91c2e746853f0a823bcc22f870a91e735bc4c389b9065e274a386c9db15ba275a18ec70d16a9083600f877280f3083418e8f01041a004400f80791c3639a418ec20d00221a3c53f862b06390f0e6948b5685c705cc13082e3078508366d2820d11e536962df853f1de604fc23285351d3936564de82ab1b29368607b855e9b2b269448c8a0497930ad400581f113450ad63738bc8802b196c4de899f139e36c41ee801482c30aac196816084470ad41114d87a046291257bcaf70701361600589889aff26446bdc571141d35de4ed89ad208e28e26bac7030e0a004a6b7cf531e2626f26b6c5db1925357e3158d5788f61c346904d5180ee4182698c4a51d2d343600980f507fa3432623cc47141d33064d58521134d04860908a1a965b27fc1eb89ec816702cc03d48fb93f20ab44e744c98992286a386c68f08f629fc2878b36861b1a3c23d87730eba1cdc2af8edd1d7603dc1aa4255933e0cdc4c18d051a060c5c4cf8b2d19e203e469f870d09a60b0c66088fa812b0b0421d809504aa0de204ac2c1012a0c32596c3ff07e626dc00589a283ff1b343168d6303fe05d2591cb2d0ced0f961eb8b231a620f9266fc2bd19bd14ae36f852a9a971a144d94d09808a34da56cc9c11a12177c00f89ce8397072c56c4d3796be156269ac8c50b0934be81489f29a4f116c0314b7d9f7e2df46154d23857a0afc03d4d0f819e343a688c29f0a55343e1a182e682eb05d43a64cfd8bb62eca064c0c900f533d636c80fe99e722bc1724cdf85760afc72e844700f51f1e3e3862d012e130428485ce8f8f18b43e342c9859201ea66bc19d0025334e6b7842c999f18b432886531f7e22ac666cc2b0a121ad201ec03d1a8933062398a6c8f3b1e7439d407f810601fa65bc9c3137a273c4dc89c1137e179c2d58e1e996b0aec1bf4caf8d6a)) (q (ReplayFast.packedGroup 6 0x22e41ed8b5713e220243c88f0b0c5e1eac0ea81d7085a02646ad81a716810bae36f89af15722af4479892d003e2eec4ca8b6f05d62fcc44342eb95721afc36f8abd11e6007c5dd834505d62774147813085d72af447986dd15721b7c4ca8339053e1afc496801f0d220d144ee82eb0eca0f3c7578817170e2cac4c042eb95722af4479892d03521b7c49988f50dca007c5dd85d505d622dc45c878d0f2231b42168b9b122230da175c6bf0dbe2af4479801f17762ee41758740842b17f4396801f0dba1d9c2c98bbb0ed62ae45618bcb14821a445b68215110e277c60d81a097971a443b38593125a007c5dd876b132e0cbc2b88b8714112eee4968c6b0b4a1b7c5164baf9732410c63542eb8e5a1dac55c87670b260e0c1cc82eb110d0cbe4e48a0517320cbc45b88b90f1a1e4436e839903523b6421683cf0e2e1d942ea861a970f0aec39b872f19320baa5a0c7a11a622c6e3e181330b11191e30f8d3a85d725242a1864705d52af63a78691157a2c6c59fc73706a61dca58dc6e114721d3c5c386e116363ee255ec6e11f721d3c5e88abd170e2c6e0228b8f18192af603c8abd0e9e3ee43488bd10bb61db46c886e10dba1cdc18b834b06a2277c6d782ab179618ac5a04abd8dc228ba55cca050dbe280a504c697142524564ff85a5141100be1a8802e91e72ebc523489991321dac5d748998ed6291a2c9ca450dbe292a142c2c1126a2f6c32f8ab9028e0a142cd8c17002639242c9482d8d16346a2f6c5ed04ee165c2cd8507002517b60a28abc89e317b43d384f110591d1670e81b284b7274c4de82ab0e8a281c318862f0a7e150c46780b5018e02a4479889904b61a4432c425b8e5a1af402a84e70a6a018c504825b06fe245244cc745140e18bc3188543018e190462247458c6218bc2318543018e3fd2174c2e903c622642a182e708ba348a174c2e90e8a0bb2538c5d70bbe2eea4bec0c3000e25f2270c4630d221382376c6ed0bd6309a47cc2c91a3118fe15c863e8e8b1cb458d8d2287830f041dfcc55077e1d121e0c8f90a6a03541e085450c9e11742a648f991f214fa4a4c631129123e623282788e8b172462a853503c61d14175872d1a46232e22e86568e8b31540f185c90a6a14f4465417585761d1462a85bf0e8e078c0ba82eb1197195c72189488f67169481f46e988f61ba23c9c0610dae2ab2374ca7f0c561a34465469f95f203dc59f85588af7014404b81308287050c7144015938e267c3a78685002906861cc857b060232a44d381a10d3d15ee50a857b13620da41968399083e28bc6ac88b90f2238240c086851642292445987f3115a148449b897311f2132c51c81a711b6277c15587f512ea25843d680bb03aa18841cc90310efa2f8c63c469f91662d1474386bf0c3e0c0466089b3135a15c44c18c570f6515ee0d085ab060228ba0c9c6e91f722e0c0d0819314e20a7c3c985ab1e6a27548328a1507ba2f9435f857b0d3d1e4e4ec8a2f201e1e4c61e4b839706274c4d089dd13be3e946f786d297072e0c82283dd20ae40bc27c4b839f7241dc5c188c10d7e1ff45e18a051482409c4d8416782ce0652604c25b06f900564de89c71372052400a4bed94821f0450243018d7e0c025f1c6eb18112f263c986d297731ce45208a710d5d2e9e2228d449683079c60e4b01801626f234cc5a50a4e316434c8d3a95f72e946638ed487c30f846594ae586862cc254acdfb0e7d27de2cf8b2086172ec407e830b0c6a19fa4f4c051026115b6766814a805f034c2b6802e832b27a40ca801893d3401c0ca801a93130aac18f83a119622c822f6c5ed07c21d5a2e9c1310ba51fb623d8d0882632a543f6831d02611fb67fe87ed1529219e36e8c1c8fdb04c410f81310fda26ec43389d10526279c4c48c1b13ed262668f81308fdb04c470d89e91b9626244f787ed026127a6610813090cf219c6f289e8952b27bc4c48131008a1fb65c787ec90cf14c44f785a1200a27b409880790c66355c7fb413190ce27a400889ed152a219c4f481311e9d1dc63428529956e1c9c5e7413194b2236c4e889e713460c844f8869110ce27a400889ed0a4227bc5b6852918921dc44fb901f02622d5c48c861d03a627cc565c03b0ca52a562d089ee92d31a445ad486790ce236c2318691008a2d84270c49b092e13fc23184e101ae2d6c32c80611ca5219e4338b6f08c61a446e5889e90cf27c44d1868513a226ec4b489f90dce1f044f38a59008a118c3488c6f0eda126c4f98ddd13ee144c35f88668f831b9c3e0496993a226ec00f89ed0ece1dac4fb896913cd2a163828fc092d327bc2d28c1a929318bc03d47ed8ad627aa3f5c0cd16d11f0619682ab07ba2bea3b8c2cd13e21d9c4fc89a311b60cb44e88c4917911bee2df8f2a8a9b348c1754533808a2e3a294c9bb0ae22dc44c443df8df60f7a280c6ef07bf0f7c3aa441395c615ec39d41a586720692075c52901d50fb63938b40878b1a0c6a54369865a153211bc2ef129106660cc823686031a1454a42cb85de1faa163c14117d90b165dc82c885870ae468742bf95ca0b22142c2c1174d052e15c8be2819b0b0c0a5407b819a01ea09dc13b00f505060a0807a81fb03f403d40c7818e01ea062c0c500f5051e0a3807a815702ac03d40a9815201ea0a5c2c500f5026604c807a8037006c0a541518036) (q (ReplayFast.packedGroup 6 0xccc1c68131012e064a090c02f0ace294c348862d0ca6074c46d815314b204822f7c02f0c5a1a442d5865108ae11843298d2303c617bc46d8e1b099a0edc81245ef805e159c20c45ab805e159c50d8a3f00761b345ae84148acf18b434880930d9a2d6a20dc32d0835142670d853289bf0ae45f48d228913137c24a43598a8214fc0688a8b1d310c0e06982e8852f18cc7d440c981923ed20c9c6b50d721424260416186f2101c2028012817f0a5c298816106060a5c2988161005e041446d8a59017e3e944ec89d3012e375c09840bf805e0a5c2988161020a236c34880bf1c3618ac610811709121afc0c980970262375c58041938d7e27fc1ac8cb6817f00440c980bf14590c0e5198011012e386c79e4297852e0c0a264c087026112264ef8a0520ae272437a89b086b30f748218b7f0ea90c0e0498a10852f00bc082809302a628645078a1504fb1afc63a4161805e14840b085db0b4209f45ae82971cea292c52282eb855634920b0c531005e28e45b88a3d0d7e16ac35788ad162636740b0829791b629645c14161805e04142bc88db0d2218ac1498c21022e32dc1ac89a912c623a4493816113f909f60828b7102b327347258c7482a71cc400880971c3636c2074c079005e1db4074815913fe236c19689d914c60aac0a9862b15ba2e8a0acc8db00f21db4074802f0e7204140f485a10bb614842f788c1117e230c46387f31786207c60087910b0a160c13e83891d6613e425084a70c3e1a146a18b15055e254c46c829f065a080c0ac887a84fb23d44b7893313ba411450182ab0636332c14f81ed1736354c6958d3083d31a442d0802f0bb61484082862b18420c5c08b8753118222fc463881f0b0a160c2b189d70ffa19143c887f305561ebc34e827d0dd20b3415588d512c627f414f815912c22e6c69840e9820e00bc08288f1125e28ac500852111b60a7c1968d7713b628dc15583dd0c56332c3aa8add03d223044638cff143e1fcc6c587910e2234ac21590c701d22a5a10acd77146d05965678510805f059403c8691005d05964db8a4d02ca22cc5e180930ee6189452c89e50ace3acc2998a4681270854175402f812600ba0b2c165143600bc14b82eb96de1dcc1a782a7808a138214bc165005e08563488b3e805f286c10a876d044600ba147c11b1821088e34884630e6e046c2a1402f805e138210aca1b042a0114270807d0eda3e0c652421595d6286a0b2ca4d0d22059410a8093844614c4264876d0126291c652807d11bd088e298862b08323084713811785422e3c23d8117185a143c2af4215947e37cc5294165947e29346f986e4820b0bac55e81051452406408282eb157a28a400f8a1f042a1a4439c876b13fa05944eb821f16c22fd20b2c2eb020a287c55e8a29003e28742d28a230d7e085434886dd13fa26a40b2828f0262060c11186791d2218dc31a8013081a0b1a111c2ef1fa208120b2c2eb020a27f44d48321053e0bbc50f8abd1452007c50e85a514461afc39c82150dba27041cc82ab06d22ccc5ab83cf026218ac5fe81d30306088c14b4105820a05945e8818f8ed628020b2c10505d6085455e8aeb172e158c4fd41058dc6085455e8105136226dc4d6801f135605944d0821f18c505962eb86bf0ad6260c70d899f05561a62082c6e305d6085436e829f060619cc4328e1b020a271451c89db1a3a1afc599813117fa060c7858204820b1b8c44c81050d7e158c50a410585d60c0c4328899042a386c20f86910dba0a9c3158d2117fa164c0828ca1091204740b2818e854f1b8c339801f09d21ce417582150dba348423c84750ac60a9c63881831e160b24645489995d60852432c21515d621920c1c0850102180c0c146738dc6107c1af43038dc6107c39c8773042a1a44339840f0822004c7488303184121961758f008ce7085436e8691043e01141758765113219cc5f588648ce71cb418a867316bd226636e867708ea033439746e5803e01e452946e38dc6085455e86dd0c56348423a8aeb0ece286c37282cd1ee61d06164872e8dcb40d45b889ce8dc708541758aeb00e9164e32a81c11a890cbe35f828e85d70854299831d042b2af447982150ece164a10acabd11e608543b582ea842b085436f8691157a23cc37287370ed60d2c55842158dbe2af4479892d003e2eec348876b15720854443832f132e1b8c39b834b1836277a371cabd11e61dac55c801f042a068444342158dbe1a4410a8b6d132d085615d86dd157a23cc36f892d0d22041c3718737008a15ac5118ac30e5e34dc10a8c9908ee399400946e58dbe1b943488c510e82221c5b08d2e8e831b7c4cb86e5157a23cc00f8bbb125a2ae45f989b08dcb2af444c46e38ae22822175ca4105d61b8c3488b6d110d1b8e4d78a410dc61b94499896f15722af4479892d003e2eec36e839917320da419688b3115a22e41e787f310121e441b181a703461eac46d89af126625bc47a801f145a2774155895912c207543b28d311ab617542c142eb85d62ae455e88f3003e1b7c35f892d177626544d78bf3110e2dbc1a28b4112821d025a0c9dd157a23cc496801f177626545f9888711721e44043874195a627c2175cab90dbe24cc4b788f5157a23cc00f8a2d0d7e1b8c372892d17761a444d7829f05d62db439b834b110e0c5c4ee839917320da41558b33115a) (ReplayFast.packedGroup 6 0x18cc329804318521aea09bc217129e0db44bd868d0c6602340458c65047e19e40e48137040a256c1cc832d085a205c34c85010d12255c4bb846f15d62d6408b423f842e1a343198cc2826f18cc3468c65042e0724102823f046a3b4c23786ff0d522e2c32c8141026e349a237c6330cee11bc5bd813b026e11fc009446f8cb21acc22284d7028e394211fc1c9173e08fa10bc8ab03a60db44bd894f0d1a18cc04680890116164c4ad8399065a14dc21689771032205c3ec87f308de085c4ba82d112ae079c4a982a90cf231a433d8161167a2bda2c9c94f1156185c0e9836d12f61a34319808d011e14dc4bb8d45105a164c0e286bd0cf231a436e870100261c7c4418b2b08de1cf44ab838307ed185e327836d12f618cc372801f0c2e2a743a086e28dcb18cc35a86b90dfe30aa371c00b12ad14de19a84198d12128a1b6c68d1e4a074c1b6895b0eda25dc3448419129e0cd4251c7331612366220cc96b0772381c1df856f12bd0db6319868d0d9a194420f813919ea337c68c41599e4a032c1b684a282731a340ac8139083105663668f250c661d9c29b841911562a740ac81168a6f18cc36686511e4a01f429b8b7c8d331a34319808d0112206440d87d918021a6234ec4d90d711a662bf8b1d043919ce4b5833b067e0cd44ad8947129e15bc2b4895f0c9b42e44b14635974e398a30bc739005e1dba07fc62d01fd17be2bd83351d4917b603d85408b5718b402182eb16b5169e2f684bf059116662ba8a2a8af7146c4b6455f8c5a08a22a8c93b11fa29e228dc39116561cfc28d8739003e22446548c6b0c5a118c562451b87222cac39f801f08de33e426ec2cd066a0952237c46f16560e44005802f0e7e167c39c801f112236ec65487eb18d511be5a78b2b07221ce4156846f0e6e0c5c2a8873f15ea0b4c35e859f03a602d4329862b0a820044448446f8a36002c5a78b2b07221ce4156868b09ba1cfc23782d31a3a2454500446f8e7e1ce423788908a37002c3b5802e8a3332b440c45018a02002c570450196560e44585896a89ef0ae41798d791a7d13c622a8e310a85137600f802f040d132e00f802e89330b241bf4489805e294220dcf891ad2166a20ac8eb00590dd6534853f0a86233c022807b00c611cc2444305961e1c8a175c68d040d0a561df8e3884fb11b427984f70b05094e39682a9158d07ee063854282bf007431d819282b3007c39781c5015603b43b94121828e166c85f85ec81931d4c0908754817f045c6e9857b002a032405f8045005e05640af8f0f112207ea101cca7142907ee55e8cff03f61d4a0acc0150192045c0ac8a19146629145b78521069204d20acc015022e224406480bf005e2af45b7834904a6080c4e181591389094e50a8a0f04fa2842101cabd03f61d4c14a85711456148410a41fb917e2cac35784ca826b26d44e68a4b208e278a064c117026a18b4348834f199220dc01d86530ca2078c230845719be0ed40648062826b18b4348805102623c2c09a41e98d22068601d80e882cb27fc0d08a2c81d318b4074415f8d2218ac12941538d5e288a090c51914c5045e00a877281d307a432940158d2200bc0908153082a1db420c815f02ca236c08b801501d226bc5a389a119820bac4d840e9822e236c0fd80e917da277a08bcb6f0d22045a0fdcb6f062e27ec4df89d507ba0aac3e08a130c562b720b2cb6f0d22106455e804506aa2e3c0b281fb142a269c509820317860c120fdc69108322af45b78045171e05940fd869108322af45b78045171e05941aa83751786132c61883058582187c342866308ce2d7c2af8ecf0932137418285130a363a6c1bc88ab0ca61af4438859886eb230460787530bb628bc101c8c1110a206434286f91ada324c2bf8203125627fc47689c31322178c14f86d30a0234e453a872109a23d6a0b2c355008a25ac4978a39145626b45008a1115a228dc290829f0d0a059444288c10da61c84419850109e213442d341658c3e0b0441d8bc30cc6119c5af855f0932125c26e83050a26146c22887211d3614ec441859f10e616643a6415f9e02054c67f802f0d22048420c8abd0eda236c71188c3118e30043c8815f02ca106c4fd89d5134e26fc1ee831b053e0dd220dc5a1135628bc07489c282cb28e44d6841b1421057e3b686910242054c20c88db19fe00bc71188c70f2222fc40f88c10ffa1fcc55e816502be28e44d6841b81d2271220cc62d1e4a1b340f4c8ab0ca2333435c416591b6054c67f876d024200bc71188c1117e231c3f987fd1786207c3c8815f0ac6270450e89a9144607a40b2415f8f1627ec4ea895f142a239449189a7137e283450783dd06360aac6da8d2d053e160c4b081ed02be34c220ac12113d1045e315811682a715ec090c69100fa048429b8078824301f45b886910196048430e862b0eda2d840178abd02620114477861711822f0c7808d3708ce198c3428b471342330413d412182421a445b880451e0211cc69b41219a461cba065c62d1e4a1b347df86511856118422b80851002064a017ca3f005e159c50d80cb16e21052065c9b70d2200bc065876d14160a7c31685ab0ca6074c328845708c2159c4e787c7083604c447d8ccf070a3ae4008864d043e1062065c691005e18b42d5865303a6194422b84610ace26dc52980cb0bde273c4558121133a)))) (q (q (ReplayFast.packedGroup 6 0x1a445798a9116c2350c73f8916828724bc32d814312560044498890b091e00d401980370e6e2d8418b834f122e247c1ee82fb0ffe1ff456688191696365c49b8281983e04c20a1c0350066176c140873716c20c5c1a78917123e0f740a14281806a00dc34086e7177907ae0f58685121d07ae140892b0a4e196c01a8033006e07ac49d8305127e0f8c2aa883f1086207c56686690cd6187430f86dd126e00ec49786b30b4a3b421f1c5d7125d0c160f5893b050224ac2938549006600dc3b3894319fe2a7c63f4281850207ac49d4281803e250c49785df050221044608be085fb15ac4854281803e250c49785df050200cc01b85550e5215ac48584ab122e29644a180350066247c5b983dd05f90a060f586911275096632b82178c6218bc0fd41eb8ad224ba0cbc68d0c5611ec5aa84930a062cda09bc563141d03a656c89c4815b10341bd8c91126a0502044c6810ca101a6040808302c2065a033c47b0d3d019634186df1541012e1df854508ca1174592854c808f252c07489770ce6011a024c2c11c05011e044806500ce01240348047009604dc4b280e912ee1a1c373857f110a2d14535408f85720ee4793408d8d0e1cca045c2b917fd02264bf806500ce01240348047009604dc4b280e912ee1a1c046808f015a25ec044894f066a11fc2f7830514d6079c0f8895712e6228c316895308120b0460087210e460c5436e86bd0d6a1acc37b823b0a0e335a044c0e912ee0b3410b80e912ee02b44bd806500ce01240348047009604dc4b28687011a0224045833b14d6128c45188a70f1e1e4410e8f39085607ac0f8838b03b60fc440587ca815b25fc056876912b502b607489770e720194033804900d2011c025813712ca1a1c0468089067602b41f1821d04b20a021f1c0e912ee0cec0328067009201a4023804b026e25943c788a314d509664a780e912ee0cec39c806500ce01240348047009604dc4b28687011a0224047821d1b3207ac0e981db0f9e21e41f18259103630043908b1915b50f8e4b582b901d225dc17283431edd02b6074897706760194033804900d2011c025813712ca1a1c046808b011e3a1c45188a718021e3c3c8872115b602b479c842b0dbe0e1436583f1102221f2074c0e912f6164c4b5806500ce01240348047009604dc4b280e912f61a143a786e70afe220458980bf1c1a159c4b3823f8bb616ea074c06500ce01240348047009604dc4b2868501d2258c39c896b047e259c00f836d8126004211fc08d0116023c2d285d710be1af435f89730c5a25a430b40e9847e1f645b780e9129e0194033804900d2011c025813712ca1a140468089062e0d1410e828183e2254a11fc0e9129e0194033804900d2011c025813712ca1a14046808b011e206442e88850e421b74373897f15c21dac4b5895b0b4a186c2ea8765079e3abc2158947064225c44a940e98d220194033804900d2011c025813712ca1a1407481d3047e221444587d90f2202b44a98b6f062e0d244ad83991e7108fe046808f0e461c8435e8da7020903a634882cd00ca019c0248069008e012c09b89650d0a023404786990fb2221439187210d7a0414373897f003e03a2056c06500ce01240348047009604dc4b2808d01120c6c0564137826e0f8c4bb836d1a321cb4045808f020a10640e2868b005a018402e823f12f601e4668876712ce167c4bf896b0bb60a0211fc137047e256c1b6894f009201a40258067008e019444a86bf0a0110661f18977026e08fc4ad836d129e1b8c68c872d08de222c34587911e720e144ab8f1b17b618d416443e3847e256c1b6894f0dc63464396808d0112023c3448f7d0832228c45381d318021e3c3c887230e42087479c86bd0dba079c1c286570cfe255c22288f8847f0db44a783e3047e25da1f1c293008a0db429984e10c990db6372836d1a320ae44a982bb12ae1b8c046808b0dd20f8c4ad83d10a3210aa1f1c6e91a320ae44a982bb12ae0124034804b00ce011c0328137112a1bd41f1897a8deb04dc371804900d2012c033804700ca0c1444a43e38ed225fc37083e31a5222ec2bf46e5826e346415d8957128e1b944bd8c4f011a01e43b6876712ce256c4bf83e512d51b9668c82b912a60aec4ab804900d2012c033804700ca04dc44a808d011e1bd408286bf0e3e22043728b1312b62a0c3b5897e8deb1b8c02480690096019c0238065026e225418289768dd3346434084de8dcb346415d89570572254c1e8894711161e44757896a8dc734643718c2312ed1b8e19a8329129e0ae44a9469997023662326c95f12c6158c4b546178ac6257a182c08d011e1a2435f8304847f1a3419a862b047d164e3b3897e8a6f1d9c05f450187320cb46b98f3888df0414046808f0e3e15fc35e86811b590db670d897684b30e0c1dc8f3912b5085e12c895a826f1a3409b82171f2225dc12cc96b0ade15d42b4895f0c9a251a10bc68d0c66256c10b8977067608fe046808f0d12106447181d31146194c6008c72842f04dc4b58e1b128e01145c7856b12c504de10b836d12f6253c3468633011a022c09b838308de194c11f82590d7a2dec33c88a5074e256c39e832d19a50c1618288e2826f04dc237c21706da25ec3468633011a023c23786530dba1af402189670e3e220c5958c9b12d511fe0468089066a1e52237c2170d1a) (ReplayFast.packedGroup 6 0xb1a0efc45d015e3bca041c1450106117416480af19aa2bb2041cf0b028a020c576872d057607465c2865704ca3022041c19f0d22020a0cdc2eb0a8605140cf8f7f0336074466a845d1b4a0b240ef80b285d705140cf85971efe14f417580838106098c5f3862f0be1081e3758d3c838f0d741d783b1040e00b44fa8207038e0ecc1d882eb10ad08a60a3859a840f1d2c3a482290c5a18ac3178631040e051c20d86588aa30d0c0788dda8a9b28ec5128f090bae007c518402b9a0626cc01589e08a530784469451b812602fa20cc44308321f0a0b8cab702e114661cb8b168a07270429389c28a032bcc5488528864f0ca40cb42fb85da065a072c0e5064e0bea023c0470aa10006000804717c5136e02380011a6113560238001153100fe0008047007d06960008047034901be000804700dd03ae02380ea897300042fd44a38002344a249c001008e216a246c047000216d2096c001008e04b2243c001008e211a23fc0011ab50fb600083ec88df000452a444d80021e1220cc0010f051006000877c87c7011c0008d3286af00043c0432980021dea182c001008e29d217ec001008e1eaa176c04700021e9a173c001008e1e22172c001008e1e82039c001008e01ca151c0470f45014e02380528527011c3cf41dd808e1dfa0cbc0470f3505c60008778829b00040238b6a824b011c53d40ed8b7e09e422680ec8233280453889fc8223071c0e1869d02bd01b65488674806f3f944fa40338d76141c64e4005800a42e40198037023201b41c18111000a42e403683b508c2065c25c411191222c8455a406d80da001485c8033069a04940338461028611cc317844f09aa136c25a8089092a1ccc451889b159a2a447bd811105ce157415480df0ade30120a1cd2305f903de0d780f7023d04961a6892880db001408c812500da0d340a18ba50bfe05c40d88063052611cc2ab8d23154e05340ee8cc90189077669182ed03ba02ca149c55d022a2d7a0b8cba5080217f41a6843b0546035c03180cf023e155c2498cc908ae05c20a1c34d1912156c6648760824b001409281b100c60d340a18473090e348c1494143869a078c0a1429397f2192a0a1c14305d9094e0ca855c824b00dc002834d0e62094c23b848d0246049407b80cf0026018c151843b08021dba129c119006e001485c85590b960d346198ba50bfe100421d82a300c6033c0bc8d6f0c0a05440b8c0c50ec2047a088c1110ab9050e087855c8233007c036cc33006f00141a68731077200dc03681b1028604640878af9040e094c5af8473125203120a1c3b902860bb2036c739000a0d3439882e5171a42d40b8806d0b8a0a4a172c00507720d3439880cf00da094e85a814305c901b61dc8739069a05c421982931516094c557858d05463e3c21d4037806e00143b4806d0e5a348c85a84730aba03dc303845719b901b61a68b8d019e14d201bc00521721da41dc806d00660d343a68037171a0b9406785cd09c6136418281c70c5e0312182c005060a11cc0f080c4860b078422780c4806f1cc439682a905760af469190b5006e11cc2ea87330aba226c06f80f716262a4417c860703ce25748278fbd06ae224a17ec0c505cd0a4e1dc8e06800b1cc452b80d3000a07aa13fc6891351094e1fa8c8f04fe10ea0f5c0351e3101b60f5806d0b3e37ac543406d93b607ac4f1803305262c841c1825300d90a4e34489a083d7276c0f58253806a18a20f5c3b900db01b44ed41438a6a2f12036cf190c5100ce036803306523f4a036c0330652276c85c8eee806700cc4d680351b8100de691872d0d02323201acd2301a62fea019cef11f6100165a883b4800300140008aeb12650016491846f00da20f40028927006600dc01a8943003e24ac29383e30aa900d6000893318420c5c497806d107a2a443478005124e00d401980370bbe15542b5872912160be4255891680db01b448f8005124e24bc00089330d1e321c17e406d915a00144938001126600d4019806d122e24bc2b5890b1c36244c155831905f21ff4460814316ee250a0a1c01f0ece24ac5ba893e80db0004499868f000a249c255890b0ad624ba018c68f05261fb2002c0011abe24ca000c0050002244c0a1893b03d6249c497856f0aea248c85c890a800b247c0a1893b006a00c4002890f0d0e01ae5db878f1146238a002c91f12760cec48740039cae118c4a485428003050c49d8683060a250c0a1893b0cb600d401b8001123e0cc4399889d1146226c5668a911a8619ac322861d0c3e1b7449b872f169e0b04066891b0a360e140c38a6f04a5000620c8047060a250c00f892b0ed224fc49785a500da0014001806b0002232444e88a31656207c28d8acd19361ecc6518cb91a861b1c48387870e4a2c6a20cc14312761064399446f927615bc4974305828624ec1828419866a243a1b6c47301990c160a1893b006a00dc34186e71b3e29aa0a1c0350062243c0a18913060a250c00f87670ed624ac49f892f123e1694342832d1b0a2e62182c90f0cb600d401b874f060a24bc37386850cd62b3446187530bb60db449543058286244c4878035006200dc3b6891f0dce1a14196866b15be2eda0a1c90f006a00dc0a1893f0ece1db403e8943123e246c373868515d22a920a1c90f006a00c4019814312861dac48f868516e2242c19c8bb70faa)) (q (ReplayFast.packedGroup 6 0x17543b283cf06d203a41c5828080df083403781938b3e2974274406f84361afc08c8233053e083467f8105026e1abc45a88b918021e4438f806f0326177430988e9039e03a45b8898f067234e4488839b02ce11bc74a870c839f0a7c196860c80df08cc08c86bf0d5e22d460086d304c20a7c27788b90f2222b440487f3041a04dc4788a1f0a4e17a40e781071c36087c5b780e90e1a0c5c1cc836905561fd421683d912c2057403784db0b11073e11981190d7e1abc45a8c010da6098431586910e7201147808463039d0c4635f88751166104a15fc16903290a463168aca82cf0e0c1c5863f026210245ac8167166909fe3178147213d098651b8193144108ce4d681931351086e51c8a230327177c2eb802f003e04da0c8c2bf16d1054e51b89ad185e3dea08fc5bf002e04fc2d38b06817b02f43b4876d02a63c1c1d48c550b8e16fc0af823503220b24063876106f210d4218811e83231154239863904c2150c8628191065612520a9cea702a626ec0c984730465064e05e819301a2031c0af821a83271da44fc819313da27bc2ed876d13ea02f42a0815f0ec22be44f886e7184e0cd44d1426188fa3202119ca6d1299086e00b81af96920eea0c9c5bf1f323f3400b84b70775054e34081118ed21db431686cd1e4a1944232845d07761bec0c98e0704ae315207ac73114ae242407a85690222240c67883351ace118c0a985430e66227444d8b4f1626383451580b501a214d40c48a3718fe28fc2318a5d042e315432b826103a622ac16a82ab215209244ed41538e62295c07a856908c633c46b3811112060cd44848cef0bde1ccc4f7889d11362cac589821b0556276c52e859f035e2c843578aeb11560e0c51c82490b56054a10dc4630a8602d4399889d169e0b540e98a5d035f167c5fb82171955053e2e38c550b7e3a6c0a7888882bf171c62a85bf0466057a0a9ccff11250446398890914ae034c10d854281eb1cc44848a5701ea0444481812381a63042088c9d705560c7c2318a5d0a86233c2cf80b5042e26a4471889d16562d3c091908681eb26a40a989fd06761cc452b8909035e240c471889d169e2cac07a821b0a86233c29f80b50b3e048c0888e0d18aa390c063801b0c5e195c0e988ab04c229cc16a89eb05520dfa10dc73108c6295a0d7c9010605054e3988909068e03d44d48a5708c62bac52e83030a86233c2cf8903016a0cd4471889d16562d3c09181111c1a315472180c70622006c32b881303a642ac16a41119656167c2318a270d5e288c2d5862d0ace195c088802c824714d45bd8153144d03d613f89a90e62295c48480f5080e0d1c0d783fd02462e241898d170082240c0f3833511c6228c3c7821d04360a440e9843b08c62c3452e44078e62295c48489fd08c62bac52e8a210a86233c2cf80d312063a1c44e8b2b169e101c5cc8a26880f034c05a89a90676315429a8e43018e18bc32b81d314e60b544f582a9080e19a2325c5db0baa34044c88d4d13b115962b28a1c8c8b15bc51546158a6202fa24dc39708dd05963cc82fc826f059409b89ff092f1dac05f431d889619120b2c13713fe1db43b58092826f04dc4e1869116e201140b282a788c6227a0e7c2630ca2126c0e78b950db5073e328849b092e1b3c47f4165945604dc4e18b711afd04de325802f0d3226444d5829f054e276415583190ece28cc1cc82cd1456107c0e78b5703a62dbc39a8223026e19545c8862d02c904de22b864b005e28ac3b382cd0d32264409b8a1d054e2764519831913560a7c0e7836907a204c4111841f063a02bc0b241cf8732224430a8cd3039d04de51581370c9600bc3b38a33054e276434e88b30fe60c6433f469d8c9600bc3b38a3307321cfc5d78a81112218b435e89688d33192c0178a2b0ece28cc15389d90ae2283c18c81cf11661fcc33fcc131c49073e1cc873f175e2a042cf862d0d7a14fc2a08dbb0e5e11940c981cf01550a9e51588db132235ec46d82cd054d19ce318862b0621192e20f864b187d19a64558dbc8c97107c325874f0cb30f0408b464d8b1a045a325c64b145a1d3c20f811709c2347c022464b8e9e270c20f89ab0f82276408b850191b60a9a191c3231d5e1a1428088148c8b11f481b4635927a0b22314c2bb1975180e04280810c05185e1dd8e068bf726442eb8992865f275c4fe8a271352288c544832e8be30e041418c8a89ff033407e8dda854b118c24b849b09fe0a9472b45b5938e27244438861201d12e61a8830284a3094425c43c7878e065a2c9c035111906460c886068b1b138411180448aff033418a43118c5e03c4188456780c22b222afc0430abd155e37f86ba817b1d1c05e8a8a8aab151423283b48447088c27044b39c522f1c46642e981a60d0c1744433915e3ca2081c40f0205106e06a89491bc6018a1dec2e30cad0e7e231849085d706741de42658c761ae2127c61f0dce383c3a988c1117e2f0c439866309e62b8a085c1050215066e160819b0025077e0eb839f18950746219824e8337101c645410b8dc22922041c083033609940858da5153a362411a8e8c82171174317801d0106066c0a2808119160aec0e88f7f003a02047468241021615140c884b31d3605cc75083cc810705140408f0b01063a347bf810b033e077c2a28265096612fc031824102e60642132cf0b015e) (q (ReplayFast.packedGroup 6 0x261c4ca898303ba1dac492898b0576059435f8b69132d05960f8829f0d0a14842d885311302316445988b51172073c3ec8c010f2208741038b9b02ca00820eec00f031203a40998615026215c43b58b71130e26544c5838b0ce1073e27684f509f907365b88188835706245b881aa8397260c56a89a4831303a40e58133137218543b581891379072e30a876b039603a40998615003e04dc290800f0b622dbc18b80f38d22054c08281cd13a63e9407941cd855636545cc8399116622d45ab87af1802074c30e861f0ca626c435e8b14839703a40998615003e04dc290800f0b62277447a81a50556280c5cc839906321fd445988b511722d5c06087af18021e440e9861d135e0d8c1b4829f03ae068c1ec846f0d22054c329810516f106264e3899f02a61a1414f85b481d314c407481891e0106963b58614831314cc074c6151c361dac07486150ed618ac00786150d1e04cc0c481a5003e1ce40e687070e12004c0e78b2308ea0b1c0e541cf8c2a1ce4099868f001e062400f8f1b03950736027867912a21cba0e5c1310ac60cba0d2c1330c2a1d7c5fe81cb1d3d04ce099821f026618540d581a5035b19bc5d241a58c2a04cc10081aa831f120c1858560826704cc00785710ac613ea099c8db0c2a003c099876b1e4504ce30a800f026615c44c289951306054c1808996826714c41a2872b0203040427f40ff813a055c099400f834a03fc4e289ad001e28dc0a98a390602063a0a9c01f03d1003e348815313b606240078a3882a71a4429884ab0c863c02007c6bf0c5626b400f81370a4214c427480ff138a23c4155831b0ed62804186800f07320da400680c116ae0f641ed879d03ae136a07fcb71008a03fc5c78f0281ff1a440d2876b14023e0c0a9803b0c5a03fc3288cdf0e5d054e51b89ad0d0a28e408286bf02a5069639c81a50ee506ae2988f00834b317c39c874f0a3506860a0837a83271bbc0f68cca82db07340b681e4826b02742c2406f80de146a08dc463042e395a037c11b0d221cdc3b5806f08c6395c2a1821712920d52037c06f0d22007c5ee8b710342007c09b8a190a42046c03781351489064615d863103c23d341488ce50ec9046e3488a3d11b6266c39b8eb7068a138452f40758ba21502037c11b1c361a4410f818900de01d20c4c01f0c661bf433c867708f211d464e8155850607f2037c11b1c3601ba08dc533112d03a6315830c81cb07040f240758c562964186807480df06242318b6f09c210bc022811b111e151a027c6030ec901363178ad2807b0af4709400d809e00f402685d500de33fc1a787370d160034242864115a501be3b5804c807b013401e876b19fd00f600f8051026201bc78d862b0d1600f2037c23301d2007c028813100de1c3418d82ab009a010c017821b0baa3c4437881f119960f3c78580e50e5e0b2422e8b6f06a62f5a072c72d04fd01be02685d506920fcc5ed82c10092073431581e505060e041bc8147074a3a348384043809a17543b58cff0086157c31681910a0a1cbc0988d2300a1013e24b804d841a064c02688b302322e640748b71009a22cc348873b0d5e1af410d862d127101361068cff046604dc08c85d50ffa01bc0e785d70bd223c4102826102aa000436e8765079e08241b480e9009a0e2c1cd839d02ce04c40ee870d1cfa131c07284cd0bf501361068cff023208cc09b806f0baa055436e8765079e08241b480e9040a073c2f285e904c21bac17687c50002175c478804d0356013c5948817034a0a020d5c04d053e07740d686c70355013614f804d0d9206ac0d64209841a33fc037862d0baa081401d81550dba1ad41108765079e04dc0e785e50bd2098437582ed0f8a00042eb88f1023208cc14f857d0b5a16bc0ee839b035a205c595880507ce0d940748ad3026106b62128429067206b20aac5d5041a33fc0378205007618b40aa896909d10816316868b0dfa3bb41048d21183a314c72886b3117a1aec6e384c31cb10556106806f0c5a33fc11985d502aa099c340868504c21bf47768209183a181459784110409099e0aa81cf041a0464119826706720a065b885fa84cf055410681cf00de33fc5e187fd023208cc14f85d504ce0a041c1838b02ce04c438682bb1cca1dc413086fd1dda103459742819e961092133c1370bae23c42f285e90c5a33fc11985d5079e3bb4130826710da1c320aac20d026e073c2eb88f10bca17a4037869317861ff408c823319fe0a7c3a785d501d20e64196836917320f3c45a88ad11723bb460088030f22098458a842d0d0a11a436486c705fe099c0aa81ef0a9619aa0aac2fd05da0b940398357032e20343f382b102aa08ac1f84267979e0f641f682fc839f01bc08c8233041a33fc14f8739143e2a240e786dd0dfa2b3c13380e907320cb45cc88b5117230043c887210c2610b2133c267041a33fc03781cf0dfa2b3c3498d070dba04dc50f85d90bba1ce45448bc30fb20464119829f059a0a041cd816708421c340f88c9507b208640ed87cd06090a0614f8f4b11622dc44c7426780de083467f81cf0e0a1c0c00986fd159e1a4c683875f0dba1ce45448a1f17861ff4119811906d22a6c074870d04ce059c4c78f4b1a71073e0e7820d19fe04641198739151217543b283cf143e0a7c7a586110851073e1068cff023208cc39c8a8900de) (ReplayFast.packedGroup 6 0x32540ec419d806627fc0ae89ed07663a6c4318a350c5a00cc4ff8137146205744f68aa90d6608ec2588013158603d208dc085146a00cc4ff8137146228ac0ae89ed06621a0c535889b114e2a443c8811b033a0f3c205840d0812336c28c8425084e21244ec8299034613ac15580dd060a15bc3fb809b1ae106765198a2f033a28cc01989ff026e28c4515815d13da3a6c3a58b490501067609b8a31145600cc4ff86bd02ba27b43a6819d16ca08d462a8280833f00cc4ff8137146205744f6819f16c9067601989ff026e28c40ae89ed0eba1c0c0af8c8901e9046e09b8a31145600cc4ff833114d6226c54888a318021a0c35e8a2f146605744f688ed07060e541cb811b033a1b743ae8d7502f602b415482c113b207dc23787210846037406f855b01e906761c1803313fe04dc518815d13da1d345b2823b046a31540ce8a0e833f08ec0cec765174a159208dc03313fe04dc518815d13da0f3c20489d9055610744d5408584b604dc5188a2b010a08e42ba868102362642042c03313fe22745958b991bca096a019c033145a0bc409b8a31010a067c3a78601010a06740198af91459067e51a85ff01e902160cf86070a1e00cc5168085165d067e0198a2d04c22e9438482a082bf3244164837b06f2050411d8848806704dc5188a2b050200cc519815f026e28c40cf8a2b04c202f413f42ef8cca19ac310846c82bf0bbc130830702be2762183c137146200cc5198769145e187c51a86e712f226aa177c9ed006628cc0cf8ea68067067c4e18a2b026e28c4147803313da0ab41c8856f141e29742cf8c18856f32243b04033826e28c451580330501084628b821080670d744d5803313b2057c1304033826e28c40cf89c3051e29ac44d8a9111462b3444e8b4f0d06107c51588ed05563acc0f881df05ea0be4517818b006618b40a68c9512f218844c484870d7a1b1c14983570132026c22e9086833f04dc51880f5033e0bbc51581371462001413f4239826e28c41478732833f27640cf82b713223534285856c833f276415b8a6d1321057e5158137146235f413f415584921bdc11d8ba4829f17240a74033806618ec00e8a2b026e28c42ba80f513221edc57d870504723272019c01d006618ec3a0403393da28d401981551466061c028815f03c209e42328d6282ab04dc518828f033e22740aa8732833f0a3c09b8a31006628b431d857b13860554399889b152226ac435886d13b1055615e89aa806718ec00e81550dfa067c776803303922ff20cfc1550dfa18ec00e819f05e105560aa82f1826e28c453f80f482ab180431d801d05e2181c287850b209e00cc5d8815485e3067457c419f8066067c0e4904f1d51098e5158137146215bc131421b9b76086a15fc2bf07010b9609b8c2514610a36146819f0a1e004a168c3c709510b1e1fa8c38857b04dc518868715d628b215bc1370b3228c2153ca8f0bd90a3e09b8a3113560cfc4c88a2b051e0c5c2b78303141d0a4627b80f90ada052c7658cdd0ac10a3e09b8a3113860cd44d5425b84b6283a13fc575132105f61bc8381076606520aec17d02ba060609b8a310d1226aa0bec29f1355057613f889d145605f41e889d906ba107c5968a3507a60f5409b8a31169e0cc4156838505a6229c3c888a318022014476842d02ba06a44d5896108de1c8456d8181145a190c07a4181855a2584198838505a61b7c0c087b50fc215bc4be42818ade283a0bec385026e28c4198827f114e1e4421382ad113a2d3c169815d15fa354c539880506c23dd40db817d013a360a13fc1371462099e19888e31355098e5758a0e84c304dc07a8a3084b704dc3228a30843714fc2a0845f18ce018a090c23b0025047e2df811f05920482039c0731bf9083610d820d008a1a4415342338782138210ec767022d047e2df811f0e923622106c48f0436083439b421b93aa003c4f1876713aa003c00a89e2841b0d4414784e0818f36ec2a0853f018e0344232863119a1082615c8ab2840b119414a42018f5e0f8a0feca170a420e22048c33d012107de0fb83d905e907e653588a70f22228c566889d169e1a0c62582d1120a0abc13581f90cc9060638a8001084a060421641ed91362c4c1ee8b4316e6228c566868707be07b420e875105fa1c9c15b87bb05e2154c07741ed86761a1c0f887331526385a0f4c9bf029628320eec4571a45056e463879102b5073e3828ba4839b1d9c00f8a45001e284c3488a5d1806304472b85670c622524447802d1b7d06ae25085a90b0506463a285410a86138c2e8816b157d06263188bda82cb16cc3624133801e27ec16685010e72003c4fd82cd14ba118c348825b12d2098c01d888e81d30d5c418402381360bda007c1650baa06ac0c480e90266185400f8137216a1dac0078a0313a6269434281f116e21a440228d3716d2119c0828a050cd62f0c188400f831218540d5876b02ca175485a800f003e04dc2ee85d901d204cc29085b103221cfc45988b5117220ec5e18c010f22008c5b88691008a249469b846716d204143f881cd132a06a41b141cd8d7e14842d88307094e187c36989a11a7619b415b81248047009c011853a832306240b285d5035642d430a80e907060e2c0988e6516e2013434880451a6e11dc00981911c6e156a0b2c00f0ae2073407481890266003c30a801f026e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c24e844b0b06149c2818a1f13fa0c6425981e70d1e19ea08fc01701930174025404f815e24d41b886390076307c00c8009001a01bc02786bb0d721b7402486bd081a00bc06488bf1656046a027c0af003212d42238920807702bc16389350c7212ec1b886b90aae00ea024cd751a8d006600c82c70b6e12f42de8e8d0b3a3a8411a828d06fe1cb47cf4019803e036c08f8772801b003400c801f00920a142df85bd214e1dca024c0491d6e0d2c1a48345003201e4160800d0e5e1c2c02e84f10c6218ac6088691028e1d14152840503a1012600c807905820034397801f18421c2c030877307e60124750816c803305743b38019009e0574204876b0582159c0a7817702ce235c59a819507020a0c0f28ab31915053e20482c104922d640b58195062a0a0c0f28ab304810066027815d08121dac00682c1029e159c0b28f1b02be059c5ac819902d600620b3c1770799057e0ae84090582235c0af8b3482cb324431d823d15e1013e1608b6902ba102400682c102ca1cbc0b3804f089203f2027c04f0892401a027c38115da322c630804e82cf057400682c10ece10243b58b35061e0d2c0c8416582ba10241608f1b02ca0c5407d8c9f17aa05a40cc801882cb05743b384090ed60034160815f0e86235c1a587450a81057e0e482bf193d05760ae806f001a01f42c6415d86be01641a48b3b00920fcc160815d0e5e18bc80385f082bb072464f83811df20e9c00c41378c562f6a08dcc9b0e7a27141cc8a00801b14dc037800f0236107c29b87730a6e01bc00780970ed6102444889fb02ba22e43c8800d0a9204dc4df81e902ce19f209bc00f13f628441cc88db06cd003604b853700de2244007876b13f6057409b84090cbe02c400681e511ae054a0aec00f17321cfc0b389be801b14dc037800d001e025c3c5876b1122002445688b910121e442c2812716b2087c1c1867c826f14dc037800f134e025c16081370ed6102444889fb02ba003404b878b001e284450a80090d7e328c45a88ad1802202436985851426049c0c18f1b19150576007876b13f6284450a89a7012e002435f8ca3116a3004369815b9abe284a09bc537012e00bc037800f1122311c017800f0405046e31289fa81d31d9c3b6807d0c99039e2ea80e70912176c00480e900f20b145b440e98baa071c3a6829b0b2d039e3b48767140d03762498319085a3a541ca82fa814b04c44fa409f929200ca042c4a709420c9a025cc55043500ce2a2804b08ca193c13c4009810a270c04f889b1626002409b8a31145600cc2ba80f51322029451682f11aaa17545318756814b060409b8a31145615d44c880f5006627fc00480851386027c44d8b1307c2228c56680a513da26ac0f689d90c960b0453680f917b61d5c233861d079e33aa04fc137146200cc13389fe810b04dc5188a2b04fe02944f68085075e05d412d4023813e008a042c137146228ac1408137146228ac01989ff001202145318a3313b20c9408380a513da23b40698deb14d2167c27183fb03a626ac15e823905ca2c8444e88a31136178c1cd8b2b0f1e2c4c0f6826d145a12340b28abb145d021605289ed057604dc518803313fe0d0c4d5833b093e0214519825b15ca034c15e8465070627dc2a24085868602944f68085093d02960528a33006627fc09b8a31145605744e1856f0aea283c4c883bf1bd502b61a182b9164a0b0c67940a5806627fc00483d714560a3c1c5860b0eae056c6d9400984b600244e18137146228ac2ba812313210286318862b0aa1021609b8a3114560814140406585760d0c20482c316b2065418740098012098c5164009810a28cc01989ff026e28c4515815d13da0cc451a88ed015a1a4c30f80090d0629ac36f86c30d822274451889b10e630045668a9117e221540f3806519da110407389d90de63acc64a80e9014a028406e87f707b60e5c211846f0e4103ae31788ca81d30cc4194844d0f96065c3e981d9072e07e2073c40905820c54782872f02fa18bc80380fd15da322c63080df8c0639b2032c03313fe05744f688ed05520abc15882ab13b2102418a817d04421a8c279843f01d212a2004c03313fe04dc5188a2b066223b400482b101bd002601989ff026e28c4515833111da1a0c5358ced0dbe019406f889d1146145c28a8009014221cc60087f715c60f2c1cb82d081bf187c3418a6b0dbe019444e88a30a2e14544398acd15c61a845f88855087e12a40dd80e8815b00cc4ff8137146228ac0ae89ed066228d44768a2f02361a0c535889d1146226c4538b4f18022a443c88207015a0f3c205840d0812146442489d909d60aac06e8db51aa6037c0fa80e702be20d40758a1d19ee02ba0afc6210cc20ca438d8517032d039e535889b0d06029407387ad08de198455040ad946a02145198a2f02360674056815f141e1b340cf415f806627fc0ae89ed1c0e1d1c0af41a38e9a057e5b2823518a902b601989ff026e28c4515815d13da1a0c1988a6b114630041038acd11da1b743818d750e361c740af817b015a145c28a8493087a0c1415482c1072e1fdc4ec80b9192a10020ceca35006627fc09b8a31145605744f68085146628bc341811b066229ac4518c01040e229c3c88acd11da0e0c74d84c7033a1b746ba8bb50e361c740bd8515053a124c18282fd0a321f343e8807303f2) (ReplayFast.packedGroup 6 0x2bac780402f800e04c4500807d020e26b45b78075143e01ec1a2820d15461ff440c808700de1d9c5b7807b068a08340038131140226b403e810700ea287c55187fd1032021c03788c1041600bc4a28a8307863d2467f86dd0c6600e40768f0080f701f40838075008a13847818a1080eb001c0988731140201ec4e289ad013628dc03a84890d0a020c0378153012d020e04d807b140226b439880070262020c4e2407b800e04c45b78345041a26b450087310152122404d8a3700f63452054c00702622dbc1a2820d0566082c4d68a01053e01f419c80a9017e2a9446088c70ffa1e4417b8109085502fe0038131056626b419c81050c662b72054ca371e5a0ad204dc07d020e14ca04bc007026228e4082824a80ff001c4f4407d80fe14dc03e407f80fa264c2c9807e810728dc01d807580ea2bfa03fc07d000e04c43b3805080fb264c500806f00fa01fc40b8a370106087c1064083935a001c264407f932601bc32d800700fa1fec46d867480fb264c0078a11000e04c42bd84b9138901ee1c5803080eb1b9c80e4049946e39bc7bd4043838617e200ccebd10d1005634882a4801b003c0184007809206940248019012e002400a8007001a083450a8a13134e3acc4348b2b0086328c508404996de012400c809700120054003800d041a0d5403e806f001e285450989a7142201566518ac11d65012652c8019002a001c5b8853700de003c50a8a13134e26fc18089fa8033006400e862f08ba012425c84ac8093006422e8543119e18bc5698e3080333c2c00c8fe11821006600c82c9016601ec2c640199e1602a4608401595d60064007806f0ece0064007801500dd006605f801900631d9c0374019803227ec0038a15012e00240188a11020a1afc65188b518022ed44d34031934e00c44df8b71131a14cc508856b141900c600c89fb0732003410682ab06421a0439c800711ca025c3158a1111222e645ab88b51172074c0eb821318021e443298b9b085a109435e81a707b20414237871e803300c400c40438eda01ba00cca0d14b23212003c019092e001a011c6bd093a1e72003cc1f003203a4037800f0092010c2a489fb1422239404b800911220034106835d0e6226fc1558b9907320c643fa88b3116a22b445b88b916ae1ff45e18c0110121e343c8804f142607dc02a8023079e01d42ea85d90eca0bf418286dd0f9e20a43df80ff000e01fc392852d024a153c336407f8f5e16240dc844306ad001e3fe83190556001c297809b0f5e38d432e81f11c2a076203ac0750a5e04d203ac31900fe01d463681a90a2e145406e407580ea030a03fc1a702ae186c21685850a2a1c5c38c87250a5a049433240758f6a21142bb402393f626fc18c87630a32008c66d80c30f7203ba02ac17f07b62a52027c6fd0541010e074806f001e00644fd88e5012e0024448800d041a0d743c58043141a013c4df82ab17320e6418c87f5116622b45ab87fd0f5e202469681b90b0a160c04e841901fd013e00c80e900de003c5088a0d0ad62dc44c6404981d201bc0078019012e22444fd800d041a00bc6238b73117e2cac5cc8c1f137d00ee3b384888033012401d86dd0032036c027805505921d0409d814702821ab46ba837900ea167c1c1802f19fe01fc2e388f700dd01fe74d85d080eb036c027807f00ab013c00c89350c720ddc02a86b9088e01d416e8e1880eb013c49a83770c72015435c8447096a127406d8075024e14fc004804900761b742cf85d10ece00bc67f8587118a1d4a02ac019009e24d41bb8dbb05ba2a2c27386bd009200ec36e806f0b3e010c2e88bc10995013e01d8019027a013c354837d00aa36ea027c019007604f449a804f0106150c22c810f00c5020e06d8019007604f403a804f126a0aec31c8e310226020c31c837d0d722bc4546407580ea2a72089c3590e96315411a837c810708d403184591559013e00c803b023e04f2024c03b0032036c024811f027604f2024c08301b600ec00c804900c62d440278113027b0b245e9874082270124031893508b212d409e404f815224d431c84b50d61012604180db003208d4024853f0a82013c087c72d0592111c7d940498032020c08783b1046a01840248aed05922a742e840498032020c08783b1046a018406d836f00921742087c23506f20df439682c91f662a742258252810700ec00c86a509ca1aa4353824d0e5e2b4c3a0837d0106018c545825f021e044c09ec4730c69044e22285590b1e159a087c53f0a82111470e855d0ab2044c08781cf1759020e02e82dd027900ee01d823516d21cb4164808309ca018c08fc455119d020e3598a6f096a296a03fc0a90a8101d611d82350106415474680130a0e305c1148377126900ee00c8c5d007601243968c7d0591012649a8147070100ee00c8c5d00760124027c93501520e02024c0490e5a0b2454686ba809300ec00c82dd0092013c54585d0809f31745b286b5075a3a6c750872d0c7202a40d9403b8a8200ec024c4e709b21ada01dc0190a820b7401d8bfb0e8100ee00c80630e5a2bbc03a401980320dcc5b4401981b60064006803b015e24d431c8371009e105c02486bb089612ec2ac8c770c0d013e057893506e20dac15486390076307c00c8009079e0034106804f0ece33fc017807f0eae22fc40f811f0b3e1d1c7a386b50d72)) (q (ReplayFast.packedGroup 6 0x87610e80cb0556025c03c8223077e06ea080cba10201088e52e8078843b08740ddc10f017d03ae1f981bd03763a84840806306f2095c11880eb028d087635e821d014a0ab404b83b90e9a0efc03c421d812603b41d488130e9a049c2cf87690912042c11183a90e9a204c15483f306f20874118821e84471ca42ed8d350ea5087e5c98146843b31542b8809a842706a40314043996a09dc02140698102010c034401b803606a2106c5db0a4234920d3c1a70342004a105c317066634fc04942098666024a103c5710125080e2b180a8838715040e182030a7d070e0e18fc70011080e6b48c43205606fa0d6c6371f51063e0818707035a063a0fccba1008105a60d688d10eca3934286801282cb0d0c03c410f8d7e0342020c0410c561a34087411b904e20ac2008e3f05cd01ae01c87b70302040c02587650daa2e9467d822f039618e435a4041938a025c07a811b02d2025c04189bd008a267c0208d05138e01ac0f381f1137203e403f855c823705a404b808303f234140b28733010605a44e38039113a228c5958c010f1e2b341018513092a119c23b847317e2272410386bd0236061a103c083137a267c14f80971a0a003c316899f0072358c24881d31156072c10c86b50f26079c0f88d75038a366c4dc4203933e025c04189bd02d22b6c48e86bd0dba221c31686b51156358c00741f9812e118c1c94083812e27140fc80830ade26fc57581691e39043e4e280970ade395c4df4083821e227459589c5012e00e43b489cd0106326c7d5862d0d7a05f42b789bf08c62bec32b87050b9d05960b2809683f3043c04b83ff0c86271c0fc8a6b02fa0c5c0feca6d01f20db418741f98c86271401c889d0ed22cac4e6808319363eac35e862d07fe05f46a68ee71ff22e920fac40301960c8407941ed855a22820ccc71d09a21c820a5c2f30512052a00ec01d03310256240809480770fcc01d40a18c5e02820f4c05d12a907662bc85d083a315e42e6401b8af2006a0a8c57902a107362bc85ca839715e426041c78af21312004c59b0011070e2ca8008837f165c0044147828e00220dec5bd001106ee2e080088373171400441b38b22002209fc13f001105160a28008835716fc00441a98b8600220d3c5f70011069625e8008834317cc004419f897e00220cec4b7001106661a1829083270fa40c941718e4e05c204ac639063900ee1a38094806b00d401d4065868e3432019c3bf0065007e00f8064832b14840d54191868613da034c3f700d105d61d78174831340340434025804a1352013c0270945028669180a082c30b040b04183851635420c0c5c7169105fe25780ec82fb06f404b41779ace03b20b6ca61013505a6533809682cf095407941658ad227020afc62f0c6203f20aec08701e61a1409e4007800e37320adc00703f900ae003802a82a7001c2a64037800e00da023c007008d053e00383c48293001c6034141800e313a09ec007109504ee0039072826b001c7084133800e3602098c0071f0d04960038f40823f001c79d4117800e3c1a089c007037d043e00389028213001c4844105800e0d6a079c007136503b60038a3a81d3001c47e40dd800e281a06dc0070ee903460038a488197001c4f040c3800e1dba05fc007149d02a60038a248137001c50b4097800e272a049c0071331021e0038a42810727342d289c480ff11dc23981030afd01ee0038bc3168a1ccc425406f88120b0403d831500de327c12482831a32079203ec00714ad01be00382c1081201ec037830e80f71024160801f00f60afc1bc407b83121024160801f00f60a1c37b860301fa18bc5ed407b9916090402e819480f3001c2b94075800e3c7a037c4370eed00c62338b10805f0b240d04015839e1562007c0070eed0036003899d14a6122400689e5001e273c1558f670eea0ea46088011816a034429a874d0a7a085c53e8650801f001c81e8774801b001c07c84d30ee9001e0068b6f069e00340038c350261003603a800d15d60734008800f000e005400f8009041a00bc32d876700de338c55585a50266149c0a480f2801f004400a8075001a357c03c801f00121d9c1118082801b01d4007800d13f5003e03a801f001200c400a820d000e04c41e88011005e003c2d289bf06d2269a00ac011000e04c4028800d002a01ec03e815a80f701ec03ec0110a0101ee32d8011000e3d5c4d386850ece0044003815304b9005646d8f0111b6005203cc011137a04cc037876700e900560228aeb002901d603f801196e2004201cc01f001100467c18039008a004403a8233043901d6492820d005e001c098806f00ea007c00481cb0106015450240758126045a01cc039039a19643b94011807231bc0088b71211e01d4037807d001e207203ac0070d22032a01dcd23216a11cc175855c8073142403d8731007600e44d489fd005e01ec00381310e9e0f5c03c82b91c36263c03a8eaf19fe205458987591566041203cc03900f626a403c8e1b131d01e64fe802f000e04c4106832107ae0a7c3a78eaf07ca206440a80090ffa2c4c03c8237150618cc0f38866810701bc01785a5124a08340038131039618f43ed407d80de003c00381311fbe189a03dce1b0a66386c0378039005e001c09889fd131e308418b83450ee6083400f8ad5001100e670d803880eb082403c40398a92) (q (ReplayFast.packedGroup 6 0x22745a78b690552304c16a402985823be418a401181b600cc6828a5d18aa17242e3874b01ea010460887b7013e31dc1548011005101ae32f806b039e2d4c6ba412d8b16160c34a85a3025900be3ae8d750ab211cc01741338a7e171c620412b8eae1d4c1e786dd0345012e1608aef009504a62ac855b090206b43b040299c3a38c401440c99c3a38c424c40c78a7e031c23286491d39015e2a08e1d019205cc1d880570095032600b8c5b0191041665781ca81ab32f43a985db143d027e3db8aa718ee2e946c690e880670efc019809f02ea035429a82790e9a11941de41038bb6309a07fc19d0d7103ee11a8fb3058e06cc7b040e784761c1435a40d388fe1ea41ab40b9817a03d204ec0e905da011c05c8196812735943a980e70149002609f80088037051c0df400781a21af4003848901e2021c30f810f017e1b7c00d876901ba118c04e80cb016618bc10b80928167118c0438657011203cc0e98d10812703b40498a5d0b8e03cc1918c11079e0f4405283bf1c3a00a204ec0d10133118c3b480870c3e00e407980850152149c0848295042e150c04b80b502261da406e872f058202941c281ec810b118c01c80df1e0a233c042810509e213fa042ca6d08e607ea02fc74d05c6151201ec0ed0072168429080d1010e1b7c30f80f9004e17545d2814b01f6103c07980970d0a1574233847300fe026406681e71a82082c33380dd10d221bc14f8b4f103e1f7469585830432129c012402781f2034c42c80fb0e1e040c3b2401b800e122400d803901a203c4043861f0d861b0403e854901da026c2d085210dbe043c05f80e90d7a056c3d687c90f5e21a444188390fd221d403c80270a7602d404285d50bba1764069809d00be030404b887f007a1184592409d8a421b7c30f87bd104a0bb404e8589094e11b41098bf0813b160411280fe810b02d401c85a10a4203a42c18807024e02740ab8085036a034c10e81330ec202cc16480a4804f034404385490a42187c3e487e90f5a1fbc2d086df01d2114429c813b0b06201c25384a508a62084411882500a611b4094812b0cda0bb40f980268277034404386df0baa183c069863110fe022432b809701e6057439081d3041e0b52099c0390b4214842ea8ba5100e160c1c78269025e136a098c18f02d103c657580ee800f03c400380ef80f2019c03e405d8ca6194445584e30e96074402e816b005a07141bf4007800e021c078809b01a2006c0768133014a03bc0db8131041a0b045ed8f0b0c5e057c27f814702ca06fc0d081a702763b920b2cf0b17b618bc0a382c102be02cc0cd82e1045e3362098c0f30e9e032c09881f102c9066e1608bdb1e16087c13b819b034e11dc767422f83523a6a077c133014a034404380f10136006c07781b71afa01e2114c62f197d06de054815320b103be09980a501e60344043861f000e03c404d801b01da032c0f881bb079e0fac1f48229179a2f945d485210a4a148c28f85e110d221bc18282fd008e2d3c4398c3b105e1eec5ce8221036e18a404b802b1c6a21440774229810e084e34280f2837703cc04380cb03e203446c788c117860572099c0f301a2021c003813301961a1480a4165819603740fa8cca8267034400d80f101361d3c0288165010e0ae430f81331182324c0dd815282670ae409981bb95ae0402078c0f1037506be0f8824281e303c4068801b01da1af40d783a90e9a06ac2ed8aeb010e16ec4608bc31a4a149c0548205810e0344079815d1d66079c06583f317b60b040af8314835f081407886bd035e1d32102c0a5077e002c04b41b9877e088a078c74f01b5007e57580868037006c00f80da80d306e4109401f803e032c1558069012d00de06c8042803f00dc00f801b055201a404b82ad014a2f6c204815f020a0c3a034c03700d200e435e80df88c614fc43f88cf077e0dd403081d880d3007c03c40378212007e00f809b006e01a411481bb05520814204872f0c5618bc31880f1062a079414580de84530aa453682e91a9a03e42858097174a040c1568315014a0a0c037824917b63a6c2328216840b02941568097040a02b201bc01f0136032c01b82ab012e05d40dd401f8036037439382a901a21af4298807d00ce01a403d80cb006e0aac04b801f037501ee076853100fa03e403d8077012d01ee079808701ba0aa406882ad02260294204831503ce1a1414f86df02ba01ec4378819110a1f7439082190c320b3c216421d80ce021c317845708e6194453680f30d022f3c06540d3856e156a034c01b01b5013615580a500de032a00fc039075e38ec026801f019603cc03480cf018a0744271887e80d30a7c6ae8d1903a6021c0a7852a80bf1b0c360819680370874069801b037600dc05282ad012e02841a383b9011e02b40f0814308b6007403e401b843a0aa435e822901960aac04b88d307460d34294849f0286017c0dd87690e9a01a400d80428453034c10e8d7d00f9034e114821d055208bc0528037055a0d1c04b8b3101a61552117c2290d7a043c7b180be8453087415486bd045206ac0de822f207a025c07582ab019508be052803707920ab404b4229843a08a40528037055a0d1c18180968453087481e80970556032c1148813037508a610e903d012e0aac0658d7d02a602a42cf872901a2049c2c2881f117e06ec3b48d9d0911) (ReplayFast.packedGroup 6 0x1b401e80450022014402f84dd009e26ea022cbd1138a05dc02284dd17bd01b6015803d0016017e0168aeb17b2118c7dc82170112040a005c02b005a2f444e28177001603d478e8c2713de228c2ea8acd0252012201ec03d005901163a98df901a900b601680788027004440982c100b604fc0a28535022e01a40d9822d0462004c0a38471045100b602f8011005a0ae40478341077e33a40f082a7086500b6016805f008a06ac0e181ab00220c244094045805a01b4022802715d6118c11f88c10d3604ca036c02d00be28e44c98bd1138a0cdc07a89ad02ee002c4718c2713de228c2ea813717b62b3451b906f1d9d00b600886cd0c5a0f0403688ab005a03fc0d58616805b1b3431683c100da22ac35a86dd002204443408027020600b2036c4631ac500b61e08027005a03d202fc05f00f100c600883b900620aec218837b01b204fc7e5853500d2045a035c62d01f606940f4405f8372017c0d5822280bf2bac02f804500d623045a2846302661a0478e406b9f7201ac11f89db135a085451b872512f1017e31686cd14ba118c6088181073e06ac2e488e71c620412016c9c5135a002c47189ef113600dc589802c80b700441f98ce080af174c008804f9afa03d2020c005002100f605c8010806f06ac004403180220ee415d87b1006e2e3200bc095089d002600883a90e9a005c004819f034a1aac16482c719c100b600883a900ae31542e4874709e204ac16482970bb62bbc51b83cf1699009e84581668023036c01c8011009e01e403e864301f2009c366862d0061009e01680dd002201e403e804f013603cc14f80db0c86021c0a7803901a2009c03d805b0baa00f4441881f032900b602780db0072004401686cd0c5a044c03c807d01f200c62ae847300fe11dc6a481c9038209946b184d7039500b601680db0082341402780390022017c03c807d08723eec2e9864301f20ab409a856f142605b434b8f351d0e00c42ae405f81b6013c016803900220b04204807900fa027407c8027062a2e942fe828302c22f6c2ae83810e923a6c3a5862f194205bc0e3848b0239013e06d802d0082004402f80dd019601f404f80a5070a01b402780871a2a03ca036c0cb07a20e1401c809b01da1684155852101d20344077808700da187c07e409f8022036c03e807901ba00b4015804100720d74098813b010e032c155809b0a4203a400380d100da187c36f87fb0f5a1e9409681f70fde21dc6958ae3013e0e541238958813f128426d819707b61f7c13882f480bf00b401580db008200e4008814b189201f421c8fd30ba60f4409c804f02320e141e88a1102fe017c51b85210fee312c44e889b114e3a1405d8b4f15221e4404f413980fa01e409c862b08f61a34150867b0e0e2e2c0c18da0829700b401580db0082004403c807d026204e409dc6cd0c5a039c5d2826e82733f4c15580391f7604d42b780e4826b284451b852119d904c600880ee825b379c3504113805a04e2027c04f01b503f610088170c2229da036c08701960aac0ad405b800e35ac068402d81b600e400882cd00da037404d852100f201f408380b301e6021c02d80cb03ea07c407e862d15a6053c14f80a5005a22a43ff8387163e1e3c3118bb7043200840ed87cd0f2d03f6036801100f201f4059808701e6016c06581f101ba001c0688bc902b9027606d8011026201f2036c0db002201b404e807700f101b600880fd08723f4c059862d15a6174c0ac83d105661a040898f950ade01b444d41198ade044a07ec0111fa602cc07e4113942610744d340fd80223eec072856f0bea28da072ca13134e3cd434b897881671a3426f8d18813b004403e4099893a38ca046c0510ba5021678282c117b618bc0af8147010a006c0d384051dc902163a5819a80bf280451b805f135901ce344810280d7272467e89c480bf0cec046405b815a064436b846110fd00ce6a78df506761f92016c0a502b21a3409a80f2805317ac27985828023036c01c801101ba00cc04b805b0d9a18b423188e70d6a35d45758d630e0a03943af80ed03a61b74079811302f601cc0658029014a0e1403580a90a4e054c14f839f093a02240438b691e0a017c066802d0b3e10f41228583109a213c42987f3178630043c8890505b2198c17f826b033211ac04e407381e60a7c57584630112021c07482ab016607c410c87d70faa1f645a78a91110a24144b081f709361c8202dcaeb010e001c06880f30da622145e18eb30196026436c8bd918aa088a008c0331a0a036c01c804100222384500846315d6280c5358683113a228c5a7881f159a016c366862d073e358c473849d03a6269435a86dd1aea1c143af82ff01ca01cc4e9806b005227f408c89e70a4e11a40964073913a2d3c6098b6280b700cc682801115d6280c53588a3159a1a0c5028bf109f2119c07a8f0514ba157453680fd0b9213c2008c03301b601043a78d050022118c575805b0d9a18b46b188e70112074c35a87330dba35d444e88a3114e05ec5a78c010f1e1e445828a7313e227bc4d1829f162a247410c851503de07c4039825080b7036c57580110066010468280f51822297405a8c550db20214624813b070a0b4c3fb8b4f0d06205c02d413b93e227cc4d18f3113a1027e6a98170802300cc06d8d0500221b3431684630112358c0e980410e66)))) (q (q (ReplayFast.packedGroup 6 0x2401e8011007203b42d28097014a304c009401b801200f4022873b07061af44738050802f002437380ed007a0b041f98059021e31d400d8f0520d23a0410d4013855a0e44139400980120504004806701e9002600f804b003e107c01383ab002627144788a3702fe276c4d68f2d132629ac15585ef03be107444e88a3113600245958acd15220be407180e1029a2f3c64a862106ae0a4c363873b099e3ad2009c01f02fa007c0c4801f004e004401c85a50756053c0098bf716421af436486bf07060e841c88a6b11362a44451878f113a2d3c0a780390e9e107c07a85690aea005a013c01f0022020c1ff802702fe26b42f789ef0053016402340278212062401c85a5004e053c5fb8b210d7a0e0c0148047058218b464881551a92366c6ba4029804e00e42d2814f16420e447a2401f81ea007c01d8069008213740188a6b002200a44518acd1d66010c0c3802f0042010c316856f006e25343978afb0f6e304405580811509007e20f8069005600443a780390106007c4788a3702fe276c4d68f2d14d6004c0ef82ab083a17bc44e88a3113600241138acd15220a8c02982f9101e20ac0c5814d07de00fc036401f80d2004404180390056169400f89af0d1217bc5fb89f10d7a1afc52080f5004318b407383f9174a1d945f78d74803f03d4034802b14d6226c54888a30f1e22745a7841f020e004404180390b4a053c590839107420e0c5fb86c90d7e1af4009874f0a92005e03783f90e9e01c41558b0305460a4c40787990042007c0f8841d021a005c17c401f803e26c2038c01f13bd01be0158a6b11362a444518acd113a053c62489d111ba268c11382a300a607c420e880f10560be40c5814d07de01b6335807108d901ae1ff8347008e35f4160874301622b9c0f28d7518b901a600880f507fe0d1c0fe405fa116082404b405d95d601f202dc473197d015e35e8bf6803735f41f982c117b63c14075862f02be006c18482cb192e069a028c3f3177d013e2d28b66800f001c0ec404d800e0732025c00700e9011e003806e808b001c0a44043800e292a020c00713c500f600380be8077001c4e64037800e2862018c007148900be0038a3c8053001c4da401f99221edc0178ac302422d92007c007001d005e0c583ee80271b1c2d68bf68023001c061400d800e0ab4026400b874216e4060827280130e8459081630fed001e00383c10022001c1dc80091c0e002c0348d0b03c607740ff400b8022001c1dc80091c0e167c006800b0912026c07680f30026032c07485210bb6005c0ac80a50d021a3413d8945010e188446088bf03e21b9c3fe8bc3103e38ac335858501460614014811b0ac60bba00bc007001a004400483b91c0e18b436682bb03fe07840f1807900fa0d341db814309b2138c00b40098016001c006848901e6004c06580d1001202946b288c117863acc05980868013002c068809b01da001c00684890012049c00f803b0061007e2d085db100e23145d94009857600441dc851d00862432003c0110ed2001c00580ed0912007c366862d007a00242ed80a90a4e00dc08f401f8016122400380ed01e6004c0658011083e0344085801f1766024c2ed81aa803f23045e18eb3003d00de01b801107521d34095859f18aa22fc04c8fb2800f00443b4807d0012002c244807d00f2025c00980cb055603cc01580d1023e019c04389190136148c29280cb055603cc0688193000e004404382050376053c0f8824f10d221bc1f5804705fa2d3c3ee81d50f3221446d140138022004c047834103c2040400983c100f9004e0088769001603b424480410216001c0688013015201142ed8bb3117e21cc08f82c11a32016c0538086808b002c042811e8027002c244804101a2001c08580ed00221fe445f881f10e6047c40982c10026049c02d8b670442168459c801f013501060058009023e01f400883a907e63244025402d840e03b2004c00b0c5a00245ed811e801318b4366800b01e6152424480ed012e03a401580cb055600b404d811f0012045c2ed85210b420174340804f010e1b9c0f88753179a332c46088bf0c420fac3fe8bc3103e38d4335880704fa00a4051811a805b002c08f8011017a1b341d4811718aa172411a80c9182100765118f710a21002e0088769001500363b480108017002c77a800b002200341dc801d03d62672006c02d020e002c39c8ef51ee6003407a402d8016267400ec0b700170044016800b008202846db808f015a0784062845b003a03d2020c02d0082002a01dc011069a127c36b81a9022d002e00580450076004c046400b80160114028802d00fa3f4c2b7806701c9002e005805180760024022808c80131b34008800900d206a40354045807606ac01e802d038606ac063403d8356004470383bb08ca0674248403b807a00b402880450ba600441a3867307520b0401d805b036222ac29a81170cae11840e84045808a00f401580571f7615bc3708073134d015e0158045007a00b44ed8a39138a0aac07a80670269011601e8051005a015c01e802b008a013c2b7816d1bd2040a027c62d0d9a1a3413a875b1e4a1bfc23084571156072c35c4045805618b4366803d00a2276c47889c5135a05dc4f782ab0326238c37681171146226c02e8acd16262a440c682fd10521a3451b8f2d1ac200fc177403d805a) (ReplayFast.packedGroup 5 0x10c00180210282009400780430016008400280110002011c6738035024e00e4399889d1146207c566801d009e0122005c021000a0044000804719ce002c01c400187f2006c011862d19220002021c02100f100062f38000808314a4000403f8116000201dc49f000100de0a18000806b2c9c00040339a460002018d0b5000100b61da800080570edc0004029819e0002013c2df0001008e15d800080370e8c000401785b60002009c1e3000100261a68000800b00140048091001200440028a65002e00040098004802f005c01940098012006c03c40098002001400d831719ce0ae46748433001203d2009c317060500260098008800f00d40004005801e00040118011000a001c0fc4005800a0502011c023004b00840254023801e008403c8021002200e401288a311362b345488023146e27bc4c9817f004e276c159800b143e06bc4d6400b8026002a013c0010572022c0f38b691fd1008e01280231139009639980038d02000a011c001002200e45958c9b0d7a037c07a40218036003a00fc1230001006e0008011000a03d400bc07700010036316800c8007000c000400b8002118c52e800b1821004e0008a5d09ce037a006c86d0001002e20d859f00ad00260de8b48800f0b34000c00f0022001c02e80010c8600aa003c009001a021c076803d0072169400380a90a4e002c000802b021202c431683ff00ca01ac7608f0512b9001e000802b001a0ffc18b8009000e026c00980090059004e69f8d4d14da03342ff8608800f002401e80ed001a00e42d28001005600a409288b30fe6025c0528391055a304423180b50a7e233c07982d7000e017c0e984e704b10036004808701da003404d82030012047c000802b001235f402f80f2801b002424486e701da00340a98009007a025c24480a9175622fc2bd80a51656042423180010056379410b801a801b002424480010056005c08f4001800203bc57580018012021c0088039007a03b42d2801f01361484005800100f9002e04b800d007900060008009003e026c03c8011007214843168039001200f407685a5015e09bc02d80210baa008a000c0110072002400f809b0a4200f407685a5010e025c07480a5024a0ab42bd8391071a004c60588b3115a002c44180bb0c42187c311880301a610043f180f3029e075c012822b042204bc000401f802200e4004803d01da16940438097003e009c05485270062003608780d1001a191a018c01f002200e4316846314ba233c0038b7b00c2136420a8656804f00240768087002200e401e80290196009c068802f80aa03ca013c011015e11745eb80af08ba233c5bd8020803f)) (q (ReplayFast.packedGroup 2 0x1b3c5bd86d1005a06c4014802b02f203dc0a88032801b002c31680390e5e00cc01887b7002a115c02d8473096a17fc06b8013004e005c2ae8151092a018c08a8178800f18b400680070e5d00565b480330c5a195c53784450029002e00d862d0012010401d8037096a016a002c109003e01f2001c03d0003) (q (ReplayFast.packedGroup 1 0xe400080030196034401780ec800f000400180870022053c01f81e7000a043c01c80ed003204f2002c0050022001c01c804d00f200e4004800b001a) (ReplayFast.packedGroup 0 0x78800f0002021c0088005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476559 : (runProg 6 (evenMask 217) (s2476559,get4 s2476559 0) p2476559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h84 h100 h105 h112 h114 h120 h122 h123 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476559 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z939,(R Z4094 u112 112),Z939,Z939⟩,Z1569,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1786,Z2647⟩,⟨⟨Z521,Z3935,Z521,Z521⟩,Z1351,(R u71 Z1993 71),Z2845⟩,⟨⟨(R u7 Z694 7),Z4014,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),Z2291,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4126,Z1004,Z1004⟩,Z1588,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1184,Z1860,(R Z2722 u61 61)⟩,⟨⟨(R Z577 u108 108),Z3954,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1380,(R u57 Z2070 57),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z739,(R Z4033 u84 84),Z739,Z739⟩,Z1500,Z2330,Z3376⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R Z1053 u69 69),Z4153,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),(R u114 Z2571 114)⟩,⟨⟨Z440,Z3883,Z440,Z440⟩,(R u121 Z1255 121),(R Z1900 u69 69),(R u56 Z2756 56)⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,Z1402,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4053,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2362,Z3445⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3762,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),(R u114 (R u100 Z1731 100) 114),Z2607⟩,⟨⟨Z477,Z3913,Z477,Z477⟩,Z1307,(R u70 Z1947 70),(R u56 Z2808 56)⟩,⟨⟨(R u6 Z648 6),Z3994,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R u128 Z3247 128)⟩,⟨⟨(R u114 Z880 114),Z4074,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1544,Z2390,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z948 u84 84),Z4100,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1573,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3830,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u100 Z1829 100),(R u56 Z2665 56)⟩,⟨⟨(R u44 Z534 44),Z3942,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1362,(R u71 Z2000 71),Z2850⟩,⟨⟨(R u7 Z701 7),Z4018,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1484,(R Z2301 u61 61),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),Z4131,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1611 u64 64),(R Z2511 u50 50)⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R Z1874 u5 5),Z2730⟩,⟨⟨Z584,Z3960,Z584,Z584⟩,Z1384,(R u57 Z2078 57),(R u57 Z2928 57)⟩,⟨⟨Z758,(R Z4038 u84 84),Z758,Z758⟩,Z1511,Z2334,Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3733,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1067 6),Z4159,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),(R u114 Z2579 114)⟩,⟨⟨Z453,Z3895,Z453,Z453⟩,(R u121 Z1261 121),(R u6 Z1909 6),(R u56 Z2768 56)⟩,⟨⟨(R Z627 u69 69),Z3980,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1408,Z2170,(R u128 Z3199 128)⟩,⟨⟨(R u65 Z830 65),Z4058,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2374,Z3483⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3786,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1110,Z1760,(R Z2618 u59 59)⟩,⟨⟨Z490,Z3919,Z490,Z490⟩,(R Z1319 u122 122),Z1952,(R u56 Z2812 56)⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R u44 Z2229 44),(R u128 Z3294 128)⟩,⟨⟨Z900,Z4079,Z900,Z900⟩,Z1552,Z2395,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R Z4115 u112 112),Z962,Z962⟩,Z1579,(R u44 Z2442 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u100 Z1841 100),(R u114 (R u100 Z2687 100) 114)⟩,⟨⟨Z555,(R Z3946 u84 84),Z555,Z555⟩,(R Z1372 u123 123),Z2005,(R Z2856 u120 120)⟩,⟨⟨(R u71 Z717 71),Z4023,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2311,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1035,Z4137,Z1035,Z1035⟩,(R u128 Z1620 128),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u65 Z411 65),Z3875,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1226 57),Z1881,Z2745⟩,⟨⟨Z599,(R Z3964 u112 112),Z599,Z599⟩,Z1388,Z2117,Z3052⟩,⟨⟨Z777,(R Z4043 u84 84),Z777,Z777⟩,Z1516,Z2341,Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3739,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1077 6),Z4166,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z460,(R Z3905 u84 84),Z460,Z460⟩,(R Z1291 u58 58),(R u6 Z1921 6),(R u114 Z2786 114)⟩,⟨⟨(R Z632 u69 69),Z3984,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1417,Z2185,Z3231⟩,⟨⟨Z840,Z4063,Z840,Z840⟩,Z1535,(R Z2379 u112 112),Z3501⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3801,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),(R u100 Z1773 100),Z2626⟩,⟨⟨Z503,(R Z3923 u112 112),Z503,Z503⟩,Z1336,(R u7 Z1968 7),Z2817⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,(R u44 Z2236 44),(R u128 (R Z3313 u112 112) 128)⟩,⟨⟨Z907,Z4084,Z907,Z907⟩,Z1560,Z2401,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4121,Z973,Z973⟩,Z1584,(R u44 Z2453 44)⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,(R u56 Z1172 56),(R (R u100 Z1850 100) u108 108),Z2712⟩,⟨⟨Z564,Z3950,Z564,Z564⟩,Z1376,(R Z2033 u36 36),(R u56 Z2878 56)⟩,⟨⟨(R u71 Z727 71),Z4029,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R Z2326 u125 125),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1043,(R Z4142 u112 112),Z1043,Z1043⟩,(R u128 Z1631 128),(R u121 Z2531 121)⟩,⟨⟨Z427,Z3879,Z427,Z427⟩,(R u121 Z1246 121),Z1889,(R Z2751 u125 125)⟩,⟨⟨Z610,Z3970,Z610,Z610⟩,Z1392,(R u44 Z2132 44),Z3158⟩,⟨⟨(R u1 Z802 1),Z4048,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1520,Z2348,Z3424⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3758,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),Z1724,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z469,Z3909,Z469,Z469⟩,(R Z1295 u58 58),(R u70 Z1940 70),(R u114 Z2797 114)⟩,⟨⟨(R u6 Z641 6),Z3988,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1426 u84 84),(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z868 u50 50),Z4068,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1539,Z2384,Z3510⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3813,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1129 7),(R u100 Z1778 100),(R Z2642 u123 123)⟩,⟨⟨Z510,Z3929,Z510,Z510⟩,(R Z1346 u59 59),(R u7 Z1978 7),Z2823⟩,⟨⟨Z682,Z4010,Z682,Z682⟩,(R Z1476 u125 125),Z2276,Z3317⟩,⟨⟨Z919,Z4089,Z919,Z919⟩,Z1564,Z2422,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3589,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z942,Z4096,Z942,Z942⟩,Z1570,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z1789,(R u56 Z2652 56)⟩,⟨⟨Z525,Z3936,Z525,Z525⟩,Z1353,(R u71 Z1994 71),Z2846⟩,⟨⟨(R u7 Z695 7),(R Z4015 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R Z2297 u61 61),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3641,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4127,Z1013,Z1013⟩,Z1589,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1191,Z1863,(R Z2726 u61 61)⟩,⟨⟨(R Z578 u108 108),Z3957,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1381,(R u57 Z2072 57),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z749,(R Z4034 u84 84),Z749,Z749⟩,Z1508,Z2331,Z3378⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3721,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1659 1),(R u114 Z2573 114)⟩,⟨⟨Z443,Z3884,Z443,Z443⟩,(R u121 Z1257 121),(R Z1901 u69 69),(R u56 Z2757 56)⟩,⟨⟨Z619,Z3977,Z619,Z619⟩,Z1404,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2363,Z3446⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3763,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1102 70),(R u114 (R u100 Z1733 100) 114),(R Z2615 u59 59)⟩,⟨⟨Z480,Z3914,Z480,Z480⟩,Z1312,(R u70 Z1949 70),(R u56 Z2809 56)⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1451 u61 61),(R u44 Z2224 44),Z3257⟩,⟨⟨(R u114 Z889 114),Z4075,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1547,Z2392,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3606,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4101,Z952,Z952⟩,Z1575,(R u44 Z2436 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3832,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u100 Z1832 100),(R u114 Z2675 114)⟩,⟨⟨(R u44 Z540 44),Z3943,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1365,(R u71 Z2002 71),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z703 7),Z4019,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,(R Z2302 u61 61),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),(R Z4132 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u65 Z402 65),Z3868,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1220 57),(R Z1875 u5 5),Z2736⟩,⟨⟨Z587,Z3961,Z587,Z587⟩,Z1385,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z760,(R Z4039 u84 84),Z760,Z760⟩,Z1512,Z2335,Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3735,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1069 6),Z4160,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),(R u114 Z2580 114)⟩,⟨⟨Z454,Z3897,Z454,Z454⟩,Z1263,(R u6 Z1914 6),(R Z2778 u50 50)⟩,⟨⟨(R Z628 u69 69),(R Z3981 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,(R u44 Z2175 44),(R u128 Z3200 128)⟩,⟨⟨(R u65 Z832 65),Z4060,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,(R Z2376 u112 112),Z3488⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3787,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1116 7),Z1763,(R Z2619 u59 59)⟩,⟨⟨Z493,Z3920,Z493,Z493⟩,(R Z1320 u122 122),Z1958,(R u56 Z2813 56)⟩,⟨⟨(R u70 Z668 70),(R Z3999 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,(R u44 Z2230 44),(R u128 Z3297 128)⟩,⟨⟨Z902,Z4080,Z902,Z902⟩,Z1553,Z2396,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z4117,Z964,Z964⟩,Z1581,Z2444⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3839,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1164,(R (R u100 Z1846 100) u108 108),Z2700⟩,⟨⟨Z556,Z3947,Z556,Z556⟩,(R Z1373 u123 123),Z2011,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z720 71),(R Z4024 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,Z2317,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1037,Z4138,Z1037,Z1037⟩,(R u128 Z1622 128),(R u121 Z2525 121)⟩,⟨⟨(R Z417 u105 105),Z3876,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1229 57),Z1883,(R Z2747 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,(R u44 Z2121 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u112 112),(R Z4045 u84 84),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1517,Z2343,Z3412⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3741,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1079,Z4167,Z1079,Z1079⟩,(R (R Z1716 u36 36) u50 50),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z463,(R Z3906 u84 84),Z463,Z463⟩,(R Z1292 u58 58),(R u6 Z1925 6),Z2787⟩,⟨⟨Z633,Z3985,Z633,Z633⟩,Z1420,Z2188,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z845,Z4064,Z845,Z845⟩,Z1536,(R Z2381 u112 112),Z3505⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),(R u100 Z1774 100),Z2636⟩,⟨⟨Z504,(R Z3924 u112 112),Z504,Z504⟩,Z1343,(R u7 Z1971 7),Z2819⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,(R u44 Z2239 44),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨⟨Z911,Z4085,Z911,Z911⟩,Z1561,Z2419,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z4122,Z975,Z975⟩,Z1585,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u56 Z1176 56),(R (R u100 Z1851 100) u108 108),Z2713⟩,⟨⟨Z567,Z3951,Z567,Z567⟩,Z1377,(R u100 Z2038 100),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4030,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1496,(R (R Z2327 u105 105) u125 125),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3710,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1045,(R Z4144 u112 112),Z1045,Z1045⟩,Z1634,(R u121 Z2532 121)⟩,⟨⟨Z431,Z3880,Z431,Z431⟩,(R u121 Z1249 121),Z1890,(R Z2752 u125 125)⟩,⟨⟨Z612,Z3973,Z612,Z612⟩,Z1393,(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4049,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1522,Z2351,Z3425⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3759,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u114 Z1725 114),Z2594⟩,⟨⟨Z472,Z3910,Z472,Z472⟩,Z1300,(R u70 Z1941 70),(R Z2803 u120 120)⟩,⟨⟨(R u6 Z642 6),Z3989,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1427 u84 84),(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z870 u50 50),(R Z4069 u112 112),(R Z870 u50 50),(R Z870 u50 50)⟩,Z1540,Z2385,Z3512⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3816,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1130 7),(R u100 Z1780 100),(R Z2644 u123 123)⟩,⟨⟨Z513,Z3930,Z513,Z513⟩,(R Z1347 u59 59),Z1979,Z2824⟩,⟨⟨Z686,Z4011,Z686,Z686⟩,(R Z1477 u125 125),Z2278,Z3318⟩,⟨⟨Z921,Z4091,Z921,Z921⟩,Z1565,Z2424,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z945 u84 84),Z4097,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1571,(R Z2431 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z1798,(R u56 Z2654 56)⟩,⟨⟨Z526,Z3938,Z526,Z526⟩,Z1354,(R u71 Z1997 71),Z2847⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1482,(R Z2299 u61 61),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,(R Z1609 u64 64),(R u57 Z2505 57)⟩,⟨⟨(R u1 Z383 1),Z3863,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1212 u84 84) u120 120),Z1866,Z2727⟩,⟨⟨(R Z579 u108 108),Z3958,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1382,(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨Z751,(R Z4035 u84 84),Z751,Z751⟩,Z1509,Z2332,Z3380⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3726,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1057,Z4156,Z1057,Z1057⟩,(R u65 Z1670 65),(R u114 Z2574 114)⟩,⟨⟨Z450,Z3885,Z450,Z450⟩,(R u121 Z1258 121),(R Z1904 u69 69),Z2761⟩,⟨⟨Z622,Z3978,Z622,Z622⟩,Z1405,(R (R Z2168 u105 105) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z826 65),(R Z4055 u112 112),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,Z2365,Z3469⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3767,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1103 70),(R u114 Z1736 114),(R Z2616 u59 59)⟩,⟨⟨Z484,Z3917,Z484,Z484⟩,(R Z1317 u122 122),(R u70 Z1950 70),(R u56 Z2810 56)⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1452 u61 61),(R u44 Z2226 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z892 u84 84),Z4076,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1549,Z2393,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4113,Z953,Z953⟩,Z1576,Z2437⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3833,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u100 Z1835 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨(R u44 Z542 44),Z3944,(R u44 Z542 44),(R u44 Z542 44)⟩,(R Z1370 u123 123),(R u71 Z2003 71),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,Z2304,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3661,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4134,Z1032,Z1032⟩,(R Z1613 u64 64),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1223 57),Z1879,Z2739⟩,⟨⟨Z590,Z3962,Z590,Z590⟩,Z1386,(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨Z761,(R (R Z4040 u84 84) u112 112),Z761,Z761⟩,Z1513,Z2337,Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3737,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1073 6),Z4161,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1682 65),(R u114 Z2583 114)⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,Z1269,(R u6 Z1915 6),(R u114 Z2784 114)⟩,⟨⟨(R Z630 u69 69),(R Z3982 u84 84),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,(R u44 Z2179 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4061,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,(R Z2377 u112 112),Z3489⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3789,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1118 7),(R Z1768 u36 36),(R Z2620 u59 59)⟩,⟨⟨Z495,Z3921,Z495,Z495⟩,(R Z1321 u122 122),(R u7 Z1962 7),(R u56 Z2814 56)⟩,⟨⟨(R u70 Z670 70),(R Z4000 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,(R u44 Z2233 44),(R u128 Z3303 128)⟩,⟨⟨Z903,Z4081,Z903,Z903⟩,Z1555,Z2398,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,Z4118,Z966,Z966⟩,Z1582,(R u44 Z2448 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3840,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1168,(R (R u100 Z1847 100) u108 108),Z2706⟩,⟨⟨Z558,Z3948,Z558,Z558⟩,(R Z1374 u123 123),(R u56 Z2019 56),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z723 71),Z4026,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R (R Z2323 u105 105) u125 125),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3684,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4139,Z1039,Z1039⟩,(R u128 Z1623 128),(R u121 Z2528 121)⟩,⟨⟨Z421,Z3877,Z421,Z421⟩,(R u57 Z1231 57),Z1884,(R Z2748 u125 125)⟩,⟨⟨(R Z602 u5 5),Z3968,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,Z2124,(R u128 Z3096 128)⟩,⟨⟨Z792,(R Z4046 u84 84),Z792,Z792⟩,Z1518,Z2345,Z3413⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3746,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R u100 Z1721 100),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z466,Z3907,Z466,Z466⟩,(R Z1293 u58 58),(R u70 Z1935 70),Z2788⟩,⟨⟨(R u6 Z635 6),Z3986,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1422 u84 84),(R Z2196 u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z847,Z4066,Z847,Z847⟩,Z1537,Z2382,Z3508⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1126 7),(R u100 Z1775 100),Z2639⟩,⟨⟨Z506,Z3927,Z506,Z506⟩,(R Z1344 u59 59),(R u7 Z1974 7),Z2820⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R u44 Z2242 44),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩,⟨⟨Z913,Z4087,Z913,Z913⟩,Z1562,Z2420,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3619,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4123,Z976,Z976⟩,Z1586,Z2488⟩,⟨⟨(R u1 Z373 1),Z3859,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u56 Z1178 56),Z1852,Z2719⟩,⟨⟨(R Z575 u108 108),Z3952,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1378,(R (R Z2061 u112 112) u120 120),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4031,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1497,(R (R Z2328 u105 105) u125 125),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1048,(R Z4145 u112 112),Z1048,Z1048⟩,Z1640,(R u114 Z2568 114)⟩,⟨⟨Z433,Z3881,Z433,Z433⟩,(R u121 Z1251 121),Z1892,Z2753⟩,⟨⟨Z613,Z3974,Z613,Z613⟩,Z1394,Z2161,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4050,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2360,Z3441⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3760,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u114 Z1727 114),Z2598⟩,⟨⟨Z473,Z3911,Z473,Z473⟩,Z1301,(R u70 Z1944 70),Z2806⟩,⟨⟨(R u6 Z644 6),Z3990,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u128 Z3245 128)⟩,⟨⟨Z876,Z4071,Z876,Z876⟩,Z1541,Z2386,Z3515⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3817,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1132,Z1783,(R Z2645 u123 123)⟩,⟨⟨Z516,Z3933,Z516,Z516⟩,(R Z1348 u59 59),(R u71 Z1988 71),Z2843⟩,⟨⟨(R u7 Z688 7),Z4012,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),Z2280,Z3319⟩,⟨⟨Z935,Z4092,Z935,Z935⟩,Z1566,Z2425,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z947 u84 84),Z4099,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1572,(R Z2432 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3829,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u100 Z1828 100),Z2656⟩,⟨⟨Z527,Z3939,Z527,Z527⟩,Z1360,(R u71 Z1999 71),Z2849⟩,⟨⟨(R u7 Z700 7),Z4017,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1483,(R Z2300 u61 61),Z3327⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4130,Z1022,Z1022⟩,(R Z1610 u64 64),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z396 65),Z3864,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1214 u84 84) u120 120),Z1869,Z2729⟩,⟨⟨Z580,Z3959,Z580,Z580⟩,Z1383,(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨Z755,(R Z4037 u84 84),Z755,Z755⟩,Z1510,Z2333,Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3732,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1063 6),Z4157,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R u114 Z2577 114)⟩,⟨⟨Z451,Z3886,Z451,Z451⟩,(R u121 Z1260 121),Z1905,(R u56 Z2767 56)⟩,⟨⟨Z625,Z3979,Z625,Z625⟩,Z1407,(R (R Z2169 u108 108) u122 122),(R u128 Z3198 128)⟩,⟨⟨(R u65 Z828 65),Z4057,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,Z2372,Z3472⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3784,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1105,Z1746,Z2617⟩,⟨⟨Z486,Z3918,Z486,Z486⟩,(R Z1318 u122 122),(R u70 Z1951 70),(R u56 Z2811 56)⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R u44 Z2227 44),(R u128 Z3291 128)⟩,⟨⟨Z898,Z4077,Z898,Z898⟩,Z1550,Z2394,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,Z4114,Z956,Z956⟩,Z1578,(R u44 Z2440 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u100 Z1837 100),(R u100 Z2681 100)⟩,⟨⟨Z554,(R Z3945 u84 84),Z554,Z554⟩,(R Z1371 u123 123),(R u71 Z2004 71),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4022,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2306,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3663,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1034,Z4135,Z1034,Z1034⟩,(R u128 Z1617 128),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u65 Z408 65),Z3874,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1225 57),Z1880,Z2742⟩,⟨⟨Z596,(R Z3963 u112 112),Z596,Z596⟩,Z1387,(R u57 Z2083 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z771,(R Z4042 u84 84),Z771,Z771⟩,Z1514,Z2339,Z3388⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3738,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4165,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),(R u114 Z2586 114)⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,Z1274,(R u6 Z1920 6),(R u114 Z2785 114)⟩,⟨⟨(R Z631 u69 69),Z3983,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1414,Z2181,Z3211⟩,⟨⟨(R u65 Z835 65),Z4062,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,(R Z2378 u112 112),Z3491⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3792,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R Z1769 u36 36),Z2623⟩,⟨⟨Z496,Z3922,Z496,Z496⟩,Z1322,(R u7 Z1967 7),(R u56 Z2815 56)⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,(R u44 Z2235 44),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨Z905,(R Z4082 u112 112),Z905,Z905⟩,Z1558,Z2399,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3615,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4120,Z972,Z972⟩,Z1583,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u56 Z1170 56),(R (R u100 Z1849 100) u108 108),Z2707⟩,⟨⟨Z561,Z3949,Z561,Z561⟩,Z1375,(R u56 Z2025 56),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R (R Z2325 u105 105) u125 125),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,(R Z4141 u112 112),Z1041,Z1041⟩,(R u128 Z1626 128),(R u121 Z2529 121)⟩,⟨⟨Z424,Z3878,Z424,Z424⟩,(R u57 Z1232 57),Z1886,(R Z2750 u125 125)⟩,⟨⟨Z609,Z3969,Z609,Z609⟩,Z1391,(R u44 Z2130 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z798 1),(R Z4047 u84 84),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1519,Z2346,Z3415⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),(R u114 (R u100 Z1722 100) 114),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z468,Z3908,Z468,Z468⟩,(R Z1294 u58 58),(R u70 Z1938 70),(R u114 Z2796 114)⟩,⟨⟨(R u6 Z638 6),Z3987,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u84 84),Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z856,Z4067,Z856,Z856⟩,Z1538,Z2383,Z3509⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1127 7),(R u100 Z1777 100),(R Z2641 u123 123)⟩,⟨⟨Z507,Z3928,Z507,Z507⟩,(R Z1345 u59 59),(R u7 Z1976 7),Z2821⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,(R u44 (R Z2247 u36 36) 44),(R u128 (R (R Z3316 u112 112) u120 120) 128)⟩,⟨⟨Z916,Z4088,Z916,Z916⟩,Z1563,Z2421,Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3620,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z977,(R Z4124 u112 112),Z977,Z977⟩,Z1587,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z376 1),Z3860,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u56 Z1181 56),Z1858,(R Z2721 u61 61)⟩,⟨⟨(R Z576 u108 108),Z3953,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1379,(R u57 Z2067 57),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4032 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1499,Z2329,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),(R Z4146 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),(R u114 Z2570 114)⟩,⟨⟨Z437,Z3882,Z437,Z437⟩,(R u121 Z1252 121),Z1895,(R u56 Z2755 56)⟩,⟨⟨Z616,Z3975,Z616,Z616⟩,Z1395,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z814,Z4052,Z814,Z814⟩,Z1525,Z2361,Z3443⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3761,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1099 70),(R u100 Z1730 100),Z2601⟩,⟨⟨Z474,Z3912,Z474,Z474⟩,Z1303,(R u70 Z1946 70),(R u56 Z2807 56)⟩,⟨⟨(R u6 Z647 6),Z3993,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1431,(R (R Z2221 u108 108) u123 123),(R u128 Z3246 128)⟩,⟨⟨(R u114 Z878 114),Z4072,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1543,Z2388,Z3517⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),Z1784,(R Z2646 u123 123)⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,Z1350,(R u71 Z1991 71),Z2844⟩,⟨⟨(R u7 Z691 7),Z4013,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2283,Z3320⟩,⟨⟨Z937,Z4093,Z937,Z937⟩,Z1567,Z2427,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476559 ok2476559)
