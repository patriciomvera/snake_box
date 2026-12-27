import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2469695 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1153060608667254972) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 704517) (lf 125906229436579) (lf 125906229436579)) (lf 12819341473) (lf 140202699612319)) (node (node (lf 1433745) (lf 3260681) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 15301640209) (lf 12684992677) (lf 12684992677)) (lf 15638077577) (lf 61029808136231)) (node (node (lf 100615985488019) (lf 3424567) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 16980517101)) (node (node (lf 8117414157133615939732) (lf 3424613) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276699) (lf 104576584825608357357895706) (lf 141303419347153))) (node (node (node (lf 1089541) (lf 140204310388959) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 17046683653) (lf 100617059360931) (lf 100617059360931)) (lf 1153025970829459616) (lf 123709890896033)) (node (node (lf 1450129) (lf 3522835) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 10201251864) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 1908841)) (node (node (lf 6789122479188201341064) (lf 3309887) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835849238) (lf 138553095848026) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8855446076609906966672) (lf 1957999)) (node (node (lf 14966579355) (lf 3441009) (lf 14966579355) (lf 14966579355)) (lf 11658617006051033448476) (lf 1810525) (lf 811059))) (node (node (node (lf 1368199) (lf 141304358904033) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 14630469639) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 13624729795) (lf 1876195)) (node (node (lf 12013723795) (lf 3391779) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 15435874344) (lf 16174686383) (lf 16174686383)) (lf 14027432139) (lf 16712016103)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638497305) (lf 139653412798566) (lf 31339638497305) (lf 31339638497305)) (lf 14765670596) (lf 132507192058031)) (node (node (lf 8264866511433774596240) (lf 3539321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 16980353243) (lf 1144050661371723958))) (node (node (node (lf 1417349) (lf 3195139) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 10200743953) (lf 837765199746654370) (lf 837765199746654370)) (lf 1876165) (lf 128108474425541)) (node (node (lf 10537345173) (lf 3260715) (lf 10537345173) (lf 10537345173)) (node (lf 12148170899) (lf 102266795671606) (lf 12148170899) (lf 12148170899)) (lf 5302214727) (lf 130857723248810)) (node (node (lf 6241361947) (lf 3490139) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 12617996332616565440534) (lf 13577312605488510992464)) (node (node (lf 12013887651) (lf 3539327) (lf 12013887651) (lf 12013887651)) (lf 12819325087) (lf 69825498701903) (lf 8523833403)))) (node (node (node (node (lf 548899) (lf 69826438225983) (lf 548899) (lf 548899)) (node (lf 1026919682161262724) (lf 15033171973) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 17248542905) (lf 1144037465621381278)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 16107044881) (lf 1433647) (lf 1433647)) (lf 127557309087880) (lf 13208364209916567142438)) (node (node (lf 819742003734659206) (lf 3359035) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973625493) (lf 15033172054) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192781) (lf 15906676941)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 122610379350219) (lf 141303419314353))) (node (node (node (lf 565253) (lf 1153061708850118878) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 10200743943) (lf 819750800901554310) (lf 819750800901554310)) (lf 1597507) (lf 1153045214564941984)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 126454038577176) (lf 12819226795) (lf 12819226795)) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 828750302635278472) (lf 3195205) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925158) (lf 131956428636256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5839151123) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685107357) (lf 68725718605901) (lf 2023635))) (node (node (node (lf 684626317392527492) (lf 141304224751841) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 8338874188302428700867) (lf 15504007363)) (node (node (lf 7748434236364146507923) (lf 3162407) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 17046683688) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 16712081641)) (node (node (lf 120407194820755) (lf 3424599) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 138555109113976) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 120960373522580) (lf 16040911055)) (node (node (lf 6644080675) (lf 3391869) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 15101305037) (lf 141303956300009))) (node (node (node (lf 1679533) (lf 3285391) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 56630687948871) (lf 128108474179749)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 125356540198966) (lf 12550824099) (lf 12550824099)) (lf 7449862223) (lf 1941613)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (lf 34638576115739) (lf 8120967193) (lf 13577312605488242360368)) (node (node (lf 29139809902627) (lf 1089553) (lf 29139809902627) (lf 29139809902627)) (lf 17114325175) (lf 52232909938719) (lf 1711436586065690716)))) (node (node (node (node (lf 1597573) (lf 1720444884026638398) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 15435874309) (lf 56627600613411) (lf 56627600613411)) (lf 12685090993) (lf 53332690051153)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 50032947060803) (lf 131407277777063)) (node (node (lf 2214797333) (lf 3522875) (lf 2214797333) (lf 2214797333)) (node (lf 828761849185206420) (lf 16643981398) (lf 828761849185206420) (lf 828761849185206420)) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 6375596055) (lf 3539303) (lf 6375596055) (lf 6375596055)) (lf 1548349) (lf 122610245066907) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 1148553160883421374) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 12080021511) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 1859683)) (node (node (lf 3422773267) (lf 3490073) (lf 3422773267) (lf 3422773267)) (node (lf 16040583343) (lf 139648178307096) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 62129454227497)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1728707) (lf 13503521126143398363182)) (node (node (lf 10625473221738958618640) (lf 3539315) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021045) (lf 12839366271999406604316) (lf 1728691))) (node (node (node (lf 368669) (lf 17249050849) (lf 368669) (lf 368669)) (node (lf 11745468587) (lf 16107044871) (lf 11745468587) (lf 11745468587)) (lf 13758931139) (lf 1876069)) (node (node (lf 29139004497941) (lf 3375401) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 15906660555)) (node (node (lf 981871590655615122) (lf 3178841) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639129) (lf 5839151127) (lf 140203773452495)) (node (node (lf 87650737709102135901454371) (lf 3506557) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 139103322218653) (lf 1153058410315186360))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 12482723857) (lf 7315365933) (lf 7315365933)) (lf 15503777987) (lf 1044961022799544484)) (node (node (lf 47832447000599) (lf 3375413) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286643) (lf 138550679928886) (lf 33538930286643) (lf 33538930286643)) (lf 14966989007) (lf 68727060930637)) (node (node (lf 12684861595) (lf 3408225) (lf 12684861595) (lf 12684861595)) (lf 94905178124557991190806554) (lf 189124053827608) (lf 132507192107217)) (node (node (lf 55528357437477) (lf 327685) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309471) (lf 69825364418591) (lf 14020088513050138345532)))) (node (node (node (node (lf 1335443) (lf 141304358953151) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 16643981317) (lf 56628540137507) (lf 56628540137507)) (lf 17248526497) (lf 141302345490653)) (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 10200875032) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 9076870068535266394278)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638441930775) (lf 125358956118106) (lf 34638441930775) (lf 34638441930775)) (lf 15101206733) (lf 139104396091565)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 999920078253867162) (lf 1007715))) (node (node (node (lf 319495) (lf 17249067261) (lf 319495) (lf 319495)) (node (lf 31339370061861) (lf 12482723847) (lf 31339370061861) (lf 31339370061861)) (lf 13356277955) (lf 6913024067)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 704552) (lf 62125695672361) (lf 62125695672361)) (lf 7315529805) (lf 136904835916005)) (node (node (lf 10404224882845128286226) (lf 3195211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (lf 14832787653) (lf 16175194319)) (node (node (lf 10805813401) (lf 3424633) (lf 10805813401) (lf 10805813401)) (lf 12685058205) (lf 123709890977997) (lf 16712130743))) (node (node (node (lf 1286289) (lf 17248952545) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 16912449543) (lf 102816082649251) (lf 102816082649251)) (lf 125907840311491) (lf 13134568226422340206628)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 92484965266054652776169490) (lf 131953475846196) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436465227) (lf 16040878251)) (node (node (lf 1286173) (lf 3342681) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 52232641470535) (lf 62129856946281)) (node (node (lf 15235063971) (lf 3408255) (lf 15235063971) (lf 15235063971)) (lf 11732696719070832541726) (lf 1826911) (lf 8523849851))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 14630469649) (lf 15906218155) (lf 15906218155)) (lf 15637995717) (lf 61029942616163)) (node (node (lf 84023517438318590189256710) (lf 3506485) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782372) (lf 123157785346106) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 13429734148748914294828)) (node (node (lf 14832378013) (lf 3514795) (lf 14832378013) (lf 14832378013)) (lf 103916399648939) (lf 52232909905947) (lf 132507192074417)) (node (node (lf 88255274378863047984037892) (lf 12214255621) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 123710025195679) (lf 139104127525053))))) (node (node (node (node (node (lf 286727) (lf 139104060407996) (lf 286727) (lf 286727)) (node (lf 125906229502117) (lf 1089622) (lf 125906229502117) (lf 125906229502117)) (lf 17248542909) (lf 1144037465621479630)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 15302008932) (lf 15906218149) (lf 15906218149)) (lf 127557309087940) (lf 13208364209916567371846)) (node (node (lf 711652314142883974) (lf 3473719) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740181) (lf 138550948364346) (lf 101716973740181) (lf 101716973740181)) (lf 1712209) (lf 16175177933)) (node (node (lf 1302559) (lf 3457381) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 104576584816600607743361050) (lf 141303419347121))) (node (node (node (lf 73733) (lf 140204310388927) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 17046741118) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970829394080) (lf 141302345474209)) (node (node (lf 1712273) (lf 3178773) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 119856968712216) (lf 12819243183) (lf 12819243183)) (lf 13893198019) (lf 62129454243941)) (node (node (lf 720660063086346376) (lf 3350935) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437260579116744491030) (lf 139652607492186) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1728595) (lf 69826572574823)) (node (node (lf 12819095703) (lf 3457393) (lf 12819095703) (lf 12819095703)) (lf 11658900734477227884572) (lf 53332555817037) (lf 679987))) (node (node (node (lf 1630343) (lf 17249067249) (lf 1630343) (lf 1630343)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14161600707) (lf 15369789635)) (node (node (lf 14161207443) (lf 3178789) (lf 14161207443) (lf 14161207443)) (node (lf 16174686381) (lf 16107044904) (lf 16174686381) (lf 16174686381)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119913) (lf 136355548954736) (lf 66524279119913) (lf 66524279119913)) (lf 120960373522580) (lf 140203907735759)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 14832853149) (lf 2039929))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 10201735192) (lf 1417261) (lf 1417261)) (lf 15369609413) (lf 128108474425509)) (node (node (lf 12147957909) (lf 3309867) (lf 12147957909) (lf 12147957909)) (node (lf 12550856883) (lf 12214517814) (lf 12550856883) (lf 12550856883)) (lf 7449731147) (lf 130857723052202)) (node (node (lf 2214830101) (lf 3539291) (lf 2214830101) (lf 2214830101)) (lf 34638710399027) (lf 8120967255) (lf 13577312605488510992432)) (node (node (lf 15235113123) (lf 1089543) (lf 15235113123) (lf 15235113123)) (lf 17114325179) (lf 69825498701855) (lf 8255135803)))) (node (node (node (node (lf 9518817198302440767492) (lf 1720444884832075870) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682631049348) (lf 15033475168) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12819243169) (lf 1144036915530023070)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 127557309071496) (lf 128108608643239)) (node (node (lf 1253401) (lf 3391803) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 15301640278) (lf 103915996881045) (lf 103915996881045)) (lf 12396644407632502292496) (lf 15906676909)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 122610379350171) (lf 132506789224625))) (node (node (node (lf 1122437) (lf 1153061708850118846) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 10201653272) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4765294659) (lf 9445746397716005126304)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 131951596797976) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 62129454243881)) (node (node (lf 828750302635262088) (lf 3227973) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6107586627) (lf 69826572574767)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 16980091067) (lf 68725718605853) (lf 2023603))) (node (node (node (lf 237585) (lf 17249050873) (lf 237585) (lf 237585)) (node (lf 1342097980676988962) (lf 15301927012) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1613893) (lf 15504007331)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 1117024664621465828)) (node (node (lf 120409073901723) (lf 3473751) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639157) (lf 139654620758136) (lf 12416639157) (lf 12416639157)) (lf 14765555860) (lf 16040911023)) (node (node (lf 2886000675) (lf 3416479) (lf 2886000675) (lf 2886000675)) (lf 34638576148511) (lf 16980386013) (lf 136905775456441))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 12027664488512300269574) (lf 130307497435301)) (node (node (lf 30238247673875) (lf 3260721) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550824083) (lf 126456051843126) (lf 12550824083) (lf 12550824083)) (lf 100949364644900102929465414) (lf 68727060930661)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 94905178124558541550665770) (lf 189124053827670) (lf 13577312604388730732592)) (node (node (lf 55528088969251) (lf 1187973) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 69825364451407) (lf 1711436586065690684)))) (node (node (node (node (lf 1204359) (lf 14093884496544365527102) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 15436128358) (lf 30239724216359) (lf 30239724216359)) (lf 12685090977) (lf 6510321745)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 50033081278531) (lf 135805324288167)) (node (node (lf 1677893641) (lf 3178813) (lf 1677893641) (lf 1677893641)) (node (lf 846776247694688404) (lf 16912449622) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101206735) (lf 132507057823949)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 122610245001371) (lf 9445818464107209818288))) (node (node (node (lf 1105927) (lf 141304359002361) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 12080701492) (lf 31338833174565) (lf 31338833174565)) (lf 5570617411) (lf 6913040483)) (node (node (lf 5570256915) (lf 3162395) (lf 5570256915) (lf 5570256915)) (node (lf 8781505959783715651750) (lf 12080021544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 66527500738601)) (node (node (lf 50029859659795) (lf 3227975) (lf 50029859659795) (lf 50029859659795)) (node (lf 1515577) (lf 131956697071716) (lf 1515577) (lf 1515577)) (lf 1728659) (lf 13503584177088541343790)) (node (node (lf 10805829789) (lf 3252619) (lf 10805829789) (lf 10805829789)) (lf 139100906021037) (lf 12839492372788972978204) (lf 135255098540210))) (node (node (node (lf 630813) (lf 141303956250849) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 16107233392) (lf 102815948431523) (lf 102815948431523)) (lf 1614019) (lf 59930162520101)) (node (node (lf 10182728842672787832836) (lf 3408169) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691405347) (lf 123157382692916) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 15906660523)) (node (node (lf 981886983952629915) (lf 3227993) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622839) (lf 6376054855) (lf 140203773452463)) (node (node (lf 11208532131) (lf 3539325) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 16980353229) (lf 140754200477880))) (node (node (node (lf 385031) (lf 3449251) (lf 385031) (lf 385031)) (node (lf 11879686315) (lf 12483436602) (lf 11879686315) (lf 11879686315)) (lf 15503843527) (lf 1062975421309026468)) (node (node (lf 47832446984211) (lf 3391797) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579237) (lf 139650191573046) (lf 31339638579237) (lf 31339638579237)) (lf 16040730831) (lf 68727060930605)) (node (node (lf 14832345243) (lf 3440993) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 1794139) (lf 132507192107185)) (node (node (lf 55528894308389) (lf 1089576) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 105784551419033653416149022) (lf 1711436585126035516)))) (node (node (node (node (lf 1597587) (lf 141304358887647) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 16644087928) (lf 56628540203047) (lf 56628540203047)) (lf 12416589985) (lf 123710025113761)) (node (node (lf 663569) (lf 3358995) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 98966247473176) (lf 7449600047) (lf 7449600047)) (lf 13893214411) (lf 8781695141208057757862)) (node (node (lf 101715094462613) (lf 3211583) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947558) (lf 126458467762266) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16174948557) (lf 139104127590605)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 999920078253801626) (lf 1007699))) (node (node (node (lf 581639) (lf 141304358969585) (lf 581639) (lf 581639)) (node (lf 57728185999397) (lf 12483354682) (lf 57728185999397) (lf 57728185999397)) (lf 13624713411) (lf 6913024035)) (node (node (lf 12013707411) (lf 3211553) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 14630469672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6241755205) (lf 15638257893)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772715033) (lf 131956831289446) (lf 31339772715033) (lf 31339772715033)) (lf 14832787605) (lf 16175194287)) (node (node (lf 123705863938201) (lf 3449251) (lf 123705863938201) (lf 123705863938201)) (lf 16980091061) (lf 139103322218715) (lf 17114783975))) (node (node (node (lf 1417361) (lf 9482770506747171700960) (lf 1417361) (lf 1417361)) (node (lf 11745452195) (lf 16912539772) (lf 11745452195) (lf 11745452195)) (lf 15369543875) (lf 13134550210374361710628)) (node (node (lf 10537312403) (lf 3162411) (lf 10537312403) (lf 10537312403)) (node (lf 12282405043) (lf 136351522422836) (lf 12282405043) (lf 12282405043)) (lf 5436465223) (lf 16040681643)) (node (node (lf 2214830107) (lf 3359067) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 52232641470487) (lf 62129856946225)) (node (node (lf 11476983971) (lf 3441023) (lf 11476983971) (lf 11476983971)) (lf 11732696719070832476190) (lf 53332690034775) (lf 8389615707))) (node (node (node (lf 647215) (lf 3178761) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 14630920282) (lf 11879686309) (lf 11879686309)) (lf 15638077639) (lf 61029808365639)) (node (node (lf 87421443301523) (lf 3522869) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608782356) (lf 125356808634426) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 13429788193594314162220)) (node (node (lf 12684861589) (lf 3195235) (lf 12684861589) (lf 12684861589)) (lf 103916399648923) (lf 104576584825608357357961290) (lf 141303419347177)) (node (node (lf 88255274414894044026257412) (lf 12214902838) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9371806279240076607646) (lf 140202833862863) (lf 140754468831452))))) (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 14630469637) (lf 810742502000967812) (lf 810742502000967812)) (lf 12819308721) (lf 1008928926708908190)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 15435874321) (lf 15906349229) (lf 15906349229)) (lf 114362498449544) (lf 13208364209916567371814)) (node (node (lf 819738705199775878) (lf 3522871) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996995733) (lf 139650460008506) (lf 103915996995733) (lf 103915996995733)) (lf 53331750412365) (lf 16175177901)) (node (node (lf 4228128799) (lf 3539301) (lf 4228128799) (lf 4228128799)) (lf 102816351084699) (lf 104576584825607806998102042) (lf 132507057660081))) (node (node (node (lf 172037) (lf 140204310257855) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 1105937) (lf 127005875298467) (lf 127005875298467)) (lf 1153025970560958624) (lf 1153045214564942032)) (node (node (lf 1204243) (lf 3195157) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 123155503644696) (lf 16040468655) (lf 16040468655)) (lf 14698537163) (lf 66527500755045)) (node (node (lf 828750302635278484) (lf 3547567) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101717107859607) (lf 125359358771296) (lf 101717107859607) (lf 101717107859607)) (lf 6107619411) (lf 62129856897103)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 12685107381) (lf 68725987057755) (lf 1666398938913718322))) (node (node (node (lf 1122313) (lf 17249067233) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 15235342531) (lf 15369789603)) (node (node (lf 12013756563) (lf 3227941) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 16643981352) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14832738507) (lf 16175145189)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119897) (lf 138554572243056) (lf 66524279119897) (lf 66524279119897)) (lf 14765670548) (lf 140203907735727)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 139103053766861) (lf 8121032761))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 327697) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 130307766132933)) (node (node (lf 12147990677) (lf 3457327) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (lf 6375989319) (lf 129757540335786)) (node (node (lf 4093911069) (lf 3195229) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 6510272537) (lf 111225344864161882050265136)) (node (node (lf 8338730055520019054755) (lf 1106053) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819292335) (lf 52232909938767) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 1720444884832075838) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 17248542897) (lf 1843297)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 135805726957799)) (node (node (lf 13745439023113) (lf 3440955) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163571364) (lf 15435874390) (lf 846777897163571364) (lf 846777897163571364)) (lf 12396716465226540220432) (lf 16980484301)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (lf 846779546229620890) (lf 121510733373595) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 1153061708849987774) (lf 1220741) (lf 1220741)) (node (lf 1035927981061849222) (lf 327687) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5033730115) (lf 1153045214564843680)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 136349643374616) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 66527500754985)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 138553498501216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6107586579) (lf 69826438291535)) (node (node (lf 53328528793625) (lf 3473779) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 68725987057741) (lf 1859795))) (node (node (node (lf 368657) (lf 141304224686305) (lf 368657) (lf 368657)) (node (lf 1342104577880981547) (lf 15435874311) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530505150531) (lf 1859779)) (node (node (lf 29138736029715) (lf 3227943) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187619) (lf 102266661453876) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 16040960203)) (node (node (lf 120409073868947) (lf 3490135) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107974297) (lf 139654889193596) (lf 101717107974297) (lf 101717107974297)) (lf 6376054867) (lf 17114718415)) (node (node (lf 3422871587) (lf 3441021) (lf 3422871587) (lf 3422871587)) (lf 69823216705591) (lf 15101304989) (lf 141303956185273))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 12214255633) (lf 4094009381) (lf 4094009381)) (lf 12027736546106338197510) (lf 1062977070778040516)) (node (node (lf 47830433718291) (lf 3309873) (lf 47830433718291) (lf 47830433718291)) (node (lf 6863008549520194945170) (lf 131953610063926) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027448523) (lf 62129722662989)) (node (node (lf 10805813403) (lf 3342687) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665754) (lf 189122443132952) (lf 132507192107241)) (node (node (lf 55528894275619) (lf 10200743941) (lf 55528894275619) (lf 55528894275619)) (lf 17114325151) (lf 69825364451359) (lf 1711436586065559612)))) (node (node (node (node (lf 1335431) (lf 141304358953199) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 16107044869) (lf 56628003282983) (lf 56628003282983)) (lf 17248526521) (lf 6510321697)) (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 7449468971) (lf 17046683665) (lf 7449468971) (lf 7449468971)) (lf 1486230763086635074) (lf 135805726941351)) (node (node (lf 3825410069) (lf 3195197) (lf 3825410069) (lf 3825410069)) (node (lf 846777897163456660) (lf 17046683734) (lf 846777897163456660) (lf 846777897163456660)) (lf 16174948559) (lf 132507057823917)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 120410684874907) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 141304359002353) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 12214255623) (lf 57727112241189) (lf 57727112241189)) (lf 6644359235) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3195163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 12214255656) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 136354743648356) (lf 31339772813353) (lf 31339772813353)) (lf 14698569923) (lf 16175194343)) (node (node (lf 10805829785) (lf 3375481) (lf 10805829785) (lf 10805829785)) (lf 139100906021021) (lf 12839492374438441746460) (lf 17114800375))) (node (node (node (lf 630829) (lf 17249018097) (lf 630829) (lf 630829)) (node (lf 11611234467) (lf 16643981319) (lf 11611234467) (lf 11611234467)) (lf 15369543875) (lf 59930430971941)) (node (node (lf 99516071190675) (lf 3424553) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 125356405981236) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 15906463915)) (node (node (lf 981886983818403986) (lf 3277145) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 6376054807) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 3359103) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 16980353181) (lf 136905708339384))) (node (node (node (lf 647175) (lf 3482023) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 704529) (lf 11611234469) (lf 11611234469)) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 47832447049751) (lf 3424565) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834789) (lf 12482953274) (lf 33538661834789) (lf 33538661834789)) (lf 13893198023) (lf 68726792429645)) (node (node (lf 10805813397) (lf 3473761) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 52233044189211) (lf 141303419363561)) (node (node (lf 55528894341157) (lf 12080021509) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866543) (lf 123710025195727) (lf 141304224653533)))) (node (node (node (node (lf 1597603) (lf 141304358887615) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 16912449541) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 855787295642878112) (lf 141302345490593)) (node (node (lf 1187977) (lf 3391763) (lf 1187977) (lf 1187977)) (node (lf 91277957943850287122169894) (lf 100065759117336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13758980291) (lf 9076843046387410583718)) (node (node (lf 88520954912905) (lf 3244351) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835947542) (lf 131956025983066) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353741) (lf 139104127590573)) (node (node (lf 10671579287) (lf 3375473) (lf 10671579287) (lf 10671579287)) (lf 68723570810925) (lf 990912328639266970) (lf 1007667))) (node (node (node (lf 1122439) (lf 141304358969569) (lf 1122439) (lf 1122439)) (node (lf 89462576903014139050622984) (lf 704519) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 14161584323) (lf 13060754226330580041762)) (node (node (lf 14161191059) (lf 3277089) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795126800) (lf 15033172008) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 102815008792731) (lf 3457359) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279136297) (lf 136354877866086) (lf 66524279136297) (lf 66524279136297)) (lf 14161584277) (lf 140203907735783)) (node (node (lf 15100813469) (lf 3473785) (lf 15100813469) (lf 15100813469)) (lf 16980091053) (lf 123709890977949) (lf 17114783927))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 12550791339) (lf 17046683655) (lf 12550791339) (lf 12550791339)) (lf 1679557) (lf 13134568226422339960868)) (node (node (lf 12147925139) (lf 3195179) (lf 12147925139) (lf 12147925139)) (node (lf 12550840499) (lf 138550545711156) (lf 12550840499) (lf 12550840499)) (lf 6376005711) (lf 15235375275)) (node (node (lf 1946378261) (lf 3391835) (lf 1946378261) (lf 1946378261)) (lf 16711622809) (lf 47834326425623) (lf 62129722695761)) (node (node (lf 12013854883) (lf 3473791) (lf 12013854883) (lf 12013854883)) (lf 12819325111) (lf 69825498701915) (lf 8389615675))) (node (node (node (lf 9961593105864873607174) (lf 3211529) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 15033171985) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 61029808365607)) (node (node (lf 100615582834835) (lf 3359031) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363446580124630417428) (lf 126456320278586) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 13429788191944442740780)) (node (node (lf 14832345237) (lf 3375461) (lf 14832345237) (lf 14832345237)) (lf 103916399583387) (lf 104575551798932480008470554) (lf 132507057856721)) (node (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 12819341497) (lf 140202833862815) (lf 140754468831420))))) (node (node (node (node (node (lf 548883) (lf 2089087) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 14630821978) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12819308705) (lf 1144037465621479582)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 15436226662) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127556637982856) (lf 13208337187768711561254)) (node (node (lf 819742003801809030) (lf 3277113) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103916265447589) (lf 14630469718) (lf 103916265447589) (lf 103916265447589)) (lf 62128917192783) (lf 16980484325)) (node (node (lf 6375612447) (lf 3359079) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 122610379350227) (lf 141303419314385))) (node (node (node (lf 303109) (lf 140203773386943) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 1187975) (lf 127005875364007) (lf 127005875364007)) (lf 1153024871049330848) (lf 1013431976714698912)) (node (node (lf 1543675923) (lf 3227925) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 125354526933016) (lf 11745452199) (lf 11745452199)) (lf 14698504387) (lf 57731273498665)) (node (node (lf 828746454143238280) (lf 3178821) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 5839151171) (lf 62129856897071)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 12685107373) (lf 53332555816989) (lf 2023651))) (node (node (node (lf 9739988966106397196292) (lf 141304224751857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161633475) (lf 1892579)) (node (node (lf 14161240211) (lf 3309861) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 16912449576) (lf 1466419) (lf 1466419)) (lf 15906480331) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3408215) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279021593) (lf 139654083887216) (lf 66524279021593) (lf 66524279021593)) (lf 14094467220) (lf 17114718439)) (node (node (lf 2885984291) (lf 3375485) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 139103053766813) (lf 206716307046456))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 7315234859) (lf 1187880) (lf 7315234859) (lf 7315234859)) (lf 56630687883331) (lf 130307766132901)) (node (node (lf 6641530511650192507012) (lf 3178801) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 123157516910646) (lf 12282388627) (lf 12282388627)) (lf 7449731143) (lf 130857051963562)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (lf 34638710399003) (lf 8120885273) (lf 13577312605488510795824)) (node (node (lf 1351717) (lf 1187845) (lf 1351717) (lf 1351717)) (lf 12819292319) (lf 69825364451415) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 1720444884831944766) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 17248542881) (lf 6510338141)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 50033081294923) (lf 131407277777095)) (node (node (lf 1677910037) (lf 3506491) (lf 1677910037) (lf 1677910037)) (node (lf 846777897163571348) (lf 16107044950) (lf 846777897163571348) (lf 846777897163571348)) (lf 123709085573325) (lf 16980484269)) (node (node (lf 4228112407) (lf 3506535) (lf 4228112407) (lf 4228112407)) (lf 855786745484361882) (lf 122610245066955) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 1153061708313116862) (lf 1351813) (lf 1351813)) (node (lf 1035927981531652230) (lf 1105960) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5570601027) (lf 1153045214430625952)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 138548666662936) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 66528037642341)) (node (node (lf 50029859676187) (lf 3162439) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651826838) (lf 139653010145376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1794259) (lf 69826438291503)) (node (node (lf 53328528777241) (lf 3506547) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 68725987057693) (lf 1859763))) (node (node (node (lf 630801) (lf 17249050865) (lf 630801) (lf 630801)) (node (lf 1342104577746755618) (lf 15436144742) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1459208065340948484) (lf 1859747)) (node (node (lf 29139004465171) (lf 3309863) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557187603) (lf 12080300084) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 16040960171)) (node (node (lf 837756402579759250) (lf 3539287) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 5839151175) (lf 17114718383)) (node (node (lf 6644129827) (lf 3473789) (lf 6644129827) (lf 6644129827)) (lf 69823216705583) (lf 139103322218701) (lf 140754200477928))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 12215001142) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 1062977070778040484)) (node (node (lf 30238650343447) (lf 3277107) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (lf 14027448519) (lf 62129722662957)) (node (node (lf 10537361557) (lf 3375457) (lf 10537361557) (lf 10537361557)) (lf 94905178115550791936065562) (lf 189124053745688) (lf 141303419363565)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 69825364418639) (lf 14020088513050138345532)))) (node (node (node (node (lf 1597575) (lf 141304358953183) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 16107217008) (lf 56628540153895) (lf 56628540153895)) (lf 12685025441) (lf 12986944728738600452128)) (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 4228243495) (lf 17046839422) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 9076870068535266394310)) (node (node (lf 84626873552489231146975240) (lf 3277117) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 123159932829786) (lf 1499191) (lf 1499191)) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 999920078253867210) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 141304359002337) (lf 188423) (lf 188423)) (node (lf 31339370061863) (lf 12214919222) (lf 31339370061863) (lf 31339370061863)) (lf 6644392003) (lf 6778806307)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (lf 6241787981) (lf 132506789404901)) (node (node (lf 50031738707987) (lf 3162443) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813337) (lf 138553766936676) (lf 31339772813337) (lf 31339772813337)) (lf 14698569875) (lf 17114734831)) (node (node (lf 15100813471) (lf 3408249) (lf 15100813471) (lf 15100813471)) (lf 12685058221) (lf 15101305051) (lf 16712130791))) (node (node (node (lf 9887797121271134814212) (lf 17249018081) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12550774955) (lf 16644104312) (lf 12550774955) (lf 12550774955)) (lf 13758931139) (lf 13134568226422340206660)) (node (node (lf 10268876947) (lf 3457321) (lf 10268876947) (lf 10268876947)) (node (lf 3959840787) (lf 126455917625396) (lf 3959840787) (lf 3959840787)) (lf 1695823) (lf 16040878283)) (node (node (lf 981886983952621714) (lf 3293529) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416622745) (lf 5839052823) (lf 1974385)) (node (node (lf 12013838499) (lf 3383707) (lf 12013838499) (lf 12013838499)) (lf 11732412989545260630046) (lf 9298167940976811278492) (lf 140754200363192))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 1187926) (lf 12684992683) (lf 12684992683)) (lf 1035941177349128326) (lf 1892455)) (node (node (lf 84022336846697872777953286) (lf 3473717) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 119859250413626) (lf 33538661834773) (lf 33538661834773)) (lf 14966972619) (lf 68726792429613)) (node (node (lf 12684894365) (lf 3490145) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 88253503491431971867082756) (lf 12080685108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866527) (lf 140202833862875) (lf 141304224522429)))) (node (node (node (node (lf 873787397950718084) (lf 141304358756543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811120685952352403462) (lf 16912523388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1153025970829459632) (lf 141302345474257)) (node (node (lf 1319057) (lf 3490067) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 102264782405656) (lf 11879702699) (lf 11879702699)) (lf 14698520779) (lf 9076870067985174806694)) (node (node (lf 101715094446217) (lf 3277119) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437233557518980268054) (lf 136354072559706) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16175079633) (lf 9298240007367613317292)) (node (node (lf 12819095707) (lf 3408241) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 999919527894007962) (lf 811091))) (node (node (node (lf 1237127) (lf 17249067257) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 1106006) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235326147) (lf 15504023779)) (node (node (lf 10403111059) (lf 3359011) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914660876304) (lf 15301640232) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 7315628109) (lf 16175145191)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136281) (lf 138553901154406) (lf 66524279136281) (lf 66524279136281)) (lf 14832672917) (lf 132507192058063)) (node (node (lf 15100813465) (lf 3506553) (lf 15100813465) (lf 15100813465)) (lf 16980091037) (lf 14832853197) (lf 16577781943))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (node (lf 12550758563) (lf 17046757502) (lf 12550758563) (lf 12550758563)) (lf 15369609413) (lf 130307766132963)) (node (node (lf 99516339658901) (lf 3244331) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 139650057355316) (lf 12148170915) (lf 12148170915)) (lf 7449747535) (lf 130857723248842)) (node (node (lf 4093878299) (lf 3440987) (lf 4093878299) (lf 4093878299)) (lf 1116994424628740248) (lf 52232641372183) (lf 62129722499121)) (node (node (lf 15235080355) (lf 3506559) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 69825498701911) (lf 8523833435))) (node (node (node (lf 1302673) (lf 3227913) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 15033573472) (lf 15906250925) (lf 15906250925)) (lf 15637979273) (lf 56631493189671)) (node (node (lf 100615985504407) (lf 3408183) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 16175177957)) (node (node (lf 14832607389) (lf 3391845) (lf 14832607389) (lf 14832607389)) (lf 105015911276715) (lf 104576584825608357357961242) (lf 132507057856689)) (node (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 12819341489) (lf 140202699612367) (lf 140754468700348))))))
set_option maxRecDepth 524288 in
private def p2469695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x275c4c34be18f561ea42a28547061e05fc267806a97bf18cc32c4bdd82fe175c26284d30dc92f6e3da883d0fa52f661db806a979713145e54bd78ce219bc268871500d52f4627e8bd097ab097c3734bd38e6a1b9a5e8c2b101212f3e3da883b10512f36263859c9797131c3fd4bc98f620dec2cc4bc78c8a1eca5e2c743106a20a25e1c97f1783272c4db4bbf86361a145dec903131b26944c64b8d85f220660f38672818303043d9455f971a2cb440c855f04ae29fc5058bbd098a17540354bbd971a2cb42af88190daa2eee1d588029753032c17e4b8d9032157c12e825f04ae29fc5238a0b0fb21f6c5978b17094e129424f8b8d003e02440358ba9029a0bac1fb817f07112ee61c481a70b312ea640c855f04ba097c53f8a4714161f643ed8b2f162e129c5d4801f172f05342cc4b8b87c20e2240cc55f04be291c5058b9710321ec45c68b170fbe2cbc5c58bb787c60e225dac87513052ece078831c975b085c18d4b8b9416291c2af825f1032031c298801e9033157c12e825714fe291c505881917162cbc3ec87df165a2c5c0a5814d028a02445c1870d00d61b7c2e284ff0b2d2e2e40c855f04ba095c53f8a4714162eb459687db162e052c0a6814517522e2c5c1806b0b2e2ec626986de975b2e5c5d688390ffd2eb640c855f04ae29fc5058173171f174c035481994fe157c5cb8b8f0b3e2c5c3ef8b2f0fb62cb440c8a0b175a2ebe2ea870c975b2e5c5c7859f162e1f7c59787db165a20e43fe481990320e243d588030d9e20c240cc37f0ffe206440186d30f652e3e5cb855f04ba097c12b8b8f162e1f7c3ed8b2f165a2ebc5d88bad1766207c3ff4bb38abe095c12f825d171e2c5c3ed8b2d172e1f7c5978bb110722eaa5d8c6cf10361ff25d7c7af0da61ff440f8388975b1b7c3fa8bab06fe20943d94bab87121eac4154b8f94fe291c505859d17522cbc3ec8b2d171e171c0354b978abe097412f8a7f148e282c1be8b97165e0eac59687db162e2e342cf8ba98c0217fc0484ba78f762e9632387b297471e9c36f4b9d840a19ca5cbc55f06fa097c12b8a7f148e282c3ec87df165a2c5c1da806b171f17142ce8b8d8a6e14d400f455f94fe282c2af8b8d0f5a1ebc1c68b8f172e2cbc3ec87df165a2c5c1da83b30b3a2e662e2806a972f2e3c2af8b8d0f5e0e341c787ad14fe291c50583f707ea2e2c04886e317362cb43ed8b170bfe167a5c7c55f171a1ebc1c6838f14fe291c5058b8f165e0fdc1fa8091093612945cb4b8d8abe29fc5238a0b171a2cbc5d18b8b0dce2e641c6838b05d20bac5ce801e9733291c53f8b8d165e2e8c5c586e70dc2157c5058b9b17322cb43ed8b17094a02441fa8b91071d2e8e5c68b2f0abe29fc5238a0b07ee0e2c1c787b105d20bac00f8b990dca2e6c59687db162e18042cf4b9b876a1c325ccca7f1416129c24e8b97962e1f6c59683b5076601aa5c6c55f14fe291c50587d90fbe2cb458b8b8d094e2e3c1c68b9185d20bac00f4b8f8fb22cb41da8b90971b1b9438683b50b8e0e343d8859c8abf29fc5238a0b0abe05c45c6814b029a2e0c5ca8b8b165e1f645c88b2d0e1a2e3a5cac6e10dce0a14263806a971b2e5c2afc55f029a0bac58b83870fbe0f8c597489b8896151a2afca7f148e282c5c1855f029605145c6801f05d20e1c5cc86e10dce1c342528b2d01221f645cd455f9416291c58b87df165e157c00f82e90afb0f8c1c3455f8abe05440b9816f162e1f6c5968b951656282c5238b830afa0e1c5cc8b9d0dcd15f63cc87b105c60b744018ae715a61ba4380870706722ca459286af16be26dc438897f0cae112c2a4455f962e1f6c59687df165e2e545958a0b148e2e0c096879d0f361e6453f8a7d148a28240c1813d07ee1c341c38b8f0dc21ec417182e905ba123439087370e8e200c573801f15a62ca459385a1085210ec19c86a90f8e2c244da88791136256c4c3857d0d0a1a0c2f2855f0432086c03e889110c6218400580b5173f032c2a34b959416291c5c18ba30f560ba41c0801f171a2c5c5cf87df0fb606845978b9516592e3653f8a471416052c0a28b85094e1c343738b2d0fb22e325d1ca0b148e2e0c53f8387033e2e6437086e7098e2e7400f8b9f028a1294035809105062e8615681e4973f2c5c0a887df0fb605cc5978b2d10661ffa5ceca7f148e129c2518b1701221f7c5cdc3f5165d2e660cf8a7f148e282c15880910e9a13e45978b8f0fb21f7c5968b17028a1c325cbcb170fb60eac5964b95906620b25c9c1f315792e4653f8a0b0fb21f7c5968b170766127c0354b8f94fe291c50586e50dc61934327801f029a051c58b87df171b2cbc5c5c74f0e9a02425c4c891170f015c442c8631109217642e800a970b193425386e497071934327801e9703002c02b885d1386220a5bfc9c310b92df618d89b516f7275c47e4b79911e270c49f470d8e1e1c340354b77894a17fc2cb4b7585ba0e941c44b73879a20325b8c4a108912dbe10c821b16db002c03e8861138a22425b5c89100f92da63f48b6790e627325b2c7a516be269c4eb89b496c710fc21d86de96c31aa43e34b5f8d5e1f1a5aec4610ce12d6e071854696b32b5c3548ad896af11842a04b5596a62cd459e86a316852d4e5a98b310d522cca5a9c6a50d5e2cea5a8cb0b0ac62c925a7c02d017205bc0a7807f00d5) (q (ReplayFast.packedGroup 6 0x31e06381509a431c043c94d1f8e421a0a61acc350639347629b814e9a370d4c5374d199786196268bc2250d3d345641a87fc9a2720d43fd4d118bbe202a687c0f114c52d9e5b389809a1b0d3c16d830c9a170f1c1e68d0988460eac5394d078b421522682c52710b9340e10b868690c327144304b89971201f2680c2c9063933f6050809f067233f267fc0d105f52da6441805690bf2da44dc485d90be217267eca6f07d2109267dc07d0e62225c4b5899899f3270c49b432583a60c941884cf78a5e1662621c84f19ee309438b8c4299ef1ffc3fe85d518e933d63ec87ed138e21e44ea8b72984b0efc6124cf3899a13243364cf184461a62676cced0b9e1c6c3fd4ced989233b2677c1bd0ba218a2676c7fb0ffa17446124ceb8e821e52671cce10e361c746714ce99426283c673c63f0ce1339667087190e2e338e5cc806b077e1ffa670c7fb0ffa0ef45cc4cdf832e068c2114b998b8e2e6266ec3e91059336e0df812899b30eec1874cd788e61a5a66ac7ad0a8d334e39a869691af1afc34c487591ae21d4667c9bd0f8d23ee071812490ef23ec43b87c6988f18842a54c0988c2152a5f0c73d0d31260e1e68c8c91a30a04035431993ce008450c831913060ccc46887d30f6a28843f087d90fbe27f450e8a0507561ffc3fe85c70e19260e18c879d1432322c4f68027004a234466687ab0f6a28843f087d913fa28745f089f505fa23dc43a898306ba311c3eb4be193ce00841ad83b10ffe1ff4187817d0e19234618c8c0914310c6650c88d117c2333c66987b913f20c643da8a210f6e284450085550d92311c50a897d0e4621e44ea881299a70ccc3e94ccf86661f5a5f0c8d114322f8466787b919a627e2667c33301d2009c0128ccf1096287466989f918b627f4165839705fe23dc43a8983188d334e19a89f099a332943f44ccf86661f52652cc17138d2f864688333191627b44fa8be111a20ccc50c8a0110ae20fc42a8a091442329450a4c478d421b1c3608cc691a3286462388d113ea322c4f68027004a0d7466787b90f6e27e450882c905fa23dc43a89830fae1a8464f86c71419333e64589ed199b0d743e94ccb8e6e2f3a635c66d0fea1502623ca191402311c42b8a08988f31ac46889f5107e21545108a150bbe311c652c5df194a1f52623c027004a1ee43db89f914220b243918c46994b1a8436386c1141a32945084c6b99160d744f64c6993ae25f262cc9bb1291234664589ed11a231aa4a2c9d712892346500883f1442215c50485df191627b41ad80e917c21f544f888d10d82316463489f898d70d6c3e987d70f721edc4fc8a1118d631625f0c7ab13ce00840718be1061e33261408310995b2f8c4be4c598d421b1c3608cad18b1331e6638a10995b28446568a0c998f327c5064cc580fa0f5c661c895132e247a48ac9c51229330638087fa997f19043d94cbd8dfe19ba63dc4dd18f521de43b89c092db0b741d2830c913325b4437c07d10de226265dc7b90fa532e61cb836c994b1c8c64f8ca5101532de29285db0afd32d63d786e091a31a8441f8a210f72009c0118c2d17d60f1c106880f13aa21e44f888d1048532ce0a6859e99630b2417e4c8b99162802657c3b1100532b66438c9e99571c4c0354ca987761ffa46cc87711b1329e396880a91ab26ec46a4ca5982e25f2651cc990fd9328647882fc993f00a40138c0c993b11843364c758e2e31d264dc7bd07d230b264ccb6711e9325e3918c958c661a0a649c6330d0d324631987230d461a1262dc3dd18b5323e17183f3071132362ef880e991703c44fc85670aca28645048c8990ae2fee3dc8bfa990f25fc4694c858ea220a2641c4d909293206156809098ff1af43e74c7d869e1f4a63dc4df101531e648983a298b3009c01186a118b131de1ac87d291e7272c479497f939625fa63ac71900d522c64bc88b098372d843918c1a98e71b243e74c718b9231be22e854098db21cc4dc48b3938622ca635c21713e131a610b8a1098cf203c274880c912301f409d8891116b271445a4c6585c60eac1c44c638dd61a8c5ef4c6190160a6c1eb4c5f9832203a62ec7291015316e171832a98b3090c4f84c578bf631563a6882898a726f44c6868498a3118c0354c4f90ea235a626c4a50b3d312e22b854098931c740354c4785fa23c443c89d51015311639e882a9887174c3fd4c418fda30fe4db8c3d9396272261dc8570f9d30e62ec880e986f20ec3e74c3596f623c2619c3e316e930c64388988985f17744074c2d85b60d2c1954c0b9816235a614c52f185130ae253859e985316dc2cc4c2790ee23ea612c3bd00d5308e4db89cb11e60bf2610c87112fe196a60fc84b0fa5302641f884b181130765da88f69837203460cc9b5182f275c4ea4c158dd62832609cbe3136930464dc89bb134121a6434813a981f16943f64c0d8c66196a605c9a51379302651087d91439301e17382e5003d23364d988cc980b0d4c3e84c038e6a1a62600c36b121321e44844bff85962ff6013802505f92fee1a987d297f31b145fbc46109152fd635c87ce97e71c1c3fe4bf19376276a5f7c35910aa1f42499c9b31265218e03e889110c623741254bed8b4215ea5e0cbc111e523861dd842690d322dc43488e104952fae16d87b9069e0cb25f4c8530f9d2f9e4cb88e097cb0b2c1cb82f897c7) (ReplayFast.packedGroup 6 0x1fa44e689bb12920ccc04e85250ace298c094812b01d214fc24284650ac2179c6a54791846a028c04f805900ba175c316861914f616844dc8791151d26e64ea8a768f2326e435082350146027c02c805d0bae18b453d8a930fb61864541809d0b42358c42f86a50a7e2a2c54384891082119454b8a770bce14943c887e9139a26ec4a485610ace03a40918a628f23028c05086e90e6a1e424dcc2350146027c02c805d0bae18b453d8a930fb6186454185a114ee275454787c710be26dc54589cb1082272454b87e90fda1ba41c889b893ab149454987db1506016c02e8853107a2a2c38f8a970dd6179c3f489c713ae256c4ea857b1016123439087231a662a1a30cc2350146027c02c805d0c32175c3168d351a97211454b4d3594f618642d08d4b1a6935363638bf69a970e4453b85e715261f6c3f689c713ae27544058bf70d761b145438723151534d653b82350146027c02c805d0c32175c3168a9314f6168442b8a8f1ab234d469cc7c719fa29ac1a18a669a6b1f6c4db89b913961ba46bf46199b16186454586c51a9918662e58618973b30643e349b98bce14944db89b9136a272c4dd89d712ba276c69a46198c322a5c6c58a7b0b4229fc5fb86a10d7634e45434619973a2a3c11a80a3013e364430c4d358fbe34d42bf880f058e04b41e383691a9534e639180a3013a1f7c2ee880b13b627644dd89cb13162574230848508ca1a0c318879f0af6123469c4b9d9b162e726c7c9dd0ed236364d289a29a5f34bc3424b9d8102016c4f5808300ba1c1c32086e10dbe12a400e843b088e09843368b9d05ba0ec43d987c90ff9362e11a808100b627ac513808300ba362c3208d8f151e1c1c6c987550f6e1ae4336866f1b1a116c29c84a90f661b945c882609b2720cc3da87fd0fa60ff44164d91906e18b26c7c5cb0c313636041805d003a075425486e49b171c446c4c6411b031b1464e48e18142027c1ac88e09127224c03e4d7b8e6e20ba690c6b70cd9220e02b8883126f270c49b84949a1f1eec3a3882897071c84690497792f225da5bfc7af0f5a08d42d08a2713d62e0c320814d1506167c37586dd0fe60e441c648fd8f662e441c08c2a90f320fc43c46198c3229fa43cca77151e21146c248738f62129c5c283850b3d21c612f838e90432a3c30cc56314ed08d66bd8619151e360c537883f0f6a2dfc5498a770b4208d41e383e314e61f7416888211afa1fb4535839106b23602410c9c710f223f43e987ef86660d74687831c846b29dc6bd8619151e360c537883f0f6a1fbc5458b7f0142027c02d8059084a108c199835906ba0e441e28a6b14ce298c41582c901e21c8441089c71392273443c887110e623f44cf88f5063e0be410b81e703e608d41188a8715061d8c35c863f1b0f1ba433748219af60e443f78a8b16fe2a4c2d087ed0fe61f6c37486eb14f62a0c320858910420de43724d83907e028404f83e906a6109230cca7719fa18626c0c0a1013e107440f842699fb027c04e856714c6038c1ab812a8c3329dc5358d851af616845bf8a9319fa26dc43889c91afa29cc1f180a1013e16dc30c8a7b08461f6c6964d7d8fba0e5c3f64cfd94ee1fbc5458d7b1afa0ccc67e86191b0935f65af87c7150635663508bf6904314bc2c487b310421b7a3f7cd7b14ee1fbc30c883b14fe158c54747ef96fe35ec53b85a10fdd2fde051809d17ed1fbe54980a30142027c6c08a6f1ab235f42128427104e0f8c1c887950f2629cc37487dd0fde272443889b71b061b245474d838d421f1c19e8a669afb0d641ab8a8f0ace298a6accd8114de2a4c05180a114d6360c413882507c61e4c53986e90fba0e5c3f889cd1afa21cc54789811ab2299a6c1cd8114de29ac1648a930142027c212842306660e446c189c71afa21e454788fd0f6a0d744158a6714c61cf40788a87042e0c7a6c1c0a30142360c3f94d7d8bb2271c43c8d7d14f617dc6c2c56314fd36063de83e90e6e20aa6bec7db0a4a35f46c04d838dd21cdc3c94d8192b6269c2bf87a5025a0b241688a6b186629ca6bec737014602846be87949aff27243f44d7d8d7e1b14543863315052dfe041807f0b82172c30248b980162dfc45c4d7b810601fc30485b70c1535e6391880a90bf2d7c375885e9a0718cc6814d7797c6271a6bacc2705f135ce4ea8d7193ae26726b7c7550dbd35b616e83889ad7028c04e86a10d66122c6b4c4611505359e65287ec9acb1fa4652880a9ac7028c04e86a10915358642f87c69ab3028c05087cf0d421af43c986c3150e1ba46aa8a8298d318cc199883306a60ff453787fd042e0b243748d5918d235526afc2c905f1357617183869ab70f1c4154d1f88ca347a44dc0cb1135356647e898706361a141e387211055355e06e83129aab07cc5ef4d5398d223f26a8c1f30cb53426050809f1022202c1e387e11a11353e36c838e9a9b028c05087950fea1e426a5c38914e5352611887629a8f1a843638a8314ce18cc6a2c2170d0930c610b87a50d0a30c44d44d43863635064ed8d3f9376240269ec9db1a7726ec4c54d398e0e1b7a69bc0a301421c043cb4d358fbe256c4d389d50af61e94405848d0c621c8436f4d338c8e1b7a698c7010ff934be10b8a669a5b0e443f64d2b83e60c02694c1f31819349e23284849a4b1d1c4154c7d8f7231f2691c9451369))) (q (ReplayFast.packedGroup 6 0x2232472c97912c123064bc894c89d72694275429d934a0a723d2c9b10f4922fe4d787a4914326ac3d2489f934e1e9244ec9ad0f4918f64bd863c89d724f427542d991de0b6214ec8e50539074646081d0912f22fc0e840b5913a02d244ac8a10169223644f80b480fb225c03e4889912a01f202bc88d00ad221e443805690db222402b400b90da002a435c86b0015219e433800a90cb21940054e058d52380e3568ac297ab193c5ea4d098d463422661c72319852e463198b9096df00e45b74ce5909e33926b4c6331ad10c96172832493071f844c14c458f7631126c8c6bb1b21365e1728d969ac70d446b14d558d4e3552677c85119dd03e601b80f8857b026415e4bd38c8e2f4a15fc099057d06c604b81b081a700940694b738fc22dca15dc099057507ee01381fa83ef009c0fb41f9804e07e207bc03701ed087601c821c843f00e410f446b807611aa236c03b08d9113e014844e8a17026c28540478046011a286c09b0a1938063ec880c9b87212c6e1452186b225b223bc04308ed0b16051852081cf00b407340a181420b12024c03d0091070604f81c097a3010c5e84103807e040a083c03f020d041601f8104845f01041174229808208a2084c03f0211082e017820a845b0104116422b808208aa103c02f040d08260178208840b00bc1024da9813e36a26ffc4a50b2d37f625286e49bf706fc3174df99ae620326fbc4a50dbd37d625286470e921b7a6f9c4a50a0137c619b8bb29bdf1b3c33748f5937623d26f6c16d084137ae3dd882a9bd31ed44154de78d421f526f2c1a10711378e381870500d5378638687fc9bbf095c1c3488f911e01f26eec49b0dbd376e2d78dd9873e1fb26ebc29b05320c6a6eac3d51ba7178c4074dd181a20e7c17d4dcf82d20bea445c05712d6222a6e6cc6d0f8d268e374867292eb268c4d289749b9706f42114dc98fb21faa430c8610015221615d8057110a23a265accb5070d24ae4d9892a9b8f0a34145831a9b8b0e441c34929938a24a26e1c3ab0ff907760ee81db070d37063748dbf8c8219ba6dec6470d3136ee6b987629b731f6c2d287e893930e444e589c90fd536de13a83869b6b1d1c4184db38c3a10726d8c2190c761a126d7c5190c4d330e392872700fa330c1ed4b798a1a2de403e4dad84be0e1a6d5c4651b4d36a60ca816d0381369e28184849ae31bac3f549879ae2261a6d2c8590a3e1e526d1c7630fd6368661e899e9b3f0e3c1c381711729367637486e099571c54655492f938624ba6cdc6590cba18d42274d9985a20f341b64d97844a0cc26cac52f0b821ffc6c9ccf70b2e0a140b88bcb00d5364631f832f88e61a72193c32f0f560c9a6c5c3d50be2203a063c2e30f660e1c1c683f1018d360e5e082f8971f17545c74d7f8b9e17440354d77882a100c1944d698d4a1f1c60986869ac70f9c07f832a9ab300c433849a993521e925dfc217177d32060208c809a4f1d141fa882a9a2300b40188546995b0b2c1648ae0986f07cc61b8d5498ff295c048488f9386223a61bcc1d05f12e463418cad0cad2dfe01680310a91208630c88210b6e29fa410c059104122be03e80f7112a265c4574a7385960be24eac3f30661016630c85c100b126064e687f080b71ed461b405980b62a2c02c88798d9224023f7c7d91a2102763ec87e880b701645438235013a1c8c02d883f152d02762d08059150e2a4c4ea8d4d12022a0c31986eb0fde0274225865712fa26044eb89bb130e27346a387e914de1f646c18a968fdf2a4c02c8a870c6616844ea86831a12262454b89cb139221e43f749d58d42240204ec0a3013a349a47ec6a30cad1fbe2d08a9311fa1fbc3f486eb1ad123f654986190a5e08d44f58a270fb21f7454b8a730f6a20b45bf88fc8fdf27543f74309861219c24eac7e90dd61b1c54147ef8fd21ba43758c7e80bb0b6c187405b8e421c8c54b87b51051016630c85c11a9a356453f86c10c8e18643db8a77046a27ac5138a930a5e1ecc1638059172227545398a6f0fba1f546b18a9713060f344ed8d3f0fdd0166323805b00ba129c2cf8059070a21cc5e9871e9ac71edc11a8747107e20a26acc2350146027c42b862c9aa30e143d94d3793762602697c83f0fa5346e42a8b829a1718cc3538d509a131f643758c971aee1fa2482c925120931fe54186410cd931a636e838e80b301fc02c8c07818a053a4eac9eb144e301a3c8c2db0f6518663c885cb14fe1864410498b83e60bf2480c0a3013a289c04184890916114c23b48e19832202a30cc7910c3208d44ea88e1152e1ed4414882d0e8e2a1c3da87cf0d421f4c5418a6706b231a453548e18f22172c53f8a7b0bba1f7c4ea861915062384545890117062a1c319880b13b626ec4c58d371a1231fc5374d098d4234ba63fc7b918e52fc6050809f078e342468d842497071edc63f4901814602845c148e194f617743ef8a8311c229ac5f887d306a629bc1648d09101e276c4dd89010fde29da684c0a1013e342a5f8c8e114d61f7c3dc87b714de29dc54382c90a4a18cc39187a51a122fc44d54d4b8f6e1b043e74d358d46325c69e880e93ab212c3c849b98f6e252636087d48f23186453d82350146027c02c805d0b42175c316879113722a3a3c8ca770c322a0c02c805d0bae08d4051809f0c5a1e4442c8a8b1526168453d87db0dd6) (q (ReplayFast.packedGroup 6 0x220a602ce971d023a8475b8eaf15ba2b1c5a686c71a96301459f8af11dd339041e68335042e3b0e6a08e7e9d5f3abc7614ebb8d8619ba757cebb1d5d3b9e5fd8ae29d77159475d86c71dcb0d743eb4c058f723012771c3cd06393b8649e8edf93b2202a76eca8b142e3ab276dcb4b1db32cbc76bc56316293b5631f866c9d2f3a5c7688b369da70adc3b44ed1941e3b3e5418eac9d2f3a5c75bceb71d9b2cb4765cb491d93158c5894eb79d6e3abe5018eae9d8f0f441e78b889d8b1ebc1954e77868639da75bcec30ac63ace50d8a8f1d593a5e7408e9714062c4c757ca771d591f4658787b906a61f445864e979d2e281c53d8ead16411f4635e87d09d2f3a842928eaf15ba2d341658bfb1a962bc474b8b3e9d5f14947578ad30aca2a6c6a58ad70c663b0456f8ea115963acc1688e929d5f149476185651d6e0b2c7508bfb1d66276c4508ebb1d5e333402c87a91a223ab2759cea11d66203a761ca0b14fe3ab2760c7b906aa1f4a757ceaf199a3aea75fc13717013af65338eac9d5f18cc3d487b716fe3aba75dca6313de3ab275cc8a7110d3ade5118a971d593ace1e68eb29d6b02bc2c24eb393f629bc7564eb194263abe5438ead9d3e17542e98eab8e1a30943fe4ea994f6005c009801512b924de49b89269d4f18cc3a38b1a9d4b0b2c49e4ea38f6a20b2744ce8902713a863f087e316453a7e3fd87ff077e1c3274ec63b08d922be1e788ae9d3722b44494e9985ca08aa74bc6331d2b3904749c93d13b13a460d8886d11793a3e01d84e108da002c49a4e8d8c6624f2745c8bb03613a1e31a8e869d1322d45b54e878c6e2db2742ce85067a0d0c5654e8595660ce455a4e838fc21f7c57b4e819d023a0c58b85e716113a0e2ee85df160d3a065978b150bb62c8a73fc2d1063539f612886e29cf72cac2d28b1e9cf3097c6cf4e778f8e2d443598e75957a39ce2b18ab89ce314242838b889cdf0394736c3b9061d39ae7358ab5068e2a72735c33f067a2a62734c7a90a7e10ec2ce4e6783420542732cb2f0b4a2c8a731cb391cc31acc5644e5f995601ac23186729cbb0aac15781e49cb7088c34f4e5995de2c047208b4a9caf097c6f186e09cab378c36f4e53811e13dc728c6e713d60982727c6bf0d2d393627d84f70891392e0d281069c9313ec23b4e478342053a722c64b0c9238ea721c08300fe18226acc02f1ab139061e6880e9a072ce45648b411a062bca71fc4ff0eaa022c3044e3d805e00b418846078c9e0b7c3d946038c0e02343014e3b811202143044e398fba1f645824e378a6219343d94e35834a040a719c45d090938c62298484986f381c61b4e2f834a0422716c6490d2d38ae35886b5166938a6187831505be081a713ca1b151e01aa0abc0e10a8a06042998156969f14bc320845b094e152436f89eb0b3a1c245a74e25958a2c0456d8a5b1669388e5928569154d383e6328e0f0dd6388659285a51631387e5748a371595387655180f115c9386e58385a51611381e7038e199612159c5524e0d8c9a193c00f49d79c16275c70687e89c2f384c2eb85409c2b00c422d8a569c27151c0be85409c230b8429987b2946708d42df8a329c1f3194706c7eb072e2b4c2d28ad09c171f6c3ee8af69c13028413f82730dc1381e2b185691541365e4d48563135d33b64ae85a51351325e21d8457148d28be00c82e1145d31963ee8d7d0fd21bac56a4c3796562c442b28aac94bf2b4c567856315b5296e1cb87dd0dd628dc64c87ea94af0bb401f8041064d294e2ce8a4700ce053a527c04300821a7a525c93d0d0e157418f4a478dbe27ac38f4a4395de269c0ed8328947f19cc4f2c1d513c928ee35a87c683c31904370866f03c2279251bc1f317c928ce2c485c313d601aa517c0dd14570c441878281040d275e4eb8af70fb61fa2513c4a70891289636387d493d71b7c13c86e693cb09d410249d795f2169457b49cb83e22f7a4bac61712ea1daa4e2c6a7186d270e4288cec93771a8c64b401f942e007a4d7ca03135d26b64fd89ac9357287c4d549a9941626a24d3ca1b134d269651189a4932f27dc4cb497b93de25ea4bcca1312f125ae507896a92cb27cc4b2496193fe25824aeca0712b926ce3df8d9693630f74632409193d602424adc9eb12b5248e4f48922807b00ac01e403393c600ca024c02b0091011e04a8035008d02464f28090802f005c0484015802a0242009c0130121007e529801e935f28fc00f49ad946e007a4d5ca5b003d26a6523801e934f295c00f49a594be007a4cbca33003d25ee515801e92f3293c00f496b9496007a4b2ca2f003d258651d801e92bb290c00f495b944e007a491ca25003d021e043801e810b021400f40438086007a020c041003d00f601e801e806700cc00f40898112007a01fc03f003d015e49180568017248c005407d92d601f2435c96b10d5255e4b589569113265c444486d932e21b2433c99710cd23ae4cb88ea9103265c4404865936621924a9c9b312a523164d988c4915b26cc45648a79366229a43fc9b310fd18f64e2863c929b27144b24939938a24e246ec9c511b922964e288a491b7270c46d48c993862322450c9bb114124f64e589a883a3272c0e840b5939602d2492c9cb12b9242e4e5890a913f275c44f489793ae225a488c9d712b52256492889491df2494488488d92f2) (ReplayFast.packedGroup 6 0x3e04437892d12863d8c32881f305fe058c30b850d1c561bac6cd4f63966a3d8c23080cb05fe079c7964f858b420d0c1e68aef079e0f441b08f851f0d3dfe2978b571efe2cd27c3c117151a29545478a1b143216fc2e1806b04c62e1c7c08b6a9f0b12ac02a8343079a2bbc1a0811711ea2a3452a8a8f14360f3c1e883c70ae60b2c1b085c300d63e044448f79117a0bfc0d881f30c2e12e47c24f8190161ca45a187051f013de64448f79115200140694f8586860ccc59a8f6301960bfc11d82391f0a185c3b581ab16860b0c2124f85951a29545478a1b1432140c7388b4319561b1416187969f070f3457781170a5e2a3452a8a19079e0f44165839706c235f46ed87eb0b4216b43748b57166a07cc37b86eb170e21b45b48b4316d622a446d8f8113b6276447a890b05fe034c00280a91c853e064058ca70e422cf43df86bf0c8e1e3c34c86e105420b0c11282609eff07cc78882fe9b7b07bc17f48b18a5e2a3c50d8b351eee19045a780e101ae150437089a708c6095403541178bbe2c42011c3cd0a0a008c5fd8a6c8047141408b80228cf328d4524861586a609ae3dc8a24822f0e5c16588f505f6032c1e6852f0a8e2fec2308e1e804715cc48689cd13b636f46be88f711e223e43078615189e22c433c8565004628f41354023804a008c645811684d7202c1e6857304d6329c39487d18fa23dfa33cc3cd0cf20f347b5880b0ae609ac653872917f63dfe5768b8315d53df60f4824a84d70f3c1e8888916d622dc1354f6b946a3b04514467993da3b044fc426b9afa16b41cb87eb1bb60f441658b8703de099c37b826b06de04ec0598005000e227c31e86790cfa08fa6dec9cd05962ff47b545058a0a2a345bcc56314e914161cb82cb1b7a273447a82fb019629cc0f48a371dd627444bb89c7182e242463683cf07a215cc7b187c70ac6141435a80530b5e058c0ae836f147a3df430b8c7b16f13df62f088629ec72cd42978e8b88c2151a282c563147a0e5c4e688f514e607a416582fb1dd62ff44e88977138e305c48483cf07a214142d68f628a0b15a41e783d10a0a2e1c45d8b6b0362178463d86168a0b15a41e783d105960e5c7bd8f790a0a185c7978e8a9ef70f3c1e882cb072e17847bccf2f16d536f616583971afa16847ba8dbd11ea0bec0658f778a5e15127bac397151a3c8c2978b5715013d8e7b28f629b7b36f47b9c10b186d3dae4868d7d0b5a376c1e783d105960e5c5398eeb1eca07a47b1c88b1ec60dba6decf6b1ee236f42b18a189ee3158c52a4dbd93b61fbc39085df1afa16b42d083970fd6376c1e783cd07a20d842b1852f15de2d5c59a8e2503e628dc37b88f7170e313c43e88e916d6011c15e8ca7048e08f459e86a1041a1efc6de4f6f94e63bac7b6c1e917013dae6be85a1072e2c442978f231ed32d5c5854f6788b615027b2c2cb1dd60bec43680a9116e04ea6c3c5f116111af616583970e561cbc14a8b29164e0dac32386bd121a23bc47a89d314e628dc3f581e71b0e2c927b1c8e3049530067758267180223c27b0cbfb1539390e125836e980b0d846028e4314d6365456e4e478b821fec3ff852f1c8e364a7afc5df159d3d7656c872315ad3d6e3ff87fd0e3a2e627acc6370c6a2182721cc051c863d645964f518c823d427acca7f14163aaa7abc2b508493d562ef8d789d871c8c10b8ec310193d4e0ed8260915f0f444574f518e0e19ba7a7c89f12fa19627a6cbb50cb13d2e04a8099048d0a6612486e0851f0a3c14c823e9d370c746eb8e9b01f13d261c887fe9e8f191c3704f4586ba0d4c54e4f438d8e1f3a7a0c6410ce53cfe3838a0e9e7b2fec4fd4f3b8ec61d8415b8e709e73177c55c4f378c9e09543704ebd99762ad2721cc0506c2390c3f08a971b2a2d32721cc051c863af47654f358336108a799c01700260102798c2fb02ba0db2776c6710cda074c7764f2f916a2374125836f015204ea795c63f0dfe3caa796c6410e1619ca795c6b70cdd3ca66468b129e4f1bb428487609dff07cc3198d550e5e3bfa792c1b10c2d3af675e8ecf06863aca767cebd0b821ffc1c887fb1d663c8c383852f0b822dfc7674f2383e61acc790c87714e53c7e0bd85449e3b25fc78dc1f30cb93c6678b89da9c8f0efc6128bcb09a2167472385489d7b17042978b7f1d793c5e47a8f1585f63c4606585449c8730147218b4d1e223c4e2ef8b129e232b1c4b4cbfb15e2352c7748b3e8b67015c4b485b29c870d847218a971b293c3614a88909b271ffc6c987fa9d573a7c2e285c71d55390e16583611b2a17043ff839114ee390c67b8bf1025a3234786836c9b2b17043ff87fb050a14bc5bf8d951e1e05ec0358bcb0b3a391e05c8e469e1f14bc2e085449e1b23bc4f04f0b8d721b0c593872316513c2638386729e0f0d0c775c2cb1dd5320e60e82fc895b10dc31b8861001622ec49d81b10c2e12b46414f058f9e1f4c5fd835d154e2a7435c8ee915513c0e45c81b09e0314b44324eff8cb62dac25e8b86932b07cc3198ef48df71bec02b89949dfb2a145268b889df70af41234ef983e63bd277bc5a10b013bd64bf88f30cb6226c17e4ef38a5624f2778c21504222db2470c8e10f8d3bbe338866d1ddb0a0c1024eeb872607bc17c4eb7848e09140e2821e9d5f14b4295813516d93a5e450857b0afe18e425684d90262)))) (q (q (ReplayFast.packedGroup 6 0x3b0455148af8fa20cd41a18341180a008c7c883cf07a20b2c1b08e39163e39ec50c8a55151a35f44e689c718b2244460b880b16221494450857b0afe138c21b813716d6224c457886112663a742b047d1804630141b08e390fa22af455d8f0d079a2ad473a8f808fa3008c1658c05072e0d8471c87d1162e3eac7d988f1184e242460b89d306da203c2ba8d7c9f673eac7d6839706c238e45398eeb146e079c0f48b251f6a2c5c53e8a09148a0b2c1cb83611c72275c6be86e9097e16ac4438e811612203c29289db13b22284485863106da19bc09b86b910ca18e45934fad962e0b2c1cb83611c722cac7918b251f6a35f47d988f112123eb27dac9c7182e3a044074fb3872e0b2c17d80cb14e6079c1b089d71afa1ba42d08faf0f8e1a847d8c5450f5a19ba7d7c9b7136a242c7d6cc1706da15d44074fab86c238e41e68ae717f63e1e1cb836116563c8c5928f87184e274c4e089d70f8e1ba435086ad164e3ea631f8c9c9f0f0e5c5958f23164a29cc0f38f87139a31b43e386a10d5a2c9c7c7c46119cd3e1e1cb8eeb16563c8c58b83cf07a229f45048a4506c2275c6be84bf0b562e1c4458b6b132617ac37c86b50e5223827c2c90b1f351f460118361180a38e43e88f311e1a28145208a791f462c7c7c388f1184e305c4e98f85101d3e1e7868a791482281479882cb072e0d845398eeb03d23ea45518f87101e276461e890b13ae35f41b6836b097e3e3a7d4cf0d1f52271c60b8c8d160d3ea678c8a438f5233323e8c3cd14861f4461389d31afa16947d447d194860f3c1e683d105960e5c5fe8a731dd60bec51b81e91f5616942ee8d7d139a271c4e88911182e25dc7d68f89019a159408886790c2e026c63d8e7116d61f44430852b1d2d3eb60658a3717f63c1470f87a91d153eae1e68fa997f62b92521c3cd078e0b2c1cb8fa50b4a35f44e689c711ea31b44888c1714e60bec51b81e701963e9c59a8f7315de17744058721155a0d4474587ad0a461ea43d885330a6215ec521848d0dcd3e9e3e385630d423e9c3d68b5d1ced3e9e7458b0a9f4b2c7c7d1c563160d3e86350866e9e1b16942ee8d7d194a203a011c02315923c347cfc33506860d045798b4b1d822ac2057c189015e04ea78ac2fb019635f42d085449e1b008c2978ac9059630141cb8f15139a23d417d8a371e1a2ce278acac90a5e39a45a583971afa3c5447b8bb50b4215042258b571a962ce46858b409f3b18cc353865a9e2b168478a4f9583163d92734c2cb072e3c8c59c8f95072e3c8c7348b389e2b0b2c78a4f9b81520dbc7ccc2930495008e2b98361180a38e40118abd0a5e3e6435e833506860d04448cf9b15cd1af653e8a09148a0b2c1cb8ebd165630044e689c711ea242460b82fb06da20344078c6702ba02a435e818d1121300616583971afa1fac25f8c011f2e05840b4836d05f623d44864f99879a2b9c7cc834306823e6e5958ec115493e661e68ae71d7a2fec5954f978b6221b44b34ebd85960e5c7918b251d7a3e564e688f505f63c360658e8a9d7b0e5c7918b251cd335f4434c5a116ad008e2b982cb180a0e5c1b08e39004621a478683331e72203c4ed89d911ea30f44858d7d06da0dac2d0812d049239cc5628e6915320cdc75e4e698a5e1f4c2a285410f4e1eac3db87b91cd2032c06b8cf70b3a25947cb82fe9f1b00544b24f0d93e2299416583971e623c3440789db13b223d461e890b14e60bec6be836d06d609940e380a90b5a222c43688e3116e3e3409d4f0d9e6228b453282cb072e178c2f08f8b139a271c47a8909182e0bec1b6836b101a02a4786486985960e5c1b08e3910d20ccc19a834306823e4440789db13b223d4485836d06d630f4124812d0a5e0b2c1cb83611c7235f46ed87eb0b4216b41338f950fa62fec2a285410f4e1eac3db8e69153a032c06b8cf70b3a0bfc4d68f9789ee079c30481e5011608ba7cac52f14322a3444388a716ae2cd40f982ff0152034a7c9c015134d3e462ef8ee7022d21a6297857305960e5c79888691e330b2c1cb8d7d0b423e2c78c880e9f1f222c7c74c3586322ff461a89f89e630b2c1cb8f309f1f3d944718f8c9eeb15cc16583971eea21a64e689c711ea242460b8a731dd60bec1b6836b101a203c0f480a9052a178c4344f758ae60b2c1cb8d7d0fd616842d68c011eea3e2c40789db13b223d44858bfd14e60db41b58b6903d23d9446d8f8d80ee092a7c5c60f1af93cc66ed89cd138e23d44848f309f13376c64c8dd09f0f17842f182cb072e3e144e689c711ea242460b82fb06da0dac40680cd1e193e162f085e305960e5c6be87eb0b5a30045c3888b16d6264c7c2880d13b6276447a890b1eca0db27c2c2cb072e0a54395836b0df2243447a8a3698030b2c6004eb99d72034a011c3cd00462ad47398f8197f62b12119c1c704ca092a011c3cd06c2301471c802306660d047c08f6b0fa62fec3eb87b715d62b8c11985df138e305c364880b0e462bb2119c6a10bbe0f3453689f90a5e0f3c1e882cb072e35f46ed85a10b5a15140658f851016276c47a8d3b05fe07bc1198b870d1211a45b54f858e463e0e3648aec9f0330141b08e3900460d041a183cf079a0f4416583971432286c5478a55151a2bbc08b8f83139a273c4e389d11a6e23d46c68909182e25dc7bf85a10b7e170c7c2806b00a6) (q (ReplayFast.packedGroup 6 0x1bf60ab85a313b230f46be85a50df9168e2d18e74917b323455c48b9987e35f22d1c1570b46177437ecfa30a0b1f842828f310fc214147ba45a3872e3c8c3f082cb101e14147d285a51afa273447a8c6d17ca0bec0f380cb1f4d055e01188bd13b631b40ab8b2d157a2cac1a187c70d6a213c59444ad8ce6279437242138a6e0b9c3d941579f7222f44ee8d8d13b623d4165802312c639145628b4914362a3c58f8f7302ae2cf44278b4304261aac3918263072607bc15c8b8f05fe1d8c06586ef18122cd2109ca8d14aa28645a489dd1b1a2764492890b0fc22d0c3558723095a24f42d382130c6618ec31c85a10b462cd45b4888b1f0221744c986fd072204dc79d83d106d912b62928b108427277c4bb89d9124a276c3f0893d0b4e15fc74b863b0c7204dc09a8f030c2d055e011884f1ee62b140118b4316222ab458f8a551432277c4bb89d9124a1f841658525127a18c42d38213066a2bbc3df81571fa216842bf84ad0af5084e3f089d9124a2c7c29285a7155a0b2c49e8a8d14aa28644ed88f51dd6262c299853102ae269c57781c30425169e2d38e5882af14cc29889a703862c7c29286771432276449289db18b20d841a881571cee1684074857f0af6158409b84371d1d084e29289df12ee276449289db1a7e27743f083cd06360c74109855701e603d47388c6b0b4615ec7928437117131ae5c38b6916d62174394849309d5055e2998531134e1ec43d48a8f14360d446b182251aee0ca4401840f02ae1c324c5c7e113b20b2c49e863114aa28644ef8977124a276c47a898b0b4215fc2bd8131095b04dc09a84ad166a1aec2308c6a9cef1efc3d885330a623f4c1964e459d9239cc45e89db18da008c1a187c70ac63eda4b1cecb0a5e22f44ed88f50596008c2e08963158a391457783351315391601188bd12c62b144278b431ee62ab42e0852f13b634dc7228b3d0d5634a62a08b57089634a459a498b8a8a2d5c065898b16693916547852f0b822dfc7b487bf16fe15147e880d71c8916ce25f85b2980b0f345d949639ce6276c63685690a5e17045bf82cb06863c5c3e383910d661ad42a285411006301407084611ad631d459948bd917a2cb459589631d022cb455e85c10a5e0d0c5ab8fb51ced3da62e0852f0b2e3f2424f86cd1f752f1e1728bc692c72cac55e8343141629f45048a450fc2008c1b08e41101e202c57383d1079e1c844278b290d6a1ca439187c71f22224c59389b7136a24cc4798925128a3c1c7b98fbf162e2c2429289631dc63966098857e92c7149445282cb170e3f3c17d8367096315fc2588584917b1f84165802306c23ee4720880f10160f1c1e883cf0e423da45a48a1914362a3c52a8a8d1cb2213c5a187290e463e4459e86470f7e3dcc55683511f7e2c7c588852512c622f41318b8f1fa21ec4299853106523f4e11289a69fa31ecc2a082e705ca114c4d34fcf81a6001c0538fcd88da15827e5c2cb11e6249417f80d3000e04dc7e2c4950b0922f62928889117a224c49988ad1f8a2e1c4b989710b46316445089250af615fc21b813708da03dc2b04963859605642d3839502621c342bf86e112c60924477836e9f7f1efc323852f0b823f243d982e705ca3efc5274fc98f7e191c29785c10f66165c17382e5094e293a7b4cec91ed239ca7dfce53094e18247d5c1a10b393da67df8fab1ed2180a792ce711e493da61a186b50f8e26dc47982cb0a5e17042b1854501960bf40f98f689f573eac01141b18362222445e4fc785ca3f0632787b29f7f3ee40118fbf0ad23eac1a18fc10d6a1f1c4db89bf11e624944bb8f0716f22ffc3f0880b0e461ca4390880f079e0f447c88889117a158c53b8b0d160e280c3238fc502b2169c098870d0b02123436f4fc59ce22e1c0d885a30c2d3f0e0b780b901cd3efe1a182cb06c23efc7d54fc19ee228f27d5c5631f553efe35a87c7136e23cc7d94fb98bbe3ee45884fbd82de15227ddcc2510053ee62ef8b130bbe008c55c83431f6a1f1c7dbc6b51f553ed62ec82cb06c226dc4798e811f6714bc2e08b7f0a8a33dc065816f0172053c17d807f07221c344014fab909e2c3a771c2cb1dc53df67be836e9f031c1c4014ee3872a373a743c24b0396090a67fc2cb072a33fa14cc29906dd3016557884f1555008e0118c0506c238e456f8ad315663a1c77189db13b234fc7c04f9f87321fac133836a9da71cac7694f9187a20f3c5b54f819f0215945674f8195363b04666835d15962b3c3db87d705a20f3456b82170646154449e86c70c662b52771c023180a0d8471c8adf1d0e2b4c7af8e4117f62b2a76bc6f713953a761688ee29d0f008c52f4b7d8d5a085c5be87c6997727344e389110afe15ec09b836909c63a1c450489194d6004c00b8015132d07860f087b28fa339fc5654023980a008c3e88890892312442bd4a438f8e1a843568f8f168122465648f9f159239946be89cd11ea2cbc165839705f628dc0658b391dae2d2c4488ab1115f159458a489194863a2a3e8c02306c2301471c87d10666224455e8abb1e1a0f3455a8e7519762b12448c7d10046301419a8343068222bc44883611c723c3474e8b1e915f1f441a08343066a22443e88341066a0ccc01182cb06c2301471c88af1d3a16946be89cd17f63b9c3e987d70a4a1edc4508aeb0d8e18cc5744e9d95ca) (ReplayFast.packedGroup 6 0x276c4ec88f5187a0bec5f28d7d13ae383c06581e70b421ba47d849638fc239045728ae90c8216946be89cd11ea2f940f38b5c84771f8416583411f122c742d28f0d1afa0f344e38aed182e1ee41a988bb1015058e0ab802310aa01641cb87e10a5e258c0b189db13b2277447a8c3d121636346be8ddb0fd616842d68cff0dd634d411d861396ae292211dc7e1072e1fac37986e91afa16b42d08ddb0a5e0b2c4c58f1906d6151406582ff047608e471387230c25389e29785a10a8a032c17f81e9004e379c309c6130ed1379e12487210e56092c471888b1e8e2a124c5c7e1072e1fac3798d7d0b42376c1e783cd07a214bc1cb82cb0a8a032c17d82ff004e08e46de823b0ed21ca4391898a9b7b026c7384d358fc20ccc7a283cd1e3133fe1658a151512151406581ab05fe31ae44581f3169f264c37c416390aa1f84720880b1e8a2d3c5288a350e461ee44a48a4c82b70144165816302b63df417f4c3f8b4216b42a28a01019606ac5c34c0d8f6e1ee45754b4f8fc239047a28855132a15cc407880b0e521c8c029498b8ae6014e1e783d1072e1f8416589b915d6284454287b91f22223c51289291bce2cc40f986eb131627344e38d3711ea24246cd865905fe015402986371e5d26564ca8b0e94a71e7c32d49958fc2390457687b90faa1a845448a15101e0f3c1e882cb1292289459d8b33194e07cc3198f91111e24a44c589cd1a6e22846aa865b0a4e1bd4227498b872e35f46ed87eb0b5a1bdc5b449638a5e01641cb82cb0682258c4ed89d911ea30f478a496382ae016401188550aca1f847208ae30fc2202c1a0880f05963e243dc835311772524512896314a222ea4b1ca5b0e462cc245dc3970fc20b2c50a8a8916762ccc65389c51f221bd437b8b8680b30164011815710962b1a2d9c35d1371141679982e702020caa236c3350639044621a846c80b322ec4ee8d8d13b634ec69b89d902ae0164088802316421414557835d10aa2d142ee87e10596258c4dc8b3f1dd21aac57887b9144a2cdc0f9863311421c8c63585b292c72c843f083cd15e21ee44a48a2516262cfc4b18b369177055c02c811100462c842828aaf06ba21545a285dd0fc23904529880a8a0b262c4ed89d91a7e0d043f082cb0a0a0f3461f450595e214143dc8de7129228945a78b3f166e148c45d498b90aa2d142ee87e11c82202c57885051315258e29288bb8c6622822d9c5231de901660ab82cb0046016408885b313b627644ee8d371a7e34ec6c68855181a2abc1ae88bb15e20cd418d821713722cfa45dcb450fc20b2c3dc8de71e2626544b188bb18d7287452c8949144a2cfc59b86331a6a3c9c648893d0cb610ac11b8211089e1da44938507125e2174294846a92c71ee44b18b44932b1ee46f3852f05962652606c52f05960d046068af1187f0c740788b12981b1ee41a98de7169f0d044cac949144a2cfc4ca8b368b671f84794411182ae212c011405982ae008c1e883cd079e01644ed89dd13be34dc47a8d8d12ee0444199884b15e221543dc8b451bce2d3c78988bb066614bc16585b3072a0bfc0658547089625245128b3f181a2cda45dc33319fd16ce1998c3f143a2a4452c85b3117530fe15c87630dde31aa45dc341143a2a4452c83331e4a22ec5c38f2718d516ce29785730b4216cc2a280cb03570b2c1c98dbc8223008c0ab805913be25dc4ee8d8d13b2242c4ed88f5079a212c57888550a0a1ee45a28de71e260f3457887b9152229641e783d1078e15cc3f08111169e30fc0d5839514e633fe0f98c6b944a2cda0d5ceeb05962ff47388f250ed2185c45d82b5035610741c882fb14e607a47974c3f9dd60b2c5fe8ee30b6716cc79d41119522296477582cb17fa0f3c1e883c719fe39c45a787691e760ad42d986170356044420e839105f52d3e1e68a5395e2262e3dc89638e46252459f4059879a1f841b080590bbe212c58940598a5e202c39089630b7e01642e185c1143e2bc403588550f722d143918b3f0c8e1ecc4f582e705ca129c4d5496390161c84297885510962d1457887230f722cfc32387b305ce0b944d586fd969e129c52985a39f56165a282c35310962bc20abc5a302ae008c3f28a8d14aa2864595885b0fc20b2c08b8505163e39ec7868d7d07a20f3c4e38c171622202c292889f197618c459a84610d8a195637f866c8a0b168c0ab8ac50a0a276461e8d7d0b420e5c4ed88f505963dfa282c5730b462b140ab80230fca14145958341022e0ccc5468a5510b61d5c1cb87e10596203c1e883cf0caa35f44e689c713a223d448489771efe16fc2e18e2704c63d8c0f982ff0dfa223c7bc893f00a6058c28686168dfb0b0c4058721101e0f1c5478a1b18f6329c30b8b3d0356191c6f1841d04ee1b8232ac5a3158a055c28283351656045c3f0880f15de0e5c16585a10b5a16bc32a89cd11ea3dfa32ac52f16ae2cd45468a5514321f843f586f7170e3e446538b3d0f7e191c7e84505951a295450c8b2b158a0e5c3f082cb0a0a2c7c73d85dd1e1a35f44e689c711ea244460b8be505f628dc40581e901962cd47458523113e15ec2bf843709c604dc4308f908b47055c2d18abd068619543f08f871f5919561a1852f1d79168e2d183431ce5168e0ab83970fc2168c4ed89d911ea31b461e8be50f8e1fac0f386550d421ba437e8dbf157d))) (q (q (ReplayFast.packedGroup 6 0x85c6a486890d0a39fc191843506762b3c07a80f308d221ac43088c710fa2dac0fd8047056e0902535c2d113720ccc1ae831d14d62a6a69acd8f0a0a1f8440789db1a7e1f444ee8d8d1a7634dc3dc835313722b5c69a8d4999221bac6a48bde9b1f1f84282880f13b634fc3558ad70f6e363c199835d06a62a6c56582d1063a29ae0788ace8fa31c843918ad70c8e1edc3608699041a26e419983530fa114163f08a69146227d41e383d1079a2b2c3dc83531b1e141440589d913ba30f46c6846d14d616bc79d86eb1a6929ae5128c648a0b1ee453589f70e421c8c56b86470d821a6434b8225044e11c423985050081363e3588d35944a2b5267fc6fd00462b74425896299ab363c4064c99842e39fa61fc63b04221a1252bc929170e07c46cd49638dfa297a4a4c6bb1f511bf6011836102ae2b2437e8e39072e258c5a58a5706660cd457988550f722d1c61f8b390dd61fac4e68d371aaa25245a04c3f9592258c5a58a57066a2bcc3dc83331449295e56489631696295c59c8a5b10aa2d1a52bca57184e274c6be85a11cca2f9e2978b5694af2b244b18b4b17ca079c1cb82cb05f6032c4eb4a4392ee185a4ebc6c708c233543384963872e0d0c7918b3912c635f44e688f518da2f940f38a4292c70d0c732852f1cd11bf60ab8023169a212c37e489b8b82150237ec1571db503e605380f88d7b0a3412241ab8a5e17045ab41578046055c42a80510046055c4258b2d157a2ca437e839714fa282452287e10596275c2ec80530d7a0ccc1a08335154a2b9c44d87b90faa08ec7408b090be2258c4e689c71a6e23d44848c1706da0dac406872b1e162dac59288dd03e61bac0d58f590cb1258e1cb83611afa1fac2d089630a8a0f9c06b80e1029e33da35ec9d700a61f8435e85731d01275e1cb8a7d141229143f082cb101e276c4ec88f5187a242c6be87eb1f3e0db41b586e90de21bac0b08f97110e222c02b8b2516d204dc2bb88a711c624ec32088a1039e092c42e807b0c722c9c35c866f03ce2f941a08fca92ab142c3b3489b8bde2c220adc88b11c60e5c165815a8dfb008c0ab805110960f3457383530f722ca45968397157a0b2c37e805312aa35f44e68d3711ea08ec5128b2503e61bac78d889b05fd2656378876092ab014c40483cd15ce1ee41e383970fc20b2c1b085a112aa2a9411d85451d02032c4b187eb1b46273447a82fb04720bfa4b1c6eb11762c924aac3cd15ce1ee41a08a5b12a91bf60ab802300a2212c1e68ae706a61ee45948b2d072e1f8437e89d9187a1fac3758955944a2c9245dc6410a5e15142a087b301ae0b9470a46fd879a2b9c3dc87e110161c8c4a48b2680b3319c40681e9031a0a54431405180a201640ab80230dfa22ec42a8ac2917b130c2ce48bb8fc23c3445e8abb0a5e27c453283970596276c4ec88f5187a242c6be8ddb0fd60db41b58f9f0b4216b437486eb025a0924443886d157e231445b86410dc233dc2ce84f9117604ec00280a903f20bfa45dc1830c111bf602881570046215402c8f3915860f3455a83530f720e5c3f086fd1afa271c60b880b0e4626e456046fd95860f3455a83cf07a20f1c51689f114ca1f943f083610b4216b42d785a5157614bc30789d913ba30f46c687eb0de61bac7638dbd11162afc39488ed0c820aec3d9876905ce0b9470a86a11ddd183e2978ac313e6202c39087231582191c3d982e705ca1bf452b456f8d8e19ba0d8cc991af9058e64c82fa82b72f947ca8f7c80a714bc740405182ae016401180531d0221540d8816302b6177c2f085e30bba0e5c3f082cb14ea28f43078d7d139a271c47a8909182e0db41b5880d0e5601f444488e3116e06ac09d805102ba092c0f482fe8357001405481ab0495058e2ef852f06c20f1c1e68f45161e28f40b18d7d139a34dc2b786e90dd619e62978ae316161ee432087b305ce0b944d78e15147e2e122b7c5df15c61ee44dc8a25161a3554585446d85721bcc3b1426b804a009c17f423b8d421aac60687d482c7177c50086110b5e16b453a88090bc23e447638163187d06c62f185dd10aa0e5c3f082cb06823e240ad81b11f1627344e388f512120bec5f28eeb06da0dac06681e9027622dc5f38c17101a1cac12541b18682296c3f082cb1f120e5c1e6860f1afa27344e388f512120bec5f28eeb03d219e42ef85dd0fc229d47bd416385721bcc47b8d8d0ecd056e2ef8b0e80a701641cb81570fc20b2c011836102c608ec45d896300a6276c4ec8d3f187a242c6be8ddb13ae383c2d685a50de6281453c8b691166056c1b680af04d611b4572415b8b4a0f341358ae480a701640b18053007600dc52085a5147a35f429289cd18b21582029c8bb0fc2202c3918729101e0f3c1e88e4102ae01640b180230476258c1cb87c3059626544e689c713a223d4484891112ee33fc0298d3511123e444aa88dd127215bc0ad81b08adf185c284856f0a4a22842bd8437092934d604d80970c2d33fe2d28052932b1f841b08d7d1bb6275c2d685a50de6281453c8ec692c71f847a2835d079a3c3455148bb8046055c02c8163047621545288aab163a0d742d28d7d138e305c4ca423b90aa0d0411d8a5b12c622ec4ec8c3d1afa159470d48bb86821f841658f89101e39044058723181a22ea4c5c5a51af9258e1cb87e105960d843e6835312c6) (ReplayFast.packedGroup 6 0x18f41a18341155a2a3452a8a19072e1f841b0895311e2309c60b89d3101635f43f587d10e421ca42d086e90dd635644588b1e92a718f41a18341151a295450c83970fc20b2c3068d23163e14944a989db13b2228461e890b0c6235f43f587d10b5216ac37486eb16d221b459a88db11523a3c17f80d3000a3e6a747c1e71b9b11843394953879e0f443f0880b0e52224c4a985709ab316a42d58ec69a470d0c50380cb05fe07cc487ccff166918f614c863c9133271c488857a85330e5c3f082cb06c223c46138909182e274c4e0880f101635f43f587d114761c8439486e90de2286452a8a8d1c4a19047638161053118f61cb87e105960d845fe82fb0196281c31e880f13b627646368c3d121628ec6be87eb06d60db452a8a8d1c4a2c7c2d08ee30b521ba412481370aee15142a58f6f11421eb429884630c721b943708b3d0e9212a231ec2cb072e0bec06583610c7a276c4ec8c6d187a28ec6be8e250b42302231ec3cf079a2f940f48eeb05960e5c17d8a5b0fc2202c39187291ab22264292863d1196087c4878f91007600dc52a85611a4628ea487c09501322a34486c6b51476302c122463d914a237412588b906de243448788a111ca18f421b8584917304dc09880d291332f940f48eeb05960e5c17d8b1f113228ec77188b89ab31f844058729079e0f445f281e91dd60b2c1cb82fb17fa374406688990a4a35644e689c718da244451d8a55151a224c76388650b5212426acc2cb1ba21ca439183971dd62ff452d87e11afa1fac2d486e91ab229245408ec69ab33bac1e783d105962ff44a48efc91330f3c1e887e1163e290453c8a3b1f2226dc4858f2e8dfb2d0c1a183971e462ccc37e83430fc223c46138c1713a627044058d7d0f8e1c842d086ad1c2a2cea37ec343072e3c8c59982cb17ca0bec0f380cb08c2152c2a385a10f5a35f433889cd0d4237321dfc0230dfa0efc44c8ac699c306fc31449699092172c2a585450c5e1ea423e87ce9133212474743bf8dfa008c1df89688ab7179c58743bf877e2d1458985e7164217bc2f8885711322cdc50e8a9114b21f841658bfb15e20f3419a8ce111e22dec60b831d1cd2156a670c1f305960bf40658a078a5e16dc2a248998fc22fec5fa8af1167e0f3419a8ec2877f356442b8bfb19c20cd442b8bfb0f860efc5038857046a280c73945f3913217ca670c23513f639ca503c2350bb20b2c2f38ce1079a30d476589db11ea3a5c50381f3072229ca765c3cd0bce17bc2f887e1059639a474b81f30d62281c1c88a7311ee23c46278b7b1e963a1c18e855b96d6156c0798f59113d281e73987ff0b76281a74bca0f1ce5338611a89fb15ca16ec67087ff0c4a13346124bf58f6e2fd26acc8571d2d25a637e80231ab2215c3f089689d7b3cf47394d5990ae352c11a8bfb1ce61f845098ee913f50efe42b82350d8e1f3c3d38d59077d3a5e5458a171ce51bf637e8ac700462144747c9f314ce39ce74f85d11ce53a2e5da889c9d0f00d401c8a491cef07cc1214e71813602643b44e698fc20f3c624c72b10191c6e38d8c489b1f3d2c0f98a809a6b06fc1a8842094f70efc4e1c6411ce108d611a8e6892c700b401885cb0a9508d604f80a3046a18ba37ec6fd0046258c2ec8d8f1386286c5478e771691270e3f0802306861ad451d89b7137a26d4479890b189e305c69a802314f6270a73bccef1ce73a7c6f083bd1afd39c601780311e1139a604f80a30c59270e1a189c31e460e4472cc5cb0ffd270e76885d919de280c53b89c294f717642f38a7a9c8f223c43dc87b008d29ee1a18a3b136e23cc16583610b963ecc3128a0714f6146461287fe9b1f2d146c78b0e9c8b21f44748e27808e091e123824305160af26c7ca1715160d842f38e471639258e37e87e10046363c7138a5915222d244b183430d6a26f44da8c4f182e203c720880b078e0f441e78af10e461ca4449887f119a07ec5578047037e0d447ab8eb69c4f008c7138eb299ab01ec2858cd49c4f1f841a18e26877f2fcc1df89c29c4f28ec4da8c1710161c843918e1b8b963ac470a8ed11e923c8a70ac46116ae18fc35d8ce71dde1ea40e986989b1f3b745a246fd8046363c37e405986da01641b54e0f9e462ccc58785e719fe2c726d1c567161d363e3f0885116922d144b186b5136e26f44da88f31216313c60b8d359a6a319c406872b03f62c4c7838343152229642ec87e1059617c42f3889316d62c8443f88dd008e16dc67f8cf7166e04b40f98e8706e134d66c681fb16260f345788aaf06a206fc40483c70d6a0d0c2ec85e7164216dc67f8627166e140c791876907220ad420e4cff8b6e2f9a37ec7e10dfa33fc40746fd8dfa33fe4ed8c6d10a2258e5a48b45068628ea37ec7e110161c841e783cd07a20f1c165885114b22a445a48b4515e20d0c35a87230e521f1c59f8893136e26f432387bf10fe23344798c4f03f62abc02381bf06a23adc15a841d07223c8c17d8b3701961aec09286990d2e03f41128471135507ee2b38b128047008c4b188550dfa2b7c5698f5f03f5335639582b719a929ae3e8886b16d216b437887e890d716bc1cd87ec83f71bf456f8ab315a633fc4b181fb15b11f461cc85058de61faa0fdc7e114d228c44fa8505101e276c4ee8d3711aa34fc69d8d8d0fa2363c2368d3515960b445358ad7187e)) (q (ReplayFast.packedGroup 6 0x2aea11dc5a1079a2ad41e38a2d13e229941b087230e522b046ac87bf11762aea039c397059601cc0adc9cd11ea31b417c87c716c22d7c0f386a115823e3c55f4073945a27c453283970fc20b2c6be87eb0fa21ba43758abf0c8201cc40589db11ea31b417c87c703ce3e82039c6f10e521d6476387c717823b8a02cc3bf00460a64039805902b608ec1a083350fc2153421a826b09d629822a6c9ed019e27e221ac5710fc218342ad89d9101a153421a455b872e1f841658c3d121635f43f587d10aea0db437881611f2d153639184eb981a124211dc54d09d608ea2a6c7c30596322461a44eb94b61f84540826b150a215c5fa426b8d561c8c6fc8e7084770e5c3f082cb0c1a08ec13589cd138e23d469f8909182e2f94775836b06da39a40f4818d0496238c03e8037063a22c2135c7e11802179c51e857484771f842f58c67194a30020adc05900e6056c1e68341066620242ec8397059610d411d826b139a273c47a8d8d0a9a179c2758a070b6e032c17f82390ed2140c42b862484d717646be85a110ae33820adc073079e0f341e880590f860e5c165860d14b622c40ad826b139a23d417d80cb140e13ac2f585e7111e25442b5454d90ae3b9a275cc8915c909ae1e6815b1162254c1e783970fc20b2c3068d7d0fd61f4437486f1022616ac771816111e224241b7826b0bde3e4446e824b039e153444f449190ae333221ac8571ec109ae1e683c706c22c1c57183530cf1044e7cb85eb1d8d0166039890f11de0162067c8571d8101665448a51072e1f84165860d019e27344e388f51212305c5f28eeb00b1033e5448a150fc2156c6004073872e1f8416586f9019e203c4ed89d913ba23d461e890b1b1a09ac6be87eb0fa20dac1b686f10dd605840898073066a22c40b0811316d234ec3f082cb0c1a12447cb86ab0e4630fc27541138fc201b4037807102b62a0442b8ee917ea3bf2039c8f505960e5c17d80a917ca07a40b0826b1a7e1f84306888b170e238c4a0824b00ee01cc03d872b056e0a447b28f6f1cfe15dc4508639181a30ec350850b0ed1033e37c84350fc2271c60b880b0e521c8c4e78d8d02260d041e783cd07a20e5c24886b10dd615c4067809b01321daa067c9cd1a6e1ac40f986590c6a1e7c78d88f505960bfc13589c7122224245b580cf114a24e465d88b909763f122b8c8571ed5033e69b86b103e6196431a8f1b11ea0b2c17f826b16d624a47ac80cf1ef20154227443582260ccc1e783cd072e1f841658d7d0fd61f4437886eb1162254c0ad84350b5635644458b690e52238c405823b0922276c4ec8d3b121630fc125836f09d704dc2bb885d092718e44504435879a1f841cb87eb0dd61bc43e88d7d02260f3c1e8815b12a622c419987e1059618347cb816902c208ec24887231016276c4ec88f51a76242c17f8c3f06de10d44314491981a0d043f088571e0910d60f483410f861f84165860d0e52202c4ec890b06de092c47189570ae1044e1e783cd07a20e5c3f082cb1162254c0ad8113139a271c47a89091222305c5f282fb1dd6202c0f4872916d62374125836f02ba02a45c38f2f10c216a4757849082b7322453641138fc20e5c3f586f11afa1f441e6895311620f3c165875b1d8e21b4443888b0e5222a446688e31016276c4ec89dd11aa23d44858be505f6056c0f48f8510ca034c2958493114210d431c84eb043e1d743af81130489254e64489f89163322451a475b879e0f341e887e105963b8c0b088f711e2313c4848c1706de202c39187290eb61d644a9824b11c6237c458807c92a707a40e5823e8df30e5c3f082cb142a2a24487880f13b6276461e890b1afa1fac7cf836d0df223be19a88ee8df3058425f888b132623d451b86f8921f0f34477cc8915d90a661df80230532254c5a78cd51a46254c5a785d9072e1f841658b1f11de271c484836d025a30a2477cb1f072e1f843f586eb121d15d62f685eb072e1f841658d7d0fa215d42d485ab06da2e1c4778b6b13c239a266ac953169e335458885e712a62d3c1a08aad1bce273c6c681bf1012176458f85b70c4e140c67f8b351c56383e37587609bcf2a3452a8a19072e1f846be87eb0fa21bac4878de699ab254c5a78a8d14aa28643f083611c4a335461389d31afa1f4467f8de7963e17ac6ac4cd5969e0e5c66a8d238bce2c4266ac2cb05f6032c5038b1e969f0e5c3f082cb06861ad451d89b7137a26d461e88f31216363460b8d7d0fd61f4413582f91cd23b8c37486f103d22d3c1b5880d0e46379a5a7cee305960e5c13587e1101239c45b4815b11b615d4721495396860d0c1cb8e0e8dfb12fc31ec88b169d0a661df83970fc20b2c011860d0dfa18f414c880f13b6276447a8c6d187a242c6be87eb0fa20dac1b686e90de2254c0b082cb072e09ac3f0836117ca28ec0f381e9151a38945c38b690c82250446d866f04961a8466a42998532254e1a18b1085330a644ed8c6d14762c4214cc2990fc2202c53a8b110e521c8c77582cb17fa0f3c1e683970fc21ad451d89b7137a30f46278d7d0fd63b8c378875b110e3b1c458c8cd006a3ada31ec023077e1bf41cb87e10596183431e834306820cd450c8a55151a22c440789db13b230f44858d7d0fd61f441b5836d0de205845c38b6911563e5c62c8525026a04dc45080f7039e158421a885c9163) (ReplayFast.packedGroup 6 0x23be39186a30dd60a5c1468c91130e1d8a45dc4e51173064c5b548b1863a0a5c18f4897819a0b3c17d48638a8a151c0bf8c508c1f39bc5ec43cf8f5e39421dfc6b30f8d0a6600a8017007d044e039802306c2044c3f283cf10b20e5c1e683c70532183c40083bf15dd183e14c807300460d8408987e5079e21641cb83cd078e2ba41dfc3bf0c1e218a1dfc897053301cc011836102261f941e78859079a0f1c1df829915de183c556429986860a64089475b837e04aa14cc0730046216411a839705961d6c4e688f517ca0bec0f380cb0d8a0a64230802b0a9619d42e68caa877f01cc0118859046a0efa3adc02300e6216411a851f072e1f846be87eb0b421ba431781bf00921d6a431caad154e20061a18f228a5b11845ab854b0f521ec408f811906550f3e039802310b2044c1cb83cd078e0f3c44b852d10023c8c4314897804601cc42c82350226042c0248897116216844e68d7c91630d0447a8a37166a22962b38b0a912f147c1a08859046a0e5c3f087c50c4a18bc2ec81bd036e225c47b88f1184e2ed460b89d31382202c3f587210dd21e343c986a10d7e0b0c3e38b3d00d634a471985311c91225e3e28341072e0b2c17d80cb140e15143d6860b09fe13dc72a43cf80e6008c1e383ce90c72bbc69a8aac90030ccc1a18421037e2ab23e2c02d0062152a1e7c6c50a3e216411a8299005601241e781bf0f2e18bc16185cd0b9201aa3afc6ad0f8d1d6e42c82350a3e1b14244862f0f2e1e346df84fd036e0b04161801504090f3e42c8235195617341e7411380e6008c089875b10a60f345fd8af08ebb3e7422585408eb7214c11a83cd1d791d662318d208df3179c5854679913e3282307c1bf06a2109413e83c502fe15d628f862e8ae31474317456d837e0d44095452d95d234d455343cf90b232ac0de83ce886b12c4763411380e6044c50d8a8f18862d22089c073004610d408944eb8a3a189221ac34309d63c8c2a6856b086913ae1a183cd078e0e4429681f30d661f1c4db84eb059623cc17e80cb140e2c842b5c5e7162514b61c884eb15262cdc1df852c822701cc08989e90126310c548455b8e22201211dc9b70f8d044e039802302260f341e3807300460d8411d854d15e221642ad8aaf037e0d44212827d078a1734070862f0c52281c092851701fe182a2adc3431e462cdc54983bf82160efa2a6c84d12c608d4621423b879a0f1c11d84eb0a5b2bc455788591a6908ee1a18f230ace08ea1dfc04905310d9616187928533147c5fc411386860b2c1c8852d0a9a0a6463687c70d5a1acc089857306ca0efc2e585cd0c32287c59f8b37195625221b2c3650e6a2cfa1b2c5cb06c908ee589884d0b9620143888b0a8227044c11d84348a9b0d0c50e8bfd109a172c613880513821c443e386b3141914b652c84eb909a39621e7c4230f0a18ba1b2c84d100a1c4476842998fc2276c405895f06ce0e441a183cf07a21d5c14c87c70d5a1acc1b28cfb0e42138c77b83bf877e21347588e151da10d9608984ea85331f844ed880b12be0d941b38393072a0f3c1e88757059626dc4da88f3053215347c88ec710de266c258879f0a5a14ac43081e9112e3bc4398454d8fc2276c405872112be0d9c39684e30b0a160429185a11e220d0c16582fd03e60efc1a1884d1c350a661c88299022626dc479839106860b2c17e81f309d710d442688051d9e1c4458c4435964233fc59b429981960a621dfcb3f1c2a2cda14cc113140e2c8411dc84d0ffd073e38088008227172c2db8b2080e7008c1df8059158601cc089415b97820bea089ca2d13e229941cb87e1059618340898ac502b6156c4ec8e69101a319c390872315821edc0e789cd138e23d4484836b06da063403e88e304662f9419981e190ae1f4a0e7c7b70c8e28b44f88a65072e1f843f585750dd21bac55d8abf0a5e1ae40f0415b93e229941cb87e10596203c4ed89d911ea30f44858d7d0fd61f441b5836d02c21bc43758f9710da222c2bb88a9118e22840e781f917ca0bfc08a88b8822727c453283970fc20b2c3068113101e17640ad89c712120db40968ab90bce30a455d415b945a27c453283970fc21fac2ba86eb02b62aea089c3970596276c4ec88f5187a242c6be87eb0fa20dac1b686f10dd60584436888b1f2e22a446385771142073c0fc82f905fe0d1445c4073879a2ad46448ac500e620242ec8ac3072e1f84089834515322ae42f38abb037e2b0c2db86270a0608ec3f589cf1b1a1d8467f826b8d5e2afa11dcac30dd6056e67f8abe82270e5c165815b145a27c453283970fc218346be87eb0fa21bc43758113157e16ac13540f7839207e2039cac5158601cc1a28333079a2ad41e783d1078e28b44f88a650fca1f84306836101ee27344e38d37182e202c39087230e522b04437895904762afc357856d086a0a6455d852519750a662db8298886b2b0c55f86eb145a29943f0880b0e523e4449483cd156a0f1c4f887e506c2168414c8abb1ab216a40fa8d9a85332b0c405872315821efc307423b93e6299c70a89490b9a1724385806a81ef2b145618073068a2a6419983970fc235f43f587d10de21bac55f823b157209ac3f0880b13ba36344ec892513b631641e783cd07a228b44f88a650b562e1c45588e90576356429287c50ed2136c26c85610b0a04dc07b426b99fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1412674c567135d2dfe008800f001a2dfa4c0c6410ce1245e4278d308fe700c401685c10eb714bc2a441898bba1f7c407857f078e04b41c44091874621b448b405180c227fc0488011001e00344d5800f001a004478a89971446258c0288a0a8243282c0908565135d04864f7802d005600341ae812b021f049c0da8108812327fc03089fb0122043c4fb81211e16286a090c9fb00c2288c78980310022003c006802f024226d43e386a11a221eb44b286710d66283a090c7e1079a0b44008800f001a305c5bd8e41063a15544d7410f94461f841e682d113d2278c01083970242043c17d88f111ea305c5bd8909139a38047208c67063a375c1b68f9f1afa1fac0c8888f097e05845b4410f872e1f841e682d113d2278c2c88d7d19ea27344e38d3f182e242418e8e4118ce0db4053810f0312155474d45918b421f12090c02d00560ccc19b875a8123018451189ff0fc227ec1e68011001e00345058091132e3c344ae81211afa271c60b8c8d135d04862978eca81233af40168011001e00340178f0b0622269c1ab856912f501864fd8ebd00c200b4008800f001a00bc0908f471de226ac2c883e307d60fb413080910fe627dc18883fd06251fce0068011001e17fc4ae8a030a4a17ec67684f713fe1f7416883971ca61b8c31886e9114226022c8c00d001e004477889ab1e8e04844fd8ebd00be3d844d38f131ec621144218e25003e265c67487c7136e30f479e89610b2225747338ced0fb634b41c445919e8e003400780111de226ac4fd81211ec2269c7898f63102e2114421801f1c4a265c67487c7136e30f479e89610fe63af4016802b0b22280c71783890ace106420a8ef68fe733a43e389b7187a3af4008800f001a3b2c65f8a0f10be1bac3ed87f312ba0e4430085ff070e09740484f6382423ca44154f618f6a20fc4154ef182423d1c00688390022003c7b089a71a221ea47784f61940620e43da882b07d60fb404885fb1416159466689ee9de320ac1f583ed1de13d1e0908f471eae34427afc4070c513d5e3d488289e931ed43e94f47801e00340088845107e3b0a7a2c3870dc20e4437487f29e7b0044007800d1afa2dfe2d08ced0a5e2dfa79dcb7b063d3cbe43689170741389675e802d005e0c4420a831282433894797812099d31a84018802f0d5e1aa46744f3199ce284a090c00f002200340908ec29e5f38941f688450bfa20b4794c7a91a213c962fe882c94d71f74535412187da0044007800d0f6a20fc41685fd034a066c5058a03024215944bd4121805a00ac1ae81209e173af4016802f1e1538963a78e249e471f1c44f89b498a7085c19e8c5314753c661f18f1787560e1a78acebd005a00bc1dd83129e273af419983391e2338f44fb4f0b86b20c42784c3a5070d3c1615280a09ba71f841e88dd29e071ca42f0880a9def04844f74ef1812217ec6cb4eeb8bee20b2774c8510ffd15b6016802b0ad93b9e0df8d969b7f00c40178dbe8eb71d6c4f74edd87a6375c4064ed193d200440078021001a1c8439a880d101625e41e988bb0d4a3252767c25d0dc13b2e2d08b7e9d87365c4d34ebd8f62344275bc60101213ac635981f31a3334643e34eaf834e06841c54e978dfe19ca747c6350c6e2172721ce43003d3a2e34b869d0e9608a2728c85718ed390e21589789c4b1d340484e1b8f5638561f18df9907e20b26f3c6eb003d36fe37486eb0ce6283a6a4c89f138d34d627b859c9a531d3c4154d238e161c240354d21842e18e418f80f310c934261ad8d0381c60c3a221c44309de11da66ac46708d22db2669c3c1078601aa468c7fd0ff619bc0bf88d0997736542e087ff0ff60ecc1da84d100d530d60a2859c97f330d459c846117f130d65fc844b0f721edc58a83331869328628f848898a310e423b4c35968218cc3288af305922a5452e8ac9042e07cc3538f9d12fa26145f18b7b11b2340c342831f048611a46eb80f501e2391a5fcc35d17f130060788ab097f31ea45588b9f162a1ee457980f105921edc5a0833317f223c45bd831f042e2b225fcc7b915e60b243e587a706660bf40f38671167207cc5644bd9871209dc1c74bc185921a8c3198d55042e25f45f18b7b0d0a0c7c18d818f19852e463b08c110f8d2d3e0ca862694af25fc4cf4a1f8a16295c4a049f19a6e23d44f0c65913a71e8417c49698b961fec3ff828512d201ac26684130c5d25a60bb817b12d1266e1a7834d186d264e1f98386930f12bc227455f8abe1f8c57c49599d16195a4abc7dd12a7157c57c495194fe005400989a89107249449e857f0b0610dc2f584b3110524c631b82cd114123de3238cd291df0e7437b87ea8c2318dc166893c88571f6437586330d461c8c47b880b08561a0c5c88d09131234ec01484bb12fe30f44d08bdf0fd639c43b0816b04da015c63d86111286142a215c7230fb223dc40586a30c661bac27288ef1342267c69b8c3d0cae1fa421589511262154c2354951897624a4227490f869e0ca245dc03b117523be3ec872311ee202c272803b101a23bc0c986a30c661bac7388761111e21bc49f8935121e195c5da89cf0fd212dc308850a921f139421584b508d6177c28548f78e461a8c31987d90dd6276c4ec89dd1a6e34ec61e8d8d17be195c64f8c911a921fa43f58e710ec609b425d828b02d6221245dcb871175) (q (ReplayFast.packedGroup 6 0x25ea50dc4c30951285e0068e3a941f05c40a74a0b8e421a7a501c27504c127be00689ee93ef09d418949f382ea108a4eac1790381272e0b9815092b70ce41648d830f8d22e626e88b88f8b05f42b646238c8e1eec34f43c3801a1f144d3895b0e1a0f0c4e587ff13aa188a4f7c7210e46293c4bc49d5906e365a4e5c00d12b62eba3e2c00d12b61c341e187c5106617543ff495d858a12123e2c00d12b61c34311c00d07860214020803f010e188c4d38beb06b2212c3ff817902fa108418782dd07f5188e4ad8d9700570034015456d840e0c4a017c8370ff500865ef89cb004100b610a828f0d0900ae4288e72804307ac5c04011801a010401f82c705920b2c4d689610f7a2752007c1ed059a0bf2006c0210022003c006802b13ee00b41a7834d19d2269a016c623005700b4199802f143615b401589ee8adb280c0178a1b004215946448a0a805f0d0c4f9402d804200b40178a1b06a600843dc81e0805f003400780111b7e26ac3e2802d0b6e25743ed85a1005e283c2b687e9139a31b41df89f28adb00bc507800d001e00446df89ab0dd6285c501802d00420044007800d10b22fec4d385670ada27ba6dfc7c50b9600b20d8c1b117c900b6008800f001a365c0168a1a9b57191c3a58ece9b4f06740814a23833a0542509c7710c5527ee2f6880e93c70e7c0688300939317bc65349c38856007a311c9c313ed017e3ef85e7101d00b6010805f17f500ae010802d00563b0409587c50c46017e425805e93873af471e49818b2e22ee27f86de830f06140c3880e846308ac15789fa80c720c43ba882c805f270c0174031855a08aa017c00f001a00441188a1b1e16265c01087b91d7a018c4d5802f14463b444f1801f130236fc35086b912ca25e4391805912c20d4c1ee8329041a08ac04782af054e00c465f86e7071e165425440318c621a141c389c9131100be5098231143600c40178f4113021ae401087b91d7a003432f87b311760ca419883550f9a38d441648bb8022003c031822b011e0abc153883111761b9a509c3e9004122ee2c784a8846308c4509802f006222ea5bfc351037e10724ffc22b066108c61188a1713c71904765459190863bc2118c011001e003479482311dee365a118c9ff0022003c00689651e2228ec4de898d136e30f44f18031005e08c434186310ce61ba44e189ab0b221fa2118c9ff0022003c00689651e2228ec4da8c1716fe08c4511880b0aa626ba5bfc465006200ac6d349ff8022003c00689651e2228ec4de898d13c600c401587991da227fc51182311b561a0a4ffc0211da2288c1f48011001e00344b28f111e2a265c51d89b7187a3ca475e87211dee20c441588390c8226ac79e8b7f0fb625847a2895d04ba17fc75b42318022003c00689651e223c544cb8a3b137a26346c689b711e6278c018802f17221da43748dbf0ce626ac31888390d0a1ff41188391075629cc4ff4f1580423af4016802f06960c42788cebd06660d0c7884ed18022003c00687d91da13c4e0db86269def0084390872314462114778c3e910552606018802f13013b464e189aa9d9700c40178e969d37147c3164e438a3e1892717c3b1062536fe3758dbf0c82283a674cce912f52e0e4298b828d37191c34d4e258ac6269a698c8c503f133b6272868293f70a9c37049e984ba0fd41c749638b4218a2441c1ef1ed904864078c670be5018612e838e80430044007800d00c226ac4b1800d001e00440108121143501860108a1b00c2288c3f2888300bd275e3f683910311017e02f8031005a018c2a387c50a5e175a441c031005a215c2a387a90f9e00b401789d7141e0044007800d0d921b0472147f390aa1b243eb405182c61faa010c0511d7a00b4017802113ee0e94189402193f6018451180510022003c00689650fe6283c44189ab006200bc0108a1311771aec67340218672278c3e389b516f6305c4de898d136e30f43ec82c913d200c4008800f00420034017821706360f4c32086730dd21bfc3f487eb003e0e7c1ce87231722202c34484b71175278e018802f0d421ab479848838022003c00689650fe6283c79f8031005e3d023f9c3610022003c006888313560eac3f9891303e61acc19c82c90f8e26dc4bf88f305fa0be40b383a300aa09c47588f1b0c6a249e493844e8fe707cc359833905921f1c3f989b70f3223cc75882fd19da0be23f9c00d001e00444d581f30d660ce416489e913c600843e389b7136a23cc4928c1716f60bf417c819119da3ac43cf86370c6a217405480a712c622c43f98a0b111e25742ee880b1a5b138c2c24ced82ce00340078011135627a401086e904e20e8c48c888b0dda285c42787fc910707cc359833905920d844f480210fb21f1c4db89b5138225fc61e88f3182e2dec47782fd05f20e7c6888b69110e22cc49581911106033409c8ced0f3e196c217844e83230f5418e8191101d344637a8f1b09761fa2441c33903e60b2435987c7136e23cc17c839f05fa0d844598591110633d6054813891071f6419c87c7136e30f44778021059223cc17c839f13d21fa437a8887114e26d460b89bd131a217c50b8011001e003476886e907220bf45bd8ebd006200b406980ad014e24f4441831d0c6225741e386df0a5e0e242c6854299db0b244f18021127a184431a885d01d6033444a4505873a) (ReplayFast.packedGroup 6 0x122806c3cd05a20c8a805c0fb010935963ec8d64a013008c566500788562b62802c07f0c3606f46c18792a00702c409c50018be2203c0c78560974301fc253849f028a05340358ba1010d3ffe60b8911101e202c2bd829b09c633ea7fec22303c93fee1688d489ff32b341688aca9a9335243f44ff795fe2bec55b8afd14e22b8451c8bc09feb2bec0f98ab69c3f387c55a4ff38b3e165c0b9814e9fe32bfc3758afa9fdf02fc0a7429980fe004c14c4fed8c663fb247ec63311f93fb634186a70d462b0a7f5c4ed09820b127f4c44b1a153f9e0d28fde9fcb0fe46944fe380fe005400b801313553f860d18bd09fbf0abc72bc07f1cad3f763758737161d044e177811280e7201c039415785de055a77ec64d1df93ebe03f816f00d5287e04d8a1e80b3201c02c4f9f8fc23eba629c6ad18a5335601d8cd480e70bbc0394f858fba3e7a786c7dd1e19055e40381569dfb125c7c24eb186863ac264bc43f192d21ae5088efc8eb31f7443547138e261d623e8c7dd0fa1169e3f185a69ca713fc7294a978fba2a5a76bc6a71dad22e604d88b89cb7192c72d4e418fc239026ccc7e11b313dd63278f748c471d1c3114987885a261a4c9c2e313252fe63da8bf89ea70a9c7a94a0383aa280a7edc07f002a004c00b897899af335c7ec4da7817e369a7ecc07f0026005c00a8a4e9faf035c0644c8180fe320272bc0151cad3f563dc8355144936161d587fe9a9b0b4418f4a8f86960fa41944a83879a39fa03fc07f150636146a68a8e9fa71a843364fd185d21eca6f8c83f1be13f3e06682fc9f971ef417183f306513f2600c80e69f63006c0a74f4993ca1b8233dc67b0fdd01463ee839700a117862f08ca6952f0e5c3f54a6384da09a411f48798f6a20fc666407f90f22a5c7d8883f1f6201fc531835d10f22a5c7a48fb0983b0cd40f98f1b183a29ca7e2c1d5040d3efe12f86e0999f2ed466749e192fe23cc4f04bc18dd62f0253fc737108608d61f1882a80ff01fc11a8a7e9be31ed463b4d47907232a25f8c2c9063d2a4e492857a838b18dc0e2865891af1eec39e88d69517223c543c72f1c020a5c7dd45078a0e1ca45c8487990f23ec253bc97f0cad29be1648df09203006c07348799f7e2a1c43c8a8b08561c8c549884b17e22fec5378a8700fe29fc53b89010bbe351c69e88109f7f01fc53f89b914ee0d742b28a629f7718cc342490f85b6243a7dcc1e706193ede0e982069f6b1b0434c4fb38e02200a7d8ca8f1b0b29dc03f8d84846b159453b407f846a01fc42b8a8e80ff01fc42282349f5b1ba440c4fab8b5616a45c34c9788b6325a7d4c7550dc13e9e00c814e9f4b0d543ea4e9986563a641934fa38dd21b7a66ec7bd19b93e8629a87b29f371cac1e98e00972f14dc5cb4f958e5e38027c5c4a70b2d3e1e60b8b7b101e1e745d94f67888a11da749c8370ffd35ae5e1865a9a7305341c6407f952e01fc53b4cfd92821432533c6eb14ce195a5fbc14d0b39299e5da89cf0fd1219e19a89c4904324f447f8bb281871494749805e8183030c06040818a5e1eca03fc07f150e158c53f823510ce2a0c41080811ad6299a433c6bb17ed0b6643382d88c3314c47b340a3825604a405b8108813f1efc3d9408383e6024a03fc8070146027c03f80830ac629fc7c38a8319fe182c30c86268103201c041807f013e028c313860b0ae634e44db8c3d12fe02024f3c0e30a89024e32d87a105f902063068093010201fc4f3808319fa214442c889115262a2c3ec86eb11de1fac04e839f1f2e34445334f89891231442454f878ac629fc11a8859151610ac4288a929f0b1c2422c86df09fa11227bfc3dd1efa05bc5ba4f7d86960c3a7bdc3b105ba0e1a692c7bb1a493de6196803106553dd612f86e49edb0c44186817b1ed90ebe1d683af00d53dce16f864506220c34337867102f613447b6c28500d52e8632786cd05062e846cf4f6985d20bac4d64f6587ea09743a788311ec71e9c3704f6184ba0e1c15886e09eb70a346244f478fd21fb4378839b16d13d161ad80489e7f23944ef4f3d8c8a19ca799c4d302fe01aa780c52b1e013cc616e8d029e5305b40a84f159dee17446bf8c751e230ecc3fe4f0b8b0a15ec0c581611d113bde3ff87fb076a31d2778c5490cd60c4a768cd3711ea274c32d4ecb87da20b275eca6f002a004c00b89ac9d6f147c42c862e9d5b00a4013865c9d57037407281509a6b14bc69a8cf69d3f298c00a8017002625ea65dc7b10f520ca419681a30205110e2458443090d326664c831b063a085c0788aa899332c3464c8af4801b003465d460f801a183a669c00d19a50a6600682988e37003438d4d23801a348a6f0c00d1bc139e60068eac91a300344684863801a218a4b4c00d12d1364e0068d929ce700347ad4e5f801a3aaa72bc00d1e6539560068e5e9c7b003474f4e3b801a395a6f1c00d1cf1021e00680869b7f003472a4a33801a28ca042c00d010900fe006803e811300340444041801a0102021c00d0085293e0068a4e971f00345c74cab801a32aa6bfc00d1afd367e0068d9e9b0700346f14c75801a31d2621c00d1885338e0068ce2984b00346124ce5801a33925ccc00d17312f5e0068bd680d700340354b95801a2e52386c00d0e192e6e0068b9a99d305fc0b9838a97830cd45e04beb8fbe179c4054baf8ace))) (q (ReplayFast.packedGroup 6 0x5b438983df0029288e2998531135e1ec46d647138a2e189a2bec5330a6226bc3d887130af91dde3d880e506251c4e1f183910f022c2c6b887131e6226dc61e85330a6226bc2978b070f621ea43d68a23076a05fc0b8817716260e3c3ed87eb0fda075437485a50cde2c24420882b0eee18ba511c9af1956421a389c5330a6226bc29787b10f521eb403380690e26395458681e703a60754100907521122b3c1c8895b15c60fcc1988a23071d35c679889b7187a14cc29889af0a5e2c1c3d88d711e322c4c3ed90790dd21fac1c8857d84be15f2844c387071a0fdc0a850798f521ec429785330a6226bc3c08b0b161e35c483c87ad0ce6118c843c25f0dc23dd43a684a8a10b0ea41d3806aa0f3079c0e981d504022ae456786b507c60e1c1c78391075205444ad819d06622b8a78ccd710f6241e478c50838d76335a840c3b51e530ecc0354dc58ffe1fec1da871a9ae32c542978b070fbe2c3c3c08b0b1e6226d460b89bd189e26dc61e896d0a6614c44d78a75147a28043d887a90f5a097c6b883c7101a319c40787210e461cac2f68bd50dc22c3444786e91a461c1c3848159162640a43f5809d0d3e16a41068b5d16d2298c55c4d71935e097c1c3838f1b3e0e440b881511a460234045819d1eea1d5450d89b30ce619b457181e704021a844ad8ace8f033cc44da8c17136e30f42978b070ca241e46e28b150fbe1e045878f2907220eac6b88b129e5314bc5838b150fbe14cc3d887ad071a0e1c0cf83c702a22034407806700ca1c8402986e100561c7a3c0cdc5162a14bc58387df20f23cc44da8c17137a26344db8c3d0a661ec43d6907f16262a2c1c889cb071a0e1c0cf83c71e52203440787210bb2014c3d687810dc12a2e3ef8a75147a28043f587ed0dd21bdc37a85ab0dc22da43908735101a202c58681930bd61a94545507f962a14bc58387df0a6614c44d787b10f5a3c545848e81185e202c1e387211bc5371683c87b11b8a3c64589507d8196152a6e2d0791e6226dc61e85330a6226bc2978b070f621f6c6e28b0f0dd61fac1c8857ca0f7112c2a54dc5960e1f6c3d8907b0e861d147ee80150fd60fdc6e2507b960e1eb4370870317aa1ba425484f71b723d5c4208b08a0f314cc298825f135d3bde41a8ef69e2b213478a4f3192da1ea43d68f310d4241d45868b5d0d3241e45858b5f0e6a2c3a83ccf310d4241d458687ad16ba14c483c896d0a6626bc3d88461129219c40ea8387071e2ae40b88a3b19562c3a5aec6a10a6614c44d787ad03a62ae43598b5d161541e67989075161a1a843d487ad0d321a741f08bd0a0ef097c0f250758d5a2ae2798c7c712db25b457183391e622b3a4b6c96d20e72b3c1a18ab892db0ccc2998531135e1ec43d4896d20e30f74194496d8666074c4b64f3186660cfc55083a51e6133ee4068c6719f541be0a8806b033e0ecc1298386a0db1c34401506b8e721cec0095069a0d219343278964a0d31b7c37282ab0e723e32607c5731c16303a833c0d70a8941968328abf0d5a2cc2832c6a50d662b02799cb370d662b1a03fc07f1e653d1603f8f449edb01fc7b64f1580fe3c5277bc07f1ded3dce03f8f72805701fc015400d80fe0032307c07f0c1d334e03f8cd28e3701fc38d4d2380fe348a6f0c07f1bc139e603f8e7894f701fc53d48d180fe2342431c07f10c525a603f89689b2701fc6c94e7380fe39ca6cac07f1b29395603f8e549c7b01fc71e4e3b80fe38ea6f1c07f1bc536fe03f8dbe802b01fc00a401380fe004a00bc07f002d2e3e03f8b8e995701fc6554d7f80fe35fa6cfc07f1b3d360e03f8d8298eb01fc63a4c4380fe310a671c07f19c5309603f8c2499cb01fc6724b9980fe2e625ebc07f17ad2f4603f8bd080d701fc0354b9580fe2e52386c07f0e192e6e03f8b9aa0c709c479749cb871a0e1c0cf89caa0c31a940fa8bdf20bf09c417c505d8d7e1cfc239869aa0b718cc3528656a0b301fc2e185bf00d5415e03f8cd30ffa415614183129f2701fc00b8f9298ff01fc2ff860118fd414e5738217164d41463d387a9205d0ebe03f83aea09f01fc3078d02a09b0a141418314a097037c1ab8e28a09301fc38686e094271dbc5094f8d80fe005c7c64fe180fe1efc196869d1fc21a626d0cda10ec137960b98fee98f3069c6f2402d866a085c353863303e6196c4be898517c62dec46c8c271f761a1c18d831f005a08fc17c82fd09ce063c1348167111e31e2716c7ab0f5e1a7471682af0451411e03f85c90b9a01aa408c811208b34f47dd50438b7e1672820d03f169a1f6c591503f8fb21f7c590503d968a1f645a3503b8f3234663578d18a0731b9436f82ab04c140de03f80150026005c4b050318dbe40c437150358f4e208c36f503380fe1cdc6df86e3105640c632785c7855209822e2c07f0b8a171c6698de09cbf01fc4258e5ea05f01fc2308b570cda19c470984d3050601aa697c7b51a5d40b6336867520571914102502989ea1104254502780fe127c03585bd027e1662812c2eb05d2265a811c01b020540863a988309fdf06747f747818c521e04313501f85620aa4370501d8d761a6280dc2570dc140662b38ace83ef085c10c81f6a02f06fc3164cf58b0615ec0c68cf4a02b1d0c414501389ee1b7a808c3ed07d62242807c07f0f1e1e34161851d1afe3094402404980fe) (q (ReplayFast.packedGroup 6 0x2c541b38b130afa2bd43e185330a6226bc2978b070f621eb433e81db03a613ac1e68ae31572044c567834b061a39bc1c883b71516395458544eb8a6614c44d7852f160e15f457a83671626066c58a8511136a305c33e81d3041a2dec3898b0f0fc61ec4617880f1a8e39fc58485d9159e2b8c42c834b061a0c44307853b09d519f628889b516f6305c4db871303362c542978b070afa2bd43f18a75147a1ec43d4852316ba32ec57182d1079a064418d8dd7127a19f467d4cbb8a2226d460b8713161e066c58a8367162614bc583857d15ea1f8c3e185330a6226bc3d887a91a260f1c1f283e7185e203c00a8b090bb2145c42c8d47159e0d2c80b8cba9a8f26dc61e839705963e7c6be4d13936e30f458a832906962ae45678397059635f40898f9e96bb2c543e1880d16e60f1c571832906962ae40898ace8a2314443e38713161e41d458687ad16ba1ea43508c028a23141c5718a0b07ca14cc29889af07ce00541e383330e262c3c0cd8b150a5e2c1c2be8af50fc61ec428889c7182e30bc4078b090bb2216428b86250c5a14ec0df840115420c3c1a290188a23141c5718a0b07ca14cc29889af07ce00541e38713161e066c58a8367162615f457a852f160e144456783451e1a35f45508b090b42216428b8dfa8a23141c5718a0b07ca14cc29889af07ce00541998713161e0d9c589852f160e15f457a87e30f621ea45f08cbb1a060e446bb84010c1e1fb460785110b4218bc5844be1866614cc29889af0f62074c1888ab901c60d1c5504a0b8a0e2b8c19985330a6226bc3d887a917c11c4e0cd8b1506ce2c4c2be8af50a5e2c1c53a8a3d1402344c3c387130f8d1e1e3f189b7136a30f460b8e690f0e282c39485eb1015282e1e887d10fc635644478f468f0f26d460b8e69136e30f43e887e3101e319c2f6888f16d63eac7a347138eae066c58a857d15ea14cc29889af0f621ea4199850715c61c4c19483e707ca00543bb87a90f620ca41e385331976066c58a8367162614bc583857d15ea1f8c29889af0f5a340c071839106220804585842b0dd62c343f589c7182e11cc505880c8e270ccc0cd8b150afa2bd42998531135e1ec40e98ab900e60d1c3c38ace833714cc29889af0f621ea40cd89cd18da1c4c5878d130f8e0ccc2838ae307d22f86194832b15720d0c1a38acf1542038c1924713833627346368be10f8e210c2998531135e1ec43d483330a0e2b8c1f48cdd06520cac4158221034a1d0c00a419b9a8e066c587850715c60fa43894507867a2ae20cdcd4706660d9c589857d15ea14cc29889af0a5e2c1c3d887a90f5a141c58485a5181e36e46be8391159e066c68183e91cd5351e1b38b130a5e2c1c2be8af50a6614c44d787a90f5a351c58788430a0e2c242d28c0f1b7235f41c886e9159e066c1f583ed002a1d0c8098f5683371ba4421882d105613fc3a28fdd002a2c2c0cd820108461de4337450790861ea428387450e8600541f68f249a8f14cc29889af1a8e0fac1f680151abe2c24422874d0a0d357e1b38b130a5e2c1c2be8af50fc614cc29889af0f621eb46af4d4786ce2c4c2978b070afa2bd43f185330a6226bc3d887ad1a8e2c246afc5a5181e36e46be885f07221ba45678b0b040219cc29e83129a8f1ea44228507105a13fc2fe8c9b8e9e0052389c367162614bc583857d15ea1f8c2998531135e1ec43d487131b721fac54b8b0907222b3c4228c9b069620b46818e348e272bd43d886eb16161c4c58485a5181e35f41c88acf0696080418647138f522114283882d1fca13fc3894d138d6a2ae25f0c7a90f5a1a8483a8b5d17c22c3212dc25b002925b62e5802e8a0f1ea47ab882b034e17ec1f5801486cf1ec41b3896d0776141a4b6c57d15ea310c3bb8b150f0320e473c477780e62b3a283c777062610d629d906c86cf25b42be8af506ce2e3c2e583bd05061ff441c802286cf25b456781e70f022c2c6218b0f0d5e14bc583857d15ea1f8c53a8a3d1402148c6898d4710061ffc374885110722c247408b150a0e1f1c4db89b511e6249460b8a730b4e30bc1c983670869351e56781e716161abc1c88f209a2741cc4b6c5330a6226bc29787b103fa2e3c55c8d4719520eec58a885110063a044b68333068e340c550496d8f022c2c6218b0f0d5e15f457a87b10f8e26d460b8e410e1a2b8c1a58e6e8f0f0c440718aa08f0315f457a85330a6226bc3c381ff04022e3c38387fb12da1e04587496d8afa2bd42998531135e1e1c1008acf15720d0c0f381ff171e1c1c401839114e623cc4db8a3a8f0f1c1c3c347538ea620aa3c3c7ad1b991e06689884d00451c4e2fe80148afb14bc58387ad1e6226dc4da8c3d182e1e045858d710afa2c543ef871307221e1c1e38375101a41fc3908b131b3a1faa3c3cf31136a305c3c08b0b1ae215f438985330a6226bc3d8878702e221c23c3cf31136e23cc4da8c170f022c2c6b8857d162a1c4c1c8852f160e1f7c61e896d0a6614c44d787b10f523c641c7907f02a2399c589819d032a1fb42d085a516121e1c0f381d304020cc45678d5f15c51e1e3d68bd70c4e1e1c3144f198f5a41e2389c5330a6226bc29787b10f5a1c4c78c838720f307541298e549e33097c511c38d033e0542389c52f160e2c543ef85330a6226bc3d8806514460f1c40785d900a6411c12f838d033e) (ReplayFast.packedGroup 6 0x2c044da85df067e3e1a8a4c5b720b20d94202840f025630da8a1d14907f5017602e873b0e720f9c81b80150046443616d910c80bb37cc79b914107ca0d9420290370806017401151418346067c04282e7019144fe3c4845320b217042db847d08f2168422586a1227e0fb41f5914b0d82450c3a680152281452e8a6874d002a452a8a6cdf31e6e452e0098ec2a293407c8958087020e1ebc2c680c8a28f38443038084a28b032404251439be63cdc8a0cfe3002640dc7ed801f12d61f743198a66a27f1e2423e873720b244f64218364a27706640918c36a273023c1fd513785ca0b9c0444ec99d922cb287bd0f70b3d44ce4258bfaa1f70b0c87d44078c5a101c3e950f782e6067c0a7478988c21e2286cc68d0ea922f61d783128f1343dc297878910060ecc1da8377117a01aa3c4d13321e243dc3c49137225243641e386a108fe114c4b58089134a26ac4d7860919b61b24360801f08563f6a66dc9a513561f6401f80890bb23e4c40789db18da1f1c2b3833319b544de1ef90f6a26b42fc5a35131962a2ebe2b38ab08f1343c429790f721b23e2c5cb8b5d19ee021c4b5808904ae0ddc401847d1fc626bc89989a5226a1b843238fdb0856007c3648f9322621e2410489e7175d44c67219130a26b021c044910f1f26365c313840f0c4944ce1f190f6a21f1b243608754a1ef118487b4dff8a6e37fc00950fd833e021429b8598a1ef43dc40184030ff543de87e90f10a5e44b487b8013221e34d287bd0fd21b243c489983fb08fe11f42298089007e285c7ee90f719123e4c2b38cdb99b625ea899d0fd21e214bc5bb8fe321b243c487e852f16ee005c009896b206e44b4412881f0bee44c44d386c90fa6007c4b2833314b60d644485131802e44be0098d96a25b14bc8878598a1fb4364878852f011e0ac415482a3203e44ac5b18647093e021c23e854521f2037406d8cf700d60fac304912d04120a1c42b90fca25b0a8c15890dd0d9543d659a8b4b169243d459e512b856239f48185129802613dc5fbc53717ed449e5a591110f8d44965f08d5785c2355a891d0e121c5437e5828af305a2437a871cb011696438c562511fa23e2c0a7afc4091ebd44865818b4d223f2b1c02c8adca23b2f84189511b96022b6c165836c8eef1ddc57a511995ea445e2b38a9e97ff2ffc4fe511585b60c42889cff515994446579833915bd443e87c8544a21b0d2c515510b90aa2fea884caff00a22b62883c209050d4416009801ea2071f243d9510185b6336287fc5350a6e022287ec4010c5d43ee4278792a1ef102487b50f98172433a87bc4070c5d43d62158b42a1e734dc32b50ef83fa0a1a86cd0d921e243bc00a50f1834e067c67b50ef8c9e407a876c1bd00d5096612c81e4a1d70fd41fb8014a1d3008c8708b00a1cf38e43f08b02a1cb203c40690bd0e464302871c05915b5438674287c6a1bf2b245a58adf06862b245a08b4b16fa2bca86ec8590f25436e0d3819f0b354366297864f094a1b7c8438596a1af434c86ac0231605434e0118b0515f62bf42158afea1a30b9486480e503fa01aa867c16f029d22ee27b88ba99730b2c65c4c1d872e3072866c7b303ca1ef41175053a0a62af2865cc25100543265f090c786960c32202c409080a1e4a862c3571a0500b659b8a5915222cfc5638af115ba0b2401650c3969a2c4c2ef8b2ca17342e458550c1964e177c58650bf952a29745648b3916822b7c5e08af2a17b2d1c58785df165142ee58885df16552d465a88b348d27192c0fe87b30d26079285cc5df164942de1648b7c990b1eec64249ef93de1c8c3238978a16b0ccc19c832d1d7942ce0a2817b071942c65b7831aa15f3f8c4e1c9c312d542b6035849f1b7d42ae0d1819d071d04260ce80bf021142a642c9016a14f1a947dd8c1398261f1a7c5c5351f1542961e483cb16d5422600a90888ae321642b850a387ca1092850c3c10e321ff2717c2dd1c5d357e6af8312a13f1ce439d8298997701ac5f08cbaa13b2a742b38ae29d7f04c475f50838c7e420a84dc63f0d7640ba84ccabd0d6a2ca284bc2e5010942565b488b30271424e1a8832681cf151c70980e6a123129c36f508ba10e422a847cef5136d42361ee8388a117069c27f82b12113004c00b89a4a10f13fc0d382b1002941d683a832ca0ff0e6c442507987ce320416d834b07ca0a6419650758d3e41ce3a587490531409e4628886a0331cf4421882ea027129c81c4fdd802e004c00a89ae9f571ad45604f3180921222792c74d10613c8603584630a813c6661e8db899af1a641138cd69d2709ec0504e7fa08e1512733c201062139561018f6d0ce536762fc90269ae306fc0924d5f85c20b7c4d242a1854202820bcc4d31096357c211841f02f20d74035827907160e1c6d4819505d616ec0a84d5f89a609fc0358ce9053e1c0405041e38dc61b7c0f182609ab30d4462d4d4787da20aa689cd2710561d0c14c4cbb81be0c3a3c4c7890ef60a1a5f0c3b9076e01aa5aec52f151733dc2cb8145093e01aa505c7ad0dce1c4e4f58f528cfb0ecc6ef460f8b963a4a2bec6c900b5144635a8b908a0f1ffc3fd871719a513ae4258e7886cf0804339419b8a5e2c1c2be8af506ce2c4c0cd8b150a2213ac2838a0b15c60f1c65d8d4717c22b3a275c511136a305c4de898d136e30f43898b0f0336)))) (q (q (ReplayFast.packedGroup 6 0x170434985a3093e432a4eac0f319a9056e0ad87c68d272754365868b0b82200c349912d140e456c24f8cd30bea0e448ae8013002a40dc4488f931f1a20044b5469393aa1a4c36540b7816e00fa349c68b0b8200c46fa912d08f227dc304468b8a5e1a4c2db868b0bf2166423e8b4e8d17275434586caa2f345e48becacf22eb159c54d4cdb8dbe0aac372468b8d2645d48be85f513aa16dc01886a108fe11748ae8013053200547ee90372112336c03983cd132e26b416d868aa2bb191c3a591650dc209448ae8544a2fb1a4c8bdc5b7225945e619c8345153945de57d8b7315d145d62db85f70b3211f43138195225945ce8b8872315da390457f517195fa390457549c380263f8c7ed8015138642228b7c01322db00546cb516b8e9e39f28b3cae915aa0ce417d5159802645628afd165010d45667f18fdb002a25ac00f86eb20b5455e573856315c545262cb84a50a8a44b48ac914781161d528a1c563165944f657f8d7d15b144e63a782510dc1448e0a48084a12f0b9c84b50ed8dd62a5a349c9d50062112c365847921da14fc82c869313ef44e46da46938d96191c35091230d263b0c1708e110d1a1b8413b89f69b6b1eec6da50ed93aa1b2c23c845d0062112c35090ed2272448c6fa86090c8e15148a380dd01ca1a3450b8f3700d544e63238df51a4a180440d86230f761b841538fd8a247448401190e315f62adc8898acd15fe3fc432e834317872f0c51d50ed8b322754365845d0062112c3508545225a456405c819d010a1a343a389b30c0e448c8908023136e3fc457d911312fe19725b3cb67152d41ae574842b15d91a4e16f869303fa337e13b831293ab3394297803108961a8489e906b099e14fc82c85b705861afc8768be113aa45243ba842319be107c0ca9143069644e28a4d0ed17c23cdc04282e1229127562678be10d7e416416185b70062455c3ba8423083e0d5c4ea5157899e2f842db90590a7e3cdc8ab84a522be1b843d79148a2bf2f841288275002642247ed9037223a0c547f789a712ca0b1c19991671359455e73e86e3079e280c88e506ba27a112c350906b0b46127c35f91570ef21b6c8b490ed22be15128b4c1b71d6d457e07280dd17c201ac8778084a2af41ac2d186bf093e44f422586a122c233dc2a285f921da039406e9156a1db008c5808afb156e444c5668afd0686457a84fc39706dd41ae89e80310d4243b4390873b20d61ce47ef909f002a42244b289a721ce44b42ec88e106660cf41938ebca1db11f489e845d225a15148ad84a50c12216475b836521d9459e1e68b7ca2cb193c12d86e0a2c7193c12a86e4a2c304fc0a49157a2ae01aa8afc7c717863e728aec06b04c2036c043515b8b2e454c2ce513d8e6e456c82c847d2279456e39b803116ee11f4421882f10560d943c986010f4e0b04370801504c145662cc912d1f5e02e48abcf37010945564f38c369ff343e41894cad995a3fe2110c32b065200fc1108298a2a7068487c468b8f7e1ecc3458330a15f34f44094dfd8e820b0486e4cb396060f34578410f825628bc087478988fa18922b7c1f315b90fee1608792806300c41fd856e8cd30d641874373a28a0dca2b7cdfd0f121984334856e8f131e242678dfd0d9200c41b085a1078e112c29785b70b824164360825707c645043d7864f196612942c6838d07220ebc8a983f107de42247ed8013215d454e01691350fb2359c8724cb38dc60ac488784ff196602228a8c2e3229f1ee43d9514585ba45126fec0311bfa0fee21f843b0a6a1b9480f8b630706167c0d383faa29b2ba419c8ad4813f0b8c04f50e984ae1b926fec46100621e2482c83e107be37f42db90e8a2971efc5d24dfd88c21e242db905900620f7c1f083a7058637f416e9149a18a30da6fec2571bfa441a8a2c2e90411450e3d7864f228937ce2ff874d1be538967ee8e2512a122f616e88bca283407c12b86e10dca12943aa513f83460a62739cb99076639ca1b9c37f06e60a1a89dc777162944e63e09146a26f2c046be8ada806311840184c0785da301c6268012a1ef14d487b512b867a2df23c8c7bd0f2143de00d84a721ed44960118b04a1bf16f403550d982fa05fc18950c9811a44e280bcaf501e22a7a7f7c2db2191338e0f28086903f20e46714587908a405a02ec34d222900c63c48031034e1624895805d16c60fee27f801680bb1e2401885892256069c82c8dfd0b8214fc2db858b0b0e133c22586a108fa01741fd8609142e37d427f86e31406449486b43fb8b82069c2d088270bfe28cc00990371fc618c44b5801f0fba299a02ec1a71bfa1b2402e860907f6285c89b80c901fa30da02ec81f104e0d92018c78908f211fc23e852f0b6e170c29f85c120b2114c89f805d00623fbc36090d9011a022c0d1819f221e3cdc04280c905c2435a86cd0590a5e0fec158901f1e6e1e9c8a1835d199a103c0514fef8b6e3fbc0d1913a9fdf0fec80f86470d9500c686c90df0d821ee48a082b1221e37f4252913706a600c42cf8fef065945063dc8df307ca3f8c83c90d2a1b30234045914105ca193c79b90d90f65437e86f82b121d337f476180131bea1b2a6fec255002a193c6fe50df87ca453202ed0590b6e14bc1e386a10d921afc02e87c122921cec1fd81a30332067c091859f0dae451c01190df21d22bd457c8ae1153e) (q (ReplayFast.packedGroup 6 0x47224d5ce1b0d1a1a2c01891c713560ed41d987fb00d620cc42484c317ee285a4d5c0310d16471c5d58e1b07221a342978db708961a8451789f7228a25e400f899713561b1c008896b0c661bac32b8985184e15144b280cb03e60bfa517c0310d16471c2978be7235e2fdc51791c98c8e46b28d7c68b0986421270dc68d0a5e1a2c0188dad100646bc5cb8a8b010e022412b8387196a386c88751af975600c43458dad0d1a14bc1b08db7235e1ed44fb914512f2007c4cb8041007e00cc49189ab0d8e25ac8e4859d1aa21ebc19891b7135947264b5892300660d842c98389191e3da48dbcbc112c946be5d580310d1636b4346852f17ce46bc5fb859d235a1edc3238d519aa21b928d7c59307121b0417591ac97cf1b1c3464bab8d921a36346852f0d1636dc018844b0d422f9c23091c7175646bc8db8c6917ee16742d189a7132e021c4bc801f01120df478e8b610dc626dc3aa897f10361fec8ac51b7945e130c84091c7238217dc8a28ec2a35f1a345d580310d162f9c8e385d91b6e1a848db8c6910062fdc76185f7235d46de3468bab00621a2c5f391c70a5e26048e48bf7236e30728e4c52f13021a345d580310d162f9c8e38db70d42164c4018389237a0bac8dbc5f71d852eae5d580310d162f9c8e384610a5e36dc35091b6a38f3dd42c98870a36f0e448db87a70f5e31a45fb89a7132e010401f896512d60cc40f9895b135931a63d7859318d146de51784c3210246dc39b91c70dc146de51785930bb246dc8e44bab8d1600c45d58dad85d236b25d5c68b00622eac3d783870712095c0a2906988ba01aa5d5cbe70a5e1a2c6db80310d42200c83487370dbe164c4218baaa0d3176483484c30b260e241c582eb04ae285c03591c5837a3ada8e0ca2f0b2621c44c085d91f520e3c12b825d00d605ec8d791c5225146be4d3899712f2007c4d289ab1e3a1c8c8d74fa985d60de40438fa8a37b176460e859307121eac1759025134e007c4d289ab1e3a46f2834cbf70b461b7c83489a7132e26944d58721238146de17582e306f2269c4d289ab1d0a1b843ec91b6a3973c7c0354a2f945e1672438c2e910e147261c791c784ae0ea403551c5834a03228a2c60105d605344f4912897cf2f9c345852f1516095c34680310d960e9c1c38cb5228a1de414343fb8e8a210c1fd4f1d807e01041998339064e26b2346c68b006237d46d586bf0d1a0ba412f80151843052c1c7468d93ee1aec323852f0d1636dc01886a11e3a470c2ec8c210c8e1eac34688030cfa1b7c1da84c300d5308622591c5134e265c00f89a512ca25ac4f781f306861f1c47089b70f3230828e1c52f0d162a2c8ddc3b310053c764fb86bb0d16191c2978db70062112c3508f1d0bb2470c3d587bf0d1a46ec37084c30b26095c035854502f60e228e1c5d92386471617587b2a387269c4cb801f134a25944d589ef23831f648dfc34311c13c765cb89a7132e007c4b2896b13560d0c78e8a3a93ef00c423c89f6a37b27bc8d751bb97ee1b7c4d389a513561c8474291ae84b313ec27f869e8447192c12c8223002946d612981e48adf15bc5634f1d8dd63c744db4db78d1600c416e91b5099e14fc82c83af1b6e22f28dcc2dd074a43128dbc72111c146d6018868b0a5e151407282dd08ba0ebc8d9cddf00d546c60f3865c84b3096400a51af8fb223828cdc737215945267ba8089183b1b7c66d8754945f0df4372468b8d1628bc2e0884b0ff528be34586c10d161b2460e919b05da435c22e868b23360bb41ac8be1145e452429f9059062a07f48d6c087011202144e1519d8f561f2c8ce8281061d469e2158afaa2931174297854501ca01ac06e8c1d05da452450b8e3f1e6d307634586c11839350e1138328983b1a2c364868b233616dc176844b0d4211f48d38857191218bc0df8d43183946ae5d98ef511fd307659c8b05169a2d1c5648adf183a2bca8d4c0b71ef1469e22e868b140e00c4072806b06b22f8442b8e51083e1eac13d830c9a8732b46a191a51fed350e6568b03167e2d145638add15e232cc10b872316e60cd46a151a580e62b6456b8ab315362b2c10b872306760f346a18b72a33b1eac3e583109b2b2acc6a28aca9adf336c4c08d6e85db1a2c6ca86c105d9365634588331b290bb6018868b1dd61ed48cd86c91a5e20fc43c833306b20d4c416882b0c0217fc17685a120b216248ce91a3965a4686589919f8aca2aba8ced19d1fef3fdc5664c1d8dd630728ced19d16662b0c56c81f30361467663289cd11ea1d3c8b18013112225ac51b896485db20b42ff8601105614bc2a282ed22b61b5c3d94c9b85b60d3c88a87b303b228aa176c52f0a8a02ec64d82eca3371b1c3454eeb8f6a20f477551999c721fb28cbc1b506bd465607f8298a3271e643ee8ab715fa2bfc6298ae082370ca408d8330a323395c14c8326a31f2a5c56b518d95fe01cc56c40bf817e00fa85dd0bb169545ce8b9880a930312944c04ce384b6338a8c5c27d0789462603580e51cfd461e71f8596a30b12942fa859699c71b847ef8ce30ea93c4e2fc8f12a3073f7c193518186d6062c09d4f6f8c723dba7ccc36f1f320db28bfc13f00d5427e3ee909ea2bb004c0a1913900d5396e5fe89f48d1711843454ded82e237b24f9c17b13e51a2e297868a969f0b4457746939fb2396c527468b8d16) (ReplayFast.packedGroup 6 0xb6c1ee8f7f2365475612b806aa3a7095c79b8b85135d4746381849f0b7213528e7cc3d12fe1bd482d84bb0139470601d80390d0d432e53483431b1d16ee2dd884d19813f1613a8fc4886713942ac843308d53a6e42c81bf1d3541e6496844e9dff16dc7214e6d8e5a3bfa4eac34313aa1f1a72ad07906552e660348e548b1f03743ad43c98cca0f2438386410ce6163c1dd820317323e022c7c7070c822794372849f0b82432a236caff16e62bb21e4c3c908da163c5a58e6d162a47041a68baea383190416d86650cce46a410182012072127c8de806a9cdb470458249d59f5a26da1e4c58f08da2c1457982d10d421b145a58b4d168e2d0452e8a21152a2b2419e87c716fa26dc1e583c9187a2754392888f14d633fc59749d59682085c19e8b0505a21a843e389b516f60c7c4de898d16fa0f241e58a21152a36c434489d516291dde2cf81731a4511b6236858f0eee2c04362807315b60d2c23687770d8a163c580807315b60b6c32086650cce458c8d48203040240e44d3849f00d60364736446d8eee2bbc59e86c516861c8c350858f16022dcc4ed8d3b1b6227746c689d9187a34fc5a48a8d14aa28648738ac5042e11b480686850d1218e4588846901ea03cc66a886110ba0adc4a08a6b1e8e1d8c3b484bf0a151dde3bb866519fe47228e6c0fd007d47265ad8c36a3530b6c33983110f4e190c32291a88ccf199c3848f6ca38718e43414b5b8a5e2d6a3bbc58f0d8a44843bb91c199fe008a3bbc6a1231a2bf43918ab7159a0d0c3e389b5182e1ddc3f78cff15f146fe0b9859e9f5b23cc61e8a971f5a2f928dec52f01ca46fa794c52f1e511bf60b486fca2930e5c165836a9a4318ec690514186860d1c54d46bd842a1af240cc81905f942de29785b713cd199633280308b1f163c33387091a46051485b914121b342147a450b7828a0b741d790d9071a1b5485b51418b1e348c38481450b8644a684290b70daa129c7fc838d11760f1c1748978a16f14bc2ce508d95ba405619c8af09f530e9c13c83869e930b8c8464f41a0b233da739c74505820aca69cc5ff202916563a187928b1f1a2c2c786410ce6165469c8e7322c63d045cc8f81076a01ac24f8bf722913d06320828122823ea47c04e738c821dd47a44d399ce61fea657c3f107de005245dc2eb1a71165665782031731163e34586a10d8a19048948f410b2a458c4d282eb0a6e053485b88bb183a127c2c7901f034e42228b1c53523913d067a088bb183a127c2c984a7134e0bac8b1858f8b1e0ebc1c45163a03e069c7c951298c820ba47ba825f2386127c25286e103fe01ac3aa8145203e21c27a0cf410a6a14dc4d34f41a39242dc4d345958c821b14345859505ba19cc10182010a5e47247a088bb183a127c2c483af1ec231e48948cff142d3d0682c8a8a8b2b190436286a10b2a22ec60e8589094e163c80f81a71fb644a400a801f0e46458a2c7c8bb183a129c2c9858f0b12127c43891c12379165632086c50d163d048e785350a6e45242528595239a097c43886e1203e1d528e6c5350a6e452425291cca39f1a2c3628f410c82472485b9149239e127c252825f03fe1b84545806b0eaa407c67450b785d605346718b970b3e450480f849f094a01ac85b8012a39f1a2c8e48089239b021c3aa8f48a393129c22486df09fa30728e1cf7504be079425286e1055e1d52668ccd1101946fe82c854899c705346718b96a36f41642a051afa12618a28c8c6250832189a346c9e50d1a081265dc3571975458e2ec80151fc6004c44887d9237e259285bc1a3216d437e17589a69f27004c7c950b782fa0322767c73b1d9d424e2dc90dea04b129439c86de9ecb0f748494a2f87be28ba794c5b70a81386e1a38aae9be70e743f64d51911e239c15e4d0b8bbe26a24cbc36500d525e64cb89ad12f2269c4b2833d216d1a36140838a8d1700c436091c8887f14d400b814b0b3d0bb659e8ac5166a342c56d42238c42108a018c43f0062114c1764031a392386c11184cf0d1611e421f80310f6a3a8c3e680630b82416429f852f08961a3423e84531e5216340a5814d06c23d946f98d5122c646447c68fe31fb62244706896b0066248c5e089ac9e530d847948bd9204a0b8c1758f69005a25ac00f89790066248c8db468b8d8e472221fce1b044647342e1852f235e1a2c00d843b087e167c0a7808d183946be11191af239a00c482c91c304ae2e128d7c223239a46ba346c8bd05ba09d434651cd8d92472611184cf0062114c34585b720b247243d7864f17b2053476151c9a0b2095c874858d1ff1470e2e090591f521ebc3278bd9029a46b28d7d0590062198422d868b1f5343a412b858d094a3ca45ec8fa90715443e84282571b5a08241619085050d3fe6842838a9c37114c70d4f2985d2094c1c74e1b844600c434585891b6e1ebc5f3cbe70dc936de2c58ce3871e2f9e12b9058921f1ee44874bc98bea17e400b4bab85ba0e941ac8387053e107a517c2c10845283e5078ff88447088c21f843b06f91d4e3dd875293ef200c22b8f28935703c45f8468d875e0e1a278c4f109fe1e4a1bec5350b46260466d801684471a34297868b0062386c4d58b970b2e166454591c31792052c1be828104461ed441688310dae440a111c6c9094a1a2c4fb864f0446338a4fbc6c9094a021c88786e10cc2))) (q (q (ReplayFast.packedGroup 6 0x1a2c7948b5b1c0d466e3d5830e9ce70fac7395033a33640cc03551e987da18044174a278a6a289a819c7a7093e40ca8f3c0e11eed0a2e4c68d8d0e4e3eec14587629177095c45d8b851349478e8ad875a9fd73fac16284f30dbd22ee12b88baa3a71f847528edea3a305340444ea58fc23a922e2c5c51951471e4f58b5ca383413482c40318a5e279c0718b5b006241628dac42b165146be5548567161944a6313847d1e51340619c8d00a21f2c9c2b18b0c8793193c0f242d785ae0f2436550ef82ea05dc18750e7961e10ac589489b8a5e226a86fc0ad01a50b5e16b8edb05ae2d2c58a85b71d6e06fc5d74031a09a00c286ac20d214d433e17491b4a197360c28d50c385d20e3279ac1a71e6942461548388a00b0b0439d90049a3b165c68e859aa0c317046604951802e2542809cd830e7639f27d9c3b304ae43a43d7838c9eff2bd41658ace9ed32be41658ad29e73378c2978e23134e1c146c184a720b230d277dc2e307ba39b684291d89c3707b47cc4b7d98ce2df2685c5ad0dea0272672cfbb052e20322ddc5bb0b3d319e37b83991b912ea64778b688a37193c812851b0029150e00e864d2025146e39d9164886714bc2a0442f8c9a129c4f54373893e3dd2176c64d094e4094767843e85af0b5c1b98b0105da1c146c1842f142e008a217d09323890dce17687051b061c0c82c8a17175106160c2861685db339416b8b490fb20f243458ac5166a319c56d81f30a5e386c1768b0100460e5c16585b71a16150c4ed80cb11ea0bfa176c3c905ae319c5628b3515b6386c2198b490fb22cf43198a8d14321a8428d908516560dcc4ed89d91a6e30f41768ed71bb6344402b892d089e10bc45082c7059247641ee8aee9c47378c4d3864d2121386e2ec91e92175378e32782e91bc5342e4078d0b02262c02685c51f23a24214405880f0e420f1c86e91af238e47641608bc921bd338e1758ce298cf1a2c6334c9f8e5a11a43414c679e5247222ddcf75029a269a16bc3c90d4210cc16b8abf0b761ba438087051b062cdc82c8a1715aa0d0c3e389b7187a2a5c5d48afa8b770b5c1e4843318ce17042dd91df1f66479a633c3c905ae2afc3508b370a361f646338ad500460d0c57d87c7136a305c1b983c90d420b5c55f8c6715aa0d0c3e389b5182e146c0118afb166e10cc2ec8d0b0e4238041e3910f16bb41645ae4c6785ae0f2428d868b16b6388a2c7c25521dd0b5e29782d70b821c04345854085af10cc16b87050ef61df46c190590b1e285c0118c6717522bf2633ca1700464164374863317522b347588ab6975305141d48f492251285e82c893f8a5e1de607285448b1f18bc0ba8a0685af0b5c1e486a10a36163c5608b3f0fb21de40118ad715fa0d0c3e389b5182e0dca3bccb270d162d6c2b48aa88b1f1a2c21986a10c66163c3ce90e70fc21f6450e8a91158e1de456e856f06863ac43e389b712fe23cc7ce906105fa0be425e816701211de65ad8e1b127d163e35083c908660b5c345851b0b1e2af43bc8023156e42141b989db18da43841ee82e323b10dce405880f0e420f1c1b9477996b615a454c458f8d420f2416b868b0a36319c2c787c70686297a2c7c0230eae10cc4db89bd136a23cc6278c172196202c4078721078e2ea41b99113159a43541a189bd131a475c31991c1136e25fc64f8c4f187a473c76b87791bb6042c445858f110d0dce219908523b20dcc8878dad0f5e0bac5ae86df094e285a5d4cad315f207cc1a1908523b20dcc1638ba90eb5319e34591c88ef33dfc867458f91da21fc0238efa8a371a2c79442d788660b5c2ec91e9218110ce381849f0a3611742df84d485af176429782d70e0a41647a08faf0a890b5e2ec91e905ae1f6486142d78bb247a416b8f3915790b5e34585d923d21a8416b89db18da1f1c1a191c914bd0b5e34583c90bb247a435082d70f8e0ccc1a1843323924022219c5d923d2421468587210eea1de440683c7083d0b5e3458633079217648f486a10ae626dc4de89b512fe30f44c68c9f2382475c7b4858f101230fc3418d4521863b5c8e782d714fa177c53a42d789ca064c03e8893124224cc1eb843316fa227c2f982d719a9163e31989bd131a47044db897f193e313c61e880d0b1e008c86a90cb159a2be476b8ddb0bc639b22c7c80d0e4226f44c691d70c6647044db897f193e17645ad858f0b42416413190c318ce29f46c3c56914c1319e6338c3d239e1fb46c385e316d62e1c3ac90cf8ad22a7a6c3caf907362e1c6c38b6a9ed317648428d0b0e4220346a283c723b20b8c4398f689a1742142ec8d0b06e62d7416182571e6e441a1b9d08520b2478c88782c306e5163e67b8f8b0b1e1d6c8b090ce9a1717641d782dd23c63e2c5cb8b5d1e6e342c8e951e3a0b2095c8f186e2a3d316dc42c8e429f6742047d951e780462bea8f2c0131f19136e26d8682a3c716341c651e180462be28efccd310053dfe3ec89b7136a25fc61e91cf182e3b5c3ac8ca71d8e203a5bec7591d8d24fe4a98f7f078e2df4578450d927e14328eecd83132d254e5f082dd12a62dd28edc73b05820f7c8028422a3b30e244a9c387028a4752147c7e112a50a361478e01051a0a5c11f51d18e061a2c8e84a278c9a289a8ebc2150e5e3eea8d9c4bf0cad46be28f8859235e1c141b251af80d606f48d74f7f97c2) (ReplayFast.packedGroup 6 0x1f5a05dc0bb1cbe043a182c2171021043e05d8305021e199460387b50a5e19043d990970ef9043e18280bb021e2cfc7c68b3b15fa2ef4603c3051be202ea182d1a71f1a043c5a08afd060a01cc56b4bbd96622b5c5608a5b212e0cd4575477d8a5e1ed441f8ea310521df41f583ed0e9a170c00a8c0688ff0cd41a08a9c821f02ec36380bb021e3e3489490d720663e3408780bb2252435c5de9144825711fc0954bbd9f1a043c05d912921ae45dc375918d1fee1f748a38cad0c6602ec3da86a1107e21e46978ea310520ccc1e3912d0e4216845de8397138a1fc455a8a99139a34fc5374bbd995a2acc5658d95177a32628c6c0bb1f1a043c894909721ad45de319852f0d422bfc5878ac315b207cc165883f212e21e46978ea315da2aac19983c7235544b6878912ca28f2b3c55c886715c53fae19a8a5a9edb46345a34f3b968a1c8c5a64df996661c8c59c4b99811a451a4d6c4d30e3d25863758866821f14bc08786650a82043c33290590cbf080c796410f8cbe02ec7c683050f6a14bc35086071732112c345845d08a611fc374871f050a0a0c0878d57135e25ac4b2897b12c226b43198657067603c416882171e7625f25ccc7b50a5e181c7948b5b0a82151c02485bf01ba257487b8df892bb010c044895c8cc745dc59c43059f1a14bc05d83050d161174229871f050a0a0c6ab91ad05be181c3e58f6c860b3e3405d852f1e522d6c2a08547009216fc82c80dd060a1e9c3d587cb0cc60c347b682771fd6458c3728485094a11da331c28303fa458c8d643058a5e151c06e854120b23ca430391ad0c9a38dc87b84a722c60c0c182859f04fe36a420e465f8a5e02ec1a782db2366199432f8b99236d197e331865f235146ce05d8c9b8a5e326a882c0152209469e36380baa327041c0644da19b421fa281bd037160940ce3da883f1d4620a43a69032a28b1ed441f8ea310520fac1f6874d12f3004c4bc5097907e337281bd1a715fd3e3636480ba821f038c1ad810e9e7315945534c9b8f72326a765c1d30081326e1a7860705b6326c3d98f790c9a02da68ec9cd1b91126604680670b72126468e427b84f60a042114d938a5e17046c94de5866a2b6a40fc5971bca167a0ffc0f106760c7a05dcf3905ae207c29780bb1e72199416b8ecb1f162ddc2cc8597093e3e343a78f93029204fc0ff4f8d9e7219948df4ecb81763ce433282d71d962c045a4874d0e9e3e4c1f68ac50b42416479681e7050209ec1018adb03620ccc1a0841d036a2ab2765cf390c8219948cb41ff934e01ac0ff8f2c97632ec45234e2387d60fb47c94df78e3a07fc3394823811a006c250814f0b3d02ee29788230176165c366868b086502ee2e080ba942f12ec8d9486995aa18cc56b4823817614bc2e08599225a3e2c2cb813f093e1c348b0477b908a33723bbc8451d9502ee05d8cff1e710bb63a68df681773b2416b8f390cca1904176874d0e9e1c8403186a10ef602ec3de8815104645148c989b7187a471c3398a030dca127c74987770406285a3bbc52f10d2388c3f640bb8e9a1d3c3bd87770a5e190439087b3212e45148c989b7187a471c33981d7010a02ec2a347778a5e1ddc3858f2d13ab09d45c2477b8c821dec81b801320b23e3479689d5040622428e3c6e91a461b343f4813f0b42166a3bbc4a71f161ddc2a151bf8c8246fa176cf3905ae199417688310f4e19948dfc52f16ae465e2e190591a463cb413a86e085db1df42e182eca2f712944f542ed9a460bb28abc7bd07d220c28a4c4a5148d379e00980151bce25aa5d8c49f176145163e391c914be0ce48ab51298b6e30a48bd8195225140ce1f583ed1fc53d5e2b18af49e73018c3654ecf8e8a0fac4174ce387ee338c0424e238722381c2119197083d381e4488397206d27ce3ee91488efb33dc3ad819f21f11dee8f78cf685db190480f86e1140619ca031c9f30efa0b5c1768c7f00c61dec6c1814523d5018e12e874507ea3b3c03186e29a7331fc3a283f51e7245141758db685db1df416b89f305da338c6bd877b0eea388a176c77d05ae27cc1fa83f71f261d0c1768d391eae1e9c25291f3237e2dda2ddc4a5238d0bb616b877d13e60fd41fb8f930ef640943d684a505da16ea4f9c77d05ae210c7038d7b18fe0b5c421874510561e9c1608a3313e6360c89c903290cf0b441cb88669c0f1df416b83ed07d63e4c4218c7f1c0e34e43d391f39b064092525c9b516f626f44c689b7067a085c1688a4a8b231ef42c851e9868628da4bcc015002e25aa3bfc3f910551df616b873712f21dec3bf877d1b061c0c8f991e907c629fc84287ab23b147ce2fb85bd23e306f431551e985ae47a470385ff0b8647b41f589f38a5e27cc2a251ed8026005c8b64e078b86381a8f5c9e90f56349a8eec3f51bc6021a7f2c7bd1fc9381e2978599027e44b24bcc2d70e6e1a2c421897923e20f8c8f5843292f314bc3458e0712f21502897c013206e22447c6896b072e20024bcc2d7108647b439b91e90a3616dc2e1905923ba14544bc8589146645ac326912e92f347a466e882f078e0fac87b8978a3e32d7441482571ec547be87c875aa3d741642c5825723d547b6033806920650df632684a706f947ae37087af071d25e6009897880c71e9c63480629c0f14bc7038d830b861de28dec0652379285e50b806a9c0f)) (q (ReplayFast.packedGroup 6 0x11dc2414ea388663a8c915c0c5186d3a8e2df852f0a8e035c915874f1466193c751515f80ce0194523871f094e457a8ffc6bb0c7e47fa79ec2011e79308e61187c692bb005c4ae523195ba256c578522b8c0217fc642801512b933c63dd922b19e1208e4118b3ea45f11c4224522d95b21abc56a522b8c92192c0434cdfa42e2d721fcc7bd07f1208e59d8ad715fa43b459843cf9e6e14bc04784a51046022437183cf01ba280c66f51619f16165c2cc849f027e360c8b052298292167a2ddc74d094a2f542dd4d7d952e35f437485a10dbe3e2c2cc849f22c146ee2e0870f237529ae4478a6aa43f0d341954d939072364a8e8c0e306292f1e3de8bc6a31710848c58424a0432cdc56e8eb1158d3f663a387bb1b6a191c82c917b20420fb47ec51c1968a1abc59b502187d640828c1c8371b25418641a90609fd72cd45a48ac516022bbc7f58adaa12f1eec2ff86011fb13d7e8428386875b0b7445e83ad04ea0e32775cc5109913a8e29785410a8e16fc51980d70c9a257270acda706610fe61fc8830990b17fc30080168b7714bc2dd4c559a6e318a2ddc5ff0e9a12942dd859f0c9a4742626c6b114cd2f6e320902e977b1c2c33749af81ae151a4d4c52f13ce038c1ad91c106b62d6c34587d492f71594571475395ea159454f400d801a226a062c83f1d4603143a9897b002e004c72b8015243d25ee2ff8c848ea70fac3a940c5907e1ed44d780c51d4620fc3da8d29002503160628bbd1d4621e441f87b50c9e193469489a9011225ec2b28fdc977b16dc2fb8eeb1ebe2f6a062c7b5107e3a8c0628d29002a26be2ff8c54818b1ed429787b31d4620fc4d780c51a52004c2ff8c4c935f3a8c3da852f135e17fc04484a11c2a3fca4d7c7b50a5e1ecc2be8ea310f220fc84b8e791a52005c7ed8fe312ca3af443c8e9f002e26bc07882c70676085c18f88ff12fe2ef436389791bce37c46aa8890977b20fc5de50979d4620fc3da909707d20d4c4158e352305489e3da83e906a63a62751c83f0c020fb4751522590921f3a911c535094e3fca910c74b0dcd208e2cf859702e6208a90fc0430c4548761ad89b88083191c0204d678fb2359c405521b89f613fc34b4f31854e0aac34c4c07980e3cc290bc2570e0a1b8268bc4a50e922f5227ac4f909ea345a129c25307191a7690b8c8117a21a62020c04100861a7290ccad505922ba2716c4711c59485e34e8fdf0d2d4636603918ca42b48145575213872248463ec880f194b32946e4520f8f561e9c12e8d9ea41b2bec57e8b0515fe10ac58140a386ba06fc051520b837a0602904c64104ae348c3724d7186ba35c2903c7d919a1439e8738b0ca40b2aa4555842b154d480e8498a8aa40301fc1c651ff8ce20a0c33651fd95e641ac57551bf811602348df51fb87c620b289ecc6522790c1659f8b4d158e2bc459b8f3b19660c12803cad715be2b748038ad4a3f3019c032871ea3ef28345248a81171105e642581789fa319147e85091a1220e327e0c2e91f811326244848709920b127b0c281041536161408f6082c7058c3f6417982f2361287fc4a521fe16728fac35d144943ae06a80fb0191338e87d801521d6338a5e6c71f135a2f325fbc64105ba080483b49a597ee26928f7c6730d1619ba8f5c2e30651470e23391c2a3cf1b0c32a51dd87ee20b28ebc2c91141471e1fb8ce2a1f743ec175814d13d1338e0a588710116180467191bf894e10fa87dc74f04ba43ec32691b7894e1b9a8dac80f10160f1c3908de29f4319347d051b38d8e1f5a873d0e7161541ae8358af0a3571f743f08b4c9d2b1f841688e948cab190432a51a986b21f52087c6c910aa043a8d3c2af1055465e3638bf997f21f3a8c6c0491f112fe65fc87d69a530fac694517786ba1fca8aec2ef004513a626682c489bb13a426e8766a2b3210439b90e58a3e1e3285ac6ef03ea2f7a010c6a700413d1e3e88f46a163201c87242ed82920bb20aac01902a9354614c8d5081871f7c0614969909225a2850c60d02ad05e60bc8dc2a00b0ee48024fb38e1e3eca68bc7bf1a2d141e42690a11afe141a837c31d01ea03cc8584fff8fbe3ffa010cead0041287e7568a1ea0af005c8ac4f478fba3d1a525c6ad1495366e7568d9a92bb00f44ae42ed85da45720aad06f02a9354672b90b48227201c089428b8d460a2a4e1c0991aa11fe600b89c282f31fe40bc4ba18daa2e82825c06920ad4016032904a950f1a94543405985de01626f3c0171bcd187630e9004a28f19048cb4bab87be2eaa8a2c6a723ad43f60d390fc985f1f7c6174e2d803a38b2807c859201d01461658050a203170c8f3501380ca404a87dc74f23b91dde2fe87769a871efc6a147198e3243ea84fc2cb213d43de87b8f8a99731f7465c50678a66419a68bc64b1a2d407631f901c9faf14cc7eb50438a5e410a810c7bb204138ee3278e3a9d9f210c7674df78c8a37da845c34b2201399e16f8e6694f7214453d4827904e422a50dc43b143501fe142807ea25b1c945b5512981523e62819c8570fad34162948d049ee708047b943238cfe0c8a7c6c35b0fad3b9606a830e8ccb336c3324c998f721f52603c8571dc92ef63da87ce902318cc47f89031a7e24f44c689db0a4e14a464f8c931b162dba3becb2d164a2c9c8da8b2e8ccb280c37244cb89a6132c3cb410f86b2) (ReplayFast.packedGroup 6 0x13fc316482386b239ba40fc6c720a120761dd884b0ff9206e42487fd0ff6205e2e78cd28eff1594558469395ee2a5c56840519602014456d468b903620740d4454393aa150a300c9cd0fd517fe101866e8bef005c88245c58f7a0fcc41645bb866e058a1e7c727079d164e4218d7a88f3076c1144433842e0912207c7bb0e7a210c41443f98c9628aa1e7c21b1f750f0e16d80ff243d0bb61358b4319e22cca135ce2b04d62b120fbc1f706350ace3a783f881cf107c212908517c20a140bb83c4818b1ef43bf406381ce018c2fb88411dfd018e0738737018a018c15985c320b2360c42182ec856714bc5bb80c507860acc073873722c247b47c943c385663b3c07342ed85861e3a159c6010bfe03141598c7f190a45ba159c0e707860acc062852f22a90ace07382b305da0f0e82c858920250ace1598453018a18042ff916f18fd0bb607382b308a618040628c3720ce44048658086856718042ff80c501ce1cdc83082b30866416452791470b1210bc8098c7f225e3f8a159c5ff018a039c69c90fb19c625746428d96842741943e3414f91fe2fc2031c6bf00c505266558d8081f729a46c78a6481cf039c2fb8c2901f602e450340fb8a5e039c2fb85b70b2e127c61480fb0a8a053c87c83e312a503ee07385f7185233fc8c1852f0b6e2ddc7c580fb018a052407385f70b6e30a40a7c195108a18a20a4c8911cae25e47c98fe3002a379c02186231fb618cc758896481f7022c3a7814f010e193c8af40e7818a14bc073846108ba03ec10982b305c21e046be83c305da0f3c0a490eb186d0f3e0098dff0e9a0f3c82c42ed81ce118422e80fb0566084c3c083c30e9e0bb43d3923487870f0c38f42b381ce084c23c80fb08ba114c29782b3081e0214751864f05be09540fe90cc881f039c07d82130566031422985bb22da3e4a159c45308ba364c2dd84610a5e022c87d874f010e459416f871f050a0a0c50783130a7e1662109c0fb01ce1174230852f0bfe1804109801905c20374009874f221a0acc8338e4b0192164c0a1806b1cfa0f0e14282831aad0ace82c85891fe639f2109c6010bfe039c22980c5042645b463f421381ce114c22e80fb042618042ff84610a5e1d3c04391650c9e181c527871f04fe0a148af8817104a279c0e08422842714bc2e091df0b8a0f0c40b860681f728cc345852f056603ec8ab82130e9a1b5c914801281f70acc06280e7146611e422584610d261a2c6be8b6716aa14bc07d87210e9a004c0a485990b4243844db89bd12fe30f44c68c65104503ee1598693018a039c519868b186e35f422e852f2202419c06b806b01f61e9c418882907da10242078013024a129440f40fb88ba11848bd8a470026163407d8fd70f560fb441842b3818a0acc61b42ed85da44e47a042b381ce1d3c22e8a33246a1e9c8ab84790d160064880806b04a244e4116827f07d60aca6bed0fb12b911e629787bb1fb236d4323874716ee43c423c4cf18d662b0a23ccc810d3a11e434f4a33818a30dc06280e708c21a4c2ff868b0c02004c3a790fb08ba112c880906700d6162c2c48a3304a245ac31887af0c8e1ba413f8fd716aa2d9c07480fd195a0fac159820d19e235f48a68657176a273c52f8a97202935f63e389b7136a25fc5bd8657063e2ba2678cf5715f11a4e062868b0b82419c61b468b8d161a4c2ddc52f0b763fb2349c0c5186e14bc07384531c4a02147b38cf1238e1a2c34980c51af92d9e5a18b3516921bac5b34ea3a2fe3d026bec46116aa1174225852f220201ac7f590e1136e26f44bf8c3d131a208c6be87211d86032c7bb85a118cb3a8c3198d950cb607cc889856f18ca2b0a761d0e1136e23cc6568ec322ce2b52761d0e1137a26344db897f1d0a32b43198d950cb6056c88983970add35f63278f370dd2416c56a8afb1afa2cda712d22b01ce1174880806b018a1184678868b0d262d54229844b0a5e389405d8eeb007a193c00a8f671fd644e487086e9136e25fc61e882320b62d42712d0fb19c63892678c68b1b251a4e229852f0f763f646da86470e8e2ddc878869d08f21a4a345c0c501ce114c915868b1d86293e30085ff0c9e00543a78a328d170314073844b08c2114c527868b19e22d5430085ff08ba14bc8808f7700d6032c82a8eeb007a193c00a8f671fd644e48708e850dd226dc4bf8c3d1046416c56a8afb00a22cda82ac0e7018a11842298a4f0d952d9e5a18adb16022cd45a48b3d16ce23f2678c5ff21f6338c6cb8c7e8d1703140738c370b82114c52786010bfe440438687fb0d16206c77591650079293e30085ff0f76191c3a38693212e293c23c8cf09fe701fc82a40e781ce03148e449af966e325459f42138f7a084a073c0c50a5e039c4d78c3692bb16ec8e3801281cf14bc4ae80e69ecf1ef47e34ea396662bec6328b3693572c4c5578add15e20d144d5495d9d4610cc9118fd90b8216fc82c80c50a5e151c4ae80bb17b63d9c7f6c08d094a3fca7b3cb5501760b147c484830232047c23284771ece007425390f7045627ac19387211fd643844de910f16a226347f64feb9fd62d0a8b3cafb166e0e5c8b3495d8b76338c8e3895ca4473f642df808f21f60b1405d9223003648ca91ac3eb1061488e047808b21f6488c29780e6a44702ec29785470906035c9118476829f022c87d814ea467)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3434b49a7833e10724bcc13f0b391d063a0873f00211c4e5658ab31d0a085c6b442598c8e1cfc42187bb1a1e29fc27b82590e262f4a4b5c4731c9d25463238c029247018c58348f98c8e36fa468cb491ace2d2a448c6b1158d223613980a090f716a43f848678d8a40ba3fcc1d304511f2682c89e6801f07b4002800f05f2059c75c47c5a0b2478a3bfc03700722fc451a46bd90160a6c407462391ba218409b8f988c1f1ed43bb883d1a52315c00845f79d4a2b2a29ecaf317d62b8a272c359206513263d48f8d13ce038c8ce904686131b1c0178461103e3d0c7a2848b0c3e2d5c2a587ad061111de32087070ff619b426788d0888b2bb457486a315d510d63de882a82a7054c1ac830f01ca10d20a9c4e50cee054c072853d00d2037468482c508ee0214222830d050601243fe8f891bfe38c2222c67702a60374072853d00d20b1423b80851e8a13247c484450f961eca23bcd09003a07f423b8049061a1214244853f0f9a1ffa272c67702a6039429e80dd09ca02140fe8359061914f65c7806b100614e6268854089cb19dc0a980e51a12114c2378541171e1324186828300921ff424387c91c6d13262298f45090e1f346f041539a12021c18783131e1e15142a38f45171e1754229904b03fa1f340428eeb011a054c8c944ad971e151214cc77f165d021e4258086824f15042a284d11f5d022612b8b8e810f0ec43ff80890b82021a044c3b10ffe049c16e80191bc201943e2408787621ff43ff82dd139609e45c740858112021c042801084e30b741d88a231ef506ee60b89110311049e1d88bf282471bac6dc409185fa0be40b382710121020e19e82171505010e653872d09ca1a22020c7070c8212b201ec9b516f6085c19e89bd131a1ab434287a1063e0c6c0c786390d1230fc62780f101e6335442e887b0d7900ce63f8b9b1af9005644688f880271b0c65e401180263a7c01985f722ee0042009c0330bee004c00a801700223f74021803d0aca007c4a840338eae004400a80170026010c01e8083024600cc3e6848709924894230883d00821fe2019c7570106048c0088017002a004c7a18d4b12d647947ed81271fc646b46f38011002e00540098923006637c41a988911d7a219c5e0412780221d5c04181231fba25a44a88565199a3a7a091c011002a005c0098043007a207c3db87cb0f6a13244b487f881071d5c00889b9005e34bc27587f8805f207c512401f8d923282008c0830f621ea400a8013002e425c00f8f93134e00f414c8fdd1b2e159c74f852f1d5200bc00890890bce27bc3ef880b13b631b43e383331aa2049c0718890805f03840dd812280233e4c00a8013002e425c0418d971fba159c74f803d0086259429787b10f52269c14c815100d614e4242802f1fc6004462381228023005c00a80130196038c4488d510022056c1c88bb71c0d00be30785cb050a00ba29cc0150026005c00f8043007a0a6472b844b08c214e429e896b024e0ccc5af89b712fe188c82b870d005d259628c8e3281073e4c4b280150026005c84b801f134e010c01e82991fba365c2b38e9f1dce22443e381bf136e4794094812312fe23cc1a880cb01c23af404182c9090a0bf428c81e703e601ac79689789dcf005c00a801313ce42dc07185a10b963aa42a38fe30fb6118442f896a8107112c230808312d5259600a8017002625941998015002e004c01e8299068e3a7c7738128a12f3e4c84b90cb1f26005c00a80131b2e005400b8013008600f4866851f090943368668e9f0ace3f72866cfdb002e0054009803d053243ac866853d21c143ae00a8017002600f414c853f21c306fc09150cd8896005c00a801313ce2244362896b23ca0d0c0f98f9d176a26f486650cb9f26005400b8013008600f4244851f1b2d269e00a80170026432c4d38fdb12d61a9c4b250cb802a005c00980430d4200f486549a7802a005c00990e1134e1edc35080170026005402050e18026005400b80430d4200f484b8487003e1abc2308978a19b1f1c3508015002e004c021803d0d4a25e4865c461090d425e00a80170026010c01e8d970a3e1afc244506788c21b1432a506180ca095c824501b8f4e1c2c80d50558a8216242244daf8b9236ba80ac04909153bc63d587a901ca3bc265dc33d068e2bcc55882db19753fce0cd8544988331043e34fed8a62116c2a48feb80fe19ca4d2c37d13493f6653c806315293f5e2ef85db15e6018c5724fcf89a230927b3c06b098a150268ec9f11a393d5e03285d69dff0e446b34ecf969a17745904e659cca2d32765cb09162616945834ec38aca2a8a751ce1d160d39f63db91a89c4b41045a68f3b101518962fa85130c4911e6798847884a70ba41294dff888a440a68fca271a3e10ba6c9c7fd0ffe1c3c5c74d7d8ffe35ee3878d7e9af32bcc5a0821717e1355e101806a9a73079c1804cf183e61ac437589f0930b0b244be898516f623646138bf10486043417e4ce390aa31ca642cb29164e2c5c2af8d79165d31fe3fe87fb076635fa632c2db06aa1ee46328019003a342476080e306223b2c6bb4c658ca20b6c1aa80e3145530a622e854a96ef06943024b678f5e1ec42244a4f963210ac58e460988de181630280630c1128ce237848485af018c16b4a0fa1ce2c524eac345059e3f3a4aec1e70cca18c432d482589e6) (q (ReplayFast.packedGroup 6 0xbc5998063168e2cec0858a8914a22b0c4ec898911fe234c10b83350d4e31948a280430322391a067c35d0b662cec52880cf15da0a9c1648d2f168e1f7c4238ac323661f5c19a8b330d422c3c31981f30a4a1e9449e8f4f184e417c73b484786ba211c0178b32908f212c5a2885716521694153835d021616cc59d80cf15da34bc5a387df05922a245288a150c662b0c19a86a703e6328c1ce839f1cee25fc61e88f3127a344400788469cef1a9c10b88d311fe26244ec823f0322451402189c298cb085c19a86a71ced0a9e1ae802f06ba34bc5a380cf15da16cc59d8ad9166618cc40e8b451faa40dc16e83a5200a15cc1538fc51dca31927eac2d1079a030c5874c65874a2e745f98150854f038c18840cf9faa2ccc43c80cf18ca2b62067cfd50b660bbc1ae87b9183e2d143ed8b47161e14942f380cf1652434c2d283dd05c60ca407e8e37010a076c8da82a713b141ce2bf857b02ba10b45c04d9393b2203a07ec01901fa3de21d9cd9307662e6c5c787fa8e6301dc03c87309e9f0b240f98f4e9947328c17c4fd787721072788c1a70d3937165738fd715c51c766e28b8f0e3a3c42156c2ad045d3c361e68f0ca0af0b0c13b8f34a09712343324ff5856200427f1d21515613f7654d8ab100e62a7a78ec74d0e9e004275cc13d071d25a64b487d29c6b0cac1948e35003208aa74cc01101fe0f9c74c4d13834a344a208c6c9082138f6571852515c9356658a852516452f3e2d08e3c908f3c0444344118e021042064c0c90109132e00886050e8a2f3a080c3ed084500fe080803e8823211c3fd87fd1ab2132c42384110fad35664238c250ff9328658685e716351be637c8b18846b1ed441f823487630b741d88e2f071a02e40b782708a1f0fb4008450185820fac21242a78fb630f449287ed0afe0e44096838a8543134c03f8eb8844339d4559834515323a1419981bf0542214442c8845158e2b0c7f18ac900e62adc21a83a9074e08843d487bf158210ac7038abe84432acc1998e85068a0a8442c8845159201cc55b8fe315320b8c0df8435074e42141d48d631ab20ca407e82a702a214041718fa104411406849850f0bea189a153c38f03b60a9c1158f1d0022191c83984750936143c650850109a214c4726443585c6107421a8273070d10d617180a1053e0e1a150ca99037e2acc7ee8fe3084a10847f1827d01423c141508ff5086a2b227facfe300e62adc171920f06513f8e1f483dd159201cc55b4fdd953206fc7c68f93208e0b0c213842500fe0f9c008851709e218b27c9c1bf1d6d3e3616090a2997b1ef466e87771979073631d893d039a1a1a6f0c85110093676874906109f2286a40ec84b077638f440e8de10e1e367265ec5fb0021206e424881b197a0a1472c4e299e7e15ea22cc45900d50b8616f82e10109036606c80848bfb17ec2fe40138c82004a6cec17d06b238a22fec5fd00210bae17580849b2b214c5fc4d53943613e43704cd18e721cec0084bbf9b3a168a4e2c6650ce5226644c87e889b71a8c39284db0ec1240e319863704391dbe19a8bbe889b21842268b868edb1bfc38187010dd21c8439d86cf0e721cd43b787730d9a1cdc008819f03321db41f389c5166e2cfc4818add15e22cfc59b8199078e109c1998ac7177f0b246aa8d531759240e3198af1169a2e745818ac70d4e35144c6842706b2240c0418b48973b0b741c649c58e6e1cd438086ff0d9a1cec39c80110e061db41f381990ee61dbc39083c7138a2ce45a08af30c66109c1998b9d160a0b4456486a7177d2e7639d8739176d284e7588ac8938b1cdc39a87011b061bfc366873b0e720044381876d07ce3e340cc87730ede1c8437483c707c2109c6688cad173a284c37489c5152e2b524e2c3330e421ba46ca86a7138936563748a97156527163198f931b2a0e5c4e24f93931226444798905175a387a5cec33315f62b845668b9d16020d747fa8ab7153e1a9c6aa821713092e763528b9c99a31f6439086e9078e33440cc819f0b4203940c04f8d83321dcc3b78721078e2cc41f084270666284c7c6835915822cf43598b9d973a38027c6cafd0dd2463a509c9c7182e38023b6c199034e1dbc3b687210dd201fc86d8a1307ce3e341fe87d69f1f14945894f8da0820e441e38be1210a3e3c3f58b4d16422d245968b37167e2bc456e85dd06723e327c7c9cd138e31b460b880d0cc62d2c5a086a5224d3e3635288e09e8b1eb4796c6e109f21b92263c6e10dce131c2544f218a8a3bce267854680c30fbc0304ca986ba307a457cab1115e2cba40bcca9102e3962775c72317d53b9e3a680109d7b17746b24eb987123ea40b9806a81b7036c0424ea98a82151422e8fc3210a0e22535c5e314d52e5e7c58b97010938967128b3e869f1ee416d834f1ef2022c0d1822b121d3a9687781c0985714d46154e9f84be430a72bc5a5113236e2727c85923e138ce31c8ef29b47368c5554dff8d7637fa703d0471e4137fe6a8909a9bcf118c0354d9781ca35f62e685449aa314cc298808504023e3a65ecd7f1951328683986df1b56126c008446d88da2d1a511ca231631272e32384c72052272a62bcb39164a177458c4c479d5a2832601c7ab06192fce1f083868b8f1d243a580108553171c1548bb787c2004229bc5370a6a0212511c6af163927be3d885409397) (ReplayFast.packedGroup 6 0x122c24384ef09d102063db8080a33b1f7c39485eb11c13fb63d78fed05c1466e5c783c123351d4e3228752a33717545c7871b0406466c18987af05c2116c339519b971e080c2ea871b0a7e19cc6fb87529be716946f950fb8bfa43ea8c9c8490065463e2d58886a25b1c9c896513f856244fa8c1c82b10520fd42fe517f905203142fe447f88fe2a6c19d8acaa2df201c01149b38c8e0b8c8a88dab02a23dd412f84f5195e004485589b2a2db35cc5f5516b9f86151a8b3c34d1a05444e16481f31cee24f42918e46a06f411c7214dd98b563762819c5170b29405e4208d271fc317f44144595908616526a0cd4113053f6e161904687cb0f941f380109cab0b6c72a4fb590b22f84210841f037a0b0c0354ec58bfa20ba6f5c6bf0a2a1e3239ec8430e7a0f8c6f54d719ae2067400c4d71817e067400d4a6f967e1f6456b8bdb1d8a29bc38f89ad09a21ea42a04a6f99422c3460687a70f5245443d58065050a09e47d4838d17e60f1c084801b0032203c05c89db1ae234fc5378aa89d8b2f6c3d587a91e5216dc26891850e3e0a1413c91d917e60f7c7ed4dcf8f4e3b12676c1b702011c5638a8d809907329c3968cec98bb3f841944bcf83da196a54fc3390592064251cc2c906720e7c6e78c4093fb18cc4bf8c3d127a318c17a87ea8d47176431644b586a640ca086c4eb19061a8c3db810d0d7230ec80b8c5d00921ae42308487091611cc274410d8d461edc0868ce315fd043657d8c5d156e444c81b8ae1195a1ac480b8a9f18ba2b341a08b030dd6458c5e786a30f6e27f45388a390fd2328c4e6839d073e34dc47a865d0cb20bf431880cd021a3a3c1068b69096a36843908fb4a06f1a8c815c3531371405e2d986a298bb0d6462e4ff7a08e152a7e7c721240d31764dc86a28347068c0814bcf98ba2f3a7a1c60701092f3e5e78aff1907346c3514bcf99062c0c4258bce99072be42d28af70a5e2adc3ab85a10d4626e45ab85450a820ccc1a9835915f63fc4065844b159a32b488986b119063c6a728c1d30409317682f86a2986317bc62e4be98d562eb43d08d448d472f6c35149698d8e3272437c6c317d113a623084e9058a327433a8069205520f623091e69023207c7a147538c860212351c6a30f6a2bec57e8ab70ea62be441e886f12d22c0c6448e5115c22b344088ff692d320f43da896890df21e435147538d4621e43a94811866a085c80b8bf111fe31cc3d48e468d472adc43786a315f230c45828afb15fa214c36487d70666147c57082170d4e2bd4208916313fa29c48bb8c0709ca405c2328acd195a20445f846a398622b8457a8afb10de10448b18afd156e1a9c10b8fcf1a76324c2b2854f0d462a7a7e7cb0510de30c455b8ae10822458c581875715fa2bec51c89cd19c61fcc3d4833306b22b3465691131c8e23bc73b4c31a21621be57e903709d62c0a097c12f10dd1ffe42489688ff721242e587a90a821ffc7e787fa8d472c1457d863322ee2bfc81b86a30e462c0c425881d1d822b846568c31156d19fe3d0867f063d45960df83510849458e581909700c6382a5c4d1cf150e2e228afcf590cb2195c0f6844ca2af151430c80d6a2ab0ab48d3822e9bd320cc6f4514d82a21eca839c02520e5261619d89849a431e8469044db8c66136a4d2c0631349415629a90549177018c45d50cb80c6458a6b7c0631add1f1629787c4a16b1f0c0894ea780c63072602c2d1180934ce35190b485bf0b7c86548f98e6a23e23e4c52f0f910f3e35183ce96e314d45b8487390e60baa030c2e300c114ce3a38d3285cf018c75341518a620b9a06ec2e502a1021606e8084828305040424147828e021206bc0d70109035606a8084829b053404240bd817a0212173c533010902e605c808482a30b9c04240a5814a021200dc01b02a1006600c81508207006408151479a463d12701cb611c061f1a897c70716262f6c5a4912f2273159c557512f8e0e2f6c5a491271d910ace047808b0c0a0aca893cc091a45443e4228cbd9fca32f2604c0e10b9a3022712cecf1c4944161758cbe82ef2b440398af682db05dc0b68e9ea2072fac55c5101819e2aaa5edc6c7103e11845ed91f50092110a87dd1dd0021143e41f87b51a5220a4416874d0a1d43de27b8a1aa1df20fc5fd50eb8aca2a6a870c6c708c20124082c44317b503060608104a1b7032c866c5a10a953a4e2d08e92a19708040f250c38e9e17f2749ce0b0fd138467088e370109043669f88d50676090c086831e884f109c7498420a1471c2c297905916ad2efe8498bbe9b7739a415b8dba8287050c0425097a35638e4581505f90ae352a81ec871210e2f527eac6e9094e1b54175838f071a0f1c9094ef99a460514385852f20b2167425386d505d60e34859886285d70ba41754d39872234e2138c1bf0c4d05f60be8b8f0b82037413a82709c1b18342ed8e0d21793b963d387af065a077c7bc4e9385463a4a75ecb450fb640f4706c06316390a9e071805c81fb169475e40cf8b660d740678b1d00c614bc0178847054e2bb43dc8c89183e435c171915101fa3832153c0cf163a16cc1ae802f1666211c56c8b3b0a5e0a9c5618e47859218cc19a86a71df10a9e0678b1d108e2b64164806322020a9c5a387e1207a2bfc3868dc2908f14bc1ae87c91352038c1db919a854f0d742d980cf163a))) (q (ReplayFast.packedGroup 6 0x79c5fe883f17f22fd43078653121630f43ee8361152e1fb413785a1097e3b8c445886d0a96151446388b70cc2148c3d88151127a455407b81e504920dac1b7818b015204ec6078a451ede2c9a148c1e90f6a00820f4c07302ae2e0c329890b11e61f741cb82cb05de32248bb847f17ca0bec0f380cb140e230c51b857916320a445248e1f1b320f340f489f28af31b0c43787a70f5235f45eb42919c66004c59841e991e632248bb847f05f602a40ae81e90196079c5fe8c3d110621942d488df0fe21ba41198291052a0c6c69f89db102615e449e86311d76281c37c48c391e60e5c165847f05f62f945fe8653121630f43ee8ab5153228b45608abb1b320f340668e3313e609940e38ebf10ba16a446187f10dea07e223fc2ef08fe2ad419b8a98a17f286c2a04bab8c8e218a329d0bf151a23cc5d588550ca62f9453281f310222a025d5d0bf151a30f45448bab14da2a2485f8a8d11e630f41cb8361152e1ba43758a810c8243f45f281e723de29e40398c0f152a183c53e51358f52151287ec33514c92eae3ee839706c2322453e8c0f152e1fb453c86e90dd616842978a810c820df45d546538ca62a540ab8c8914da45dc19b8a608ca721e43298a609fc334a47f050bf91e6013c025806f00e2013403690bf23ee47a453250bf91e630f43ee8397059642fc53c852f152e1fb437485a10a8a432e06582ff03ce431e32091eea17f42fc2928a74a17f1f74165893d0c6242fc7d6c4611f5942fe1a18a648ca70d0453240f78ca603da4b0c4610a8e152c3d685a112c219ca848c5ab188141fe1c88c409ff7018c7f6cd951f73018c0104efb9b560042755c02115920d0c5a54e6580423b6a716c021169536562db8eda9717052c5c54d59872a3e626a9c64d094e48bc8654d4385b6431a684cf75040933de1ef8cdb093e39b2664c5a30c0a165a608cc110ed5328635d82d69937190485191ee971b1ebc1638b8c92f314dc0bf817b12f2129c0644c7d8f7e350c8ca832a98ef16dc0a585f919ed315e06b854698ab0f945bf4c4d803a193c76a4be7850205ec0354bab81ba453a39dc73b0dc2094485648af8c6a04dc75f8f59091e2daa41eca0f0df232842f3842b164113263be8c5709921774767842b1635132658e85dd1651117e320866f13ca19b46a986e485331b1c3208f510e0e19943368a1b08be11540478a031da900862648021177220f4010c02109d62d32010c02115be22bc5a3829916822b2459c81f309922cbc3758c63025e2ed459189cf152e043485f8b5b9df616fc33148af8d9221545fc481d8f7232a20bcc3dd02f104be09781228f930bac3d942998d821edc542829880430084264921d115d1c9e16d8e2d05c1153e1ad87c901c63324681412f98aa2732010cb39168218cc2648b2f15920a648bb8b47103a2d345ad8be717560b1c010820d042e2bcc3dc8ec11aee3422010c4c9165e2ce45a08633053245dc40e8b4d168e1bac5ad8be717561e8c4888be3162a2b243538a9514ba1a1c7dd846908ce1c9c2a78af319362c8c7408e650246395c2bf8c4d139a12bc0588d37092a0084097893a8a9f18cc5a69177168e1bac2a74be7a37238e25d5c89f108e35622a7cb4d162a153c8dc8847021a425c7328ffa96b71bac5a0897d138e23f46dc844b16b62c8a14ccb1509920a624fbc5310a8a1504070870d13ed2d4e5f389a48407038c10149618dd21fc240bc0d70a89132642b905f16822b245a98b390d4e18cc6ca86c9168e258456f8c7d15e6085c40b8b4d0dd631dc5ce810d212e0b442648ab114d623fc4bf893d0cae35642258f28973b31dc3d5852117560e947e28669173a2fcc75580110b6e18927c4c19f00313cee16e8e1104be2e5474f49619b2a1b240158c8915e62d1c5a98b3920be2d045648b4d12c23e226cad05f1682139425a8d9515bd2d4e3638857232e2d4a6cac6771e760d848c98d951f132d34177913510ae465a79dcf3b00562d3279dc10d15e62b241778f3b232e2ce44b08b471b2b1b246ca4f3b90ae008a76ac6e10dca13e42544e699e6e39743aa43f1a2da1da21f7c38707e20fbc0084c699a963e225dcc81f23ea13be0178359009213ba5a9c4e515bd2a161ae87d494d72c540ff8af2918b149419b82c91041198e3dc82e31f422ee20fbc0630be62d4c3e389b5182e26dc61e897f241a425c42f87d10dd607dc62387eb152e47f41c8839b200e0b6c3318b410e5239a41a588c509763ee432e48c580c62d045268a8510d63b1c40785f11619198e16d8c6303ce431a2f9cf3b167d07de3e389b516f60b446eb8317182e26dc61e897f00c615cc42f87d10dd6311c3f58a97073607dc5428a4d168245c474e8729032229ac4358b6b0be6285c0798f5883ef0b442158c630e4a18cc52e8a95142e2e1c44390a5118a07da236cb530f8e26d460b920d23fa425c331846d0f8e26f46c68e71136a305c4c689b7187a25fc5b98a21169a2d0442f87d10dd618cc1e78a170ec61fac6a2907e977314bc3dc91511f8e2e5c0a680610b3a34d400890fd18d11ae635c8ed490c71cd437040c5818a42442cc859d09ee0042062c14b177102861f48351037e4594210827d01423c14062430f80e62d1a101cfed0406218c2a3830f08b60b827f6c3111fda0c52894c0d3000a44a269eceeb1a7a3242277c4610d8e) (q (ReplayFast.packedGroup 6 0x147c36284610f2e0b0c816407589da286a001c1e90492000c5a588f3072e0b2c75582fb015a2b2478391e9004e03dc3298c3d0fba2a5c37e87ec800703dc0018075015a009c329890b187a1f741cb8a970fda09bc25f80b3022a27cc0e38c6b187a2a5c3ee83970fda12fc056826f004e194c44381e914aa0b2c437829100ee24f208ac0ad004e30f454b87dd072e1fb425f826f0ca601d400180b310da241c45481e9021623cc16583cd022621bc1a482fb21be24f2059c1e901ee2d0c48588f30fba0e5c3f282cb05de0d840ac85af02c23b8c595836d066621640df83c72315000e4798c3d0fba0e5c17787ed00063b8c13382208007000c0ab4077815a30f454b826f0fba0e5c3f684bf0ca6009c44588e310da22dc48582cb1f3202cc09d807703160f12001c267000501d607b81e900ea2d0c5288aab00b2045461e8a970fba0e5c3f684bf015a09bc013865311e60b2c1a28dd10ad23e5a03ac0750492457203ac0ad01ee07a432987dd072e0b2c03a829305fe2ab461e81e703e62cd44798341112e37441878dc10fe216a458f86ff218d0c3e0f98b3503de2954306802703ce30f4441830f1f2e18f43f8430f9c663cac59e42ff83d22b14149c8f3187a1f741cb87ed04ce0a4c771800285270bbc11040038fba0b2c32980ad004e30f41cb87ed152e12fc437893d04de222c471860d12163e5c08a857700063e62133c0ad187a2a5c13787dd072e1fb425f802701ee194c479829280eb1834056802701ee194c4798c3d0fba0e5c1338a970fda12fc1378075052747a41a18ee30c7901d603a8a98822b02b461e8a9704de1f741cb87ed097e009c3298291231d01d60568c3d152e09bc3ee83970fda12fc013865311e60b2c1a28dd1022a3e5c44380750521099e0f48ac503d202b40f986c5166904560568c3d152e09bc3ee83970fda12fc350802703d2194c47982cb068a37443e38f971f3e044c5168ec6815b0a4c61e8a970dd2362447982cb072e0bfc61e87dd0fda05a40128a73061e02b4133811501a5099e61e87dd072e1fb454b84bf0492194c48582cb114622a4459886d11de099c7c28b3906de0f442bb813a861f23cc165839705fe30f43ee87ed02d22a5c25f802514e607a4329893d061e0d140668a55166a3a3c5d4430f859623cc1cb82ff14e607a4177830f0cc22cd2187cc3d0fba0e5c3f68169152e12fc012865312160b2c477886d111622a44719128852703dc124830e81ef194c48588f3187a1f741cb82cb152e1fb428284bf091e16ac07b8a7305fe0094436888b1152238c08a912881ef123c4858c3d072e09243ab87dd0a0a1fb454b84bf0ca616ac013888b11c60a4c2bb88c703ce1bac47982cb127a03dc02c8eab16720bec0658960891f30f43ee839704921fb454b84bf0a0a194c47982ef0af2123c01384cb0686008c771860d1f2d132e2bc848f187a2a5c37587dd072e1fb4282890b099515e661e81e9152e1ba437587dd072e1fb42d088f305962c7c59a90cb1eed132e2658161213e0a4c0e38d3111bd132e0138c3d152e1bac3ee83970fda12fc282865312160b2c436888b10de22dc46388e3127a07e414980b3038e4602247c39711e60bbc3308a72852330f43ee83970fda16ac54b84bf0ca6242c165857905210f1611989f285271f741cb82cb06da427c1498232852321bc49e427d908a34a43bb424983d207241488845121630f43ee83970fca0d84124910f15de0cdc556827d07d6388c2fe874d10761ba43f885a119c109f6199884505de06fc212842104fa0f140bf848f0bfa18a2247cfe515de0cd4562424983920a440f4826504922cf2132c8450f761d1c7f04249839207a40318b1f162214943ee82cb127a18cc59a88f3072e0bec0658be503ce30f44b041c9852221144c580630ca6249448588f3187a1f741cb82cb10262ff45f284cb0bfa337468787770f4e2f5c5288b1d15da2cec5878e330a4a24f40e48633166609243a6882f078e20ec4f98cb90dd2099443d8ebe84932c742928a5103ce1f7400881b712c61fc4374826f0ce6188c50d86e504920dac1b790a51d7e1794247857a8eef21147f087771dcd2f5e3ee8c3d0a0a0e5c3f68a97097e194c47982cb17fa3b8c44588e310da22a42d082fb0196242c89485671fe5132e0478291108a1d3c69487a900c6242c61e87dd072e0b2c54b87ed0dd2168485f84ca931730f454b86e913152e0e3198b0a96db295450c8b6c93170a44420890b0e6e20ec76288c38a3e0fea41dc3c707d627cc2fe82491ec620a2148c29100c630f43ee83970fda388432081e91cf63eb4409c2ef0cc30d0c11045798aee3c040e3909e8523018c148884300c60a4461e8a970e6e1f741cb87ed0b421ba448582cb099615e41e389f304921b843d3883a8af3018c415882f0f5213dc85f44cb8dc61b7c12487a71ab60daa148cc3d072e0d8454b86eb0cc107a60f48291187a2a5c409860f12161ba426585790dd62c944c58b1890df09bc81380f6907721bc41444cb8f6a183c41d8ccb0e6e20ac1e381a713e6092437184f7099507a60f4802090df20ac1e381a713e6181412484f70dc5204e0f48fb88df3486c78846c39056489c3a68b768cc32ca46078b1c8af32ca44c58b1c85230a440f490ef00410a464798397059607a414880211a5e0ccc17d80cb17ca) (ReplayFast.packedGroup 6 0x26404d82ab139e36343b582df8d7e2a22155c2db0fd60e448b341e184a20ccc11381e084a30944152c6c115190a1e3908e7084a30a1c4de8c4f04a10a1e026804f00da01bc038804b0d760efc8fb42518d76089c35080fb1e96079c128828706222e941ab8a610ace066a143c7b105c209be229854684a31a8435d80fb03ee29d2113c04d009e01b4037807100961aec8fb86a10132026c3d587b70f7e2a345368a75067a1afc54487c7137a3634627876b01f63d2c37581e715220eec18981f78ace038c53041b38c8e41d20c0c6470d22089411380d50022128c36f413f901a202c0c9813f03022dac53c8beb14e906065208beb147904fe2f785eb160d039e7ad82ba81b31524225895c8167039c7f6837d01662c143f2802116962b2409f8b471db61ad41818adf03660b5c06c826f0dbe1b8424f84a504a23cdc0ea818119763fbc0fb8b3884a32f8429b825084df0df417080210fca2d1c5a586410c9e2ce40428a2b221a0ccc0fbc1f708d903660d98b4100422d2c0598b05159204fc5a386b506062b7c7f687210a5e036431886410c9e1b5c629915b221a2bca06cc1b3027e02cc0738fed00423b6c5a58b0515922d1c35a830315be2e641378755054a0aac1be82e11d4e127c5f082df050e397406c42df80422d2c0598b05159204fc5a386b506062b7c0d980e71fda3b6c5cc826f1d4e127c5f08755054a0aac1588fdf05ae2d041be81e705be0bfc59c830f01b10bfe0d9813f0166039c7f680211db62d2c5828ac9168e1ad41818adf173209bc3aa82a50ca20bfc10342df97c200845a582df0b1e2ce403586330dd606f47eb83331a3109be1be82e1094a46142fa859b0f5a126487c8665223906ce0738fed06fa00845a580b3160a2b2409f8b470d6a0c0c56f82e11db6191c6fa81b30e960044137852f177e0db40fe81e50d2a1eca137c0211db6039c6fa81b30e9600442fc8fed0db614bc2cb41b381ce37d43238021169602cc5828ac9027e2d1c35a830315be3b6c7f6837d0dbe1b8424f8be1036609bc3d4834904a30db4844825101b10db689185f90b310d2679b8bbf04b509be32386e11bea0df417087b30a6e096c0ed869f08f63c4a0d9c021169602cc5828ac9027e2d1c35a830315be191c07386df093e2f843708fed06fa0b8476d81811f8a0c341ab913083031b7c24f8be10dc20df4337830f03aa036603580d90286482a09fcac901ce02cc5828021169604fc32387350dc2060456f89e506061a843378e62830304fc32380e70e6a1b7c24f86e11bea3fb4059818100ca3cdc1288537002245842fc826e830304fc32387351fda24fc856413f95923fb407380b3160a00845a58b4105ae1ab41818adf069214bc09f849f22b6060209fc37d00d62f848de80e51abe04fc28d8461040d06061be82e10b46146c66890390dc61904130829f1f8a28ac3c784151abd04fe0358be1027e06cc0c0434980422d2c0598b0515922d04356830315be039c7f682c305fd0c3e32085fe8607000c1a1823a85ff14bc034837d17c2163c148c0850a8909e616d8f7c84df2c14323873500461b8439d8f37085e2f8450180851abd084661f82111926139c2354249836e188466890dc81cf00846ca90a3167202cc58280211696092429780e70ef2360a073d0a300421f9476d826f01ce09e429791850b3a16645e684a70daa1b442fc828305c200442a287b3010a3ff43e042798a5e02cc85187e504f21c7c24f84d10f8909e605980e704de00845a590a316722d1c76d8065050609e41db829106660d5c5af8ab1136a2dec17f83031f62357a181c1a11f16357a17fcac9160a2bcc168915b21f20c0c25386d1224607941068a6a852309fc1db904d21f206dc4d340e784de00843f28edb01660b6c1a5852f01ce0a4414183b706190a461a582db21461c7c5df80671f4e43e451540e78696428c8c2859d0b322f341f2849f076e09fc6d980e684df00845a590a3167202cc582824995be0e5c4008ac8816709240108b4b14422a5405986e921462ce413787af0f620b8c16e82eb15e6444456f84a7052216842cb859d028a0e146c186e7168e3b6c39086af16be2f245c889b7137a0a2491084b712fe23cc6c68b411a66355451c88850ec50a460108b4b1cc23582137c0b304de1eb4326864f0da21b4c0a692010b3909be05990a316721ba40108b4b04de09741ef83871b3e0e943a58adf168218cc509426f81660084148853704de0a847368b97093e167476d8bc9029909be148853707c24224252826f13d61b9c1ba838305274164062426f894a14dc0598021104e3b6c2cf920304de0532148c0b321462ce40108b4b04be0a445ea8721052642246688d1709fe13cc5a38edb168218cc17f83dd15e6314c56442ff81660a848c8838685270f8461042918d9a12945db8de284df129c2178fa9104e3fec2cb4267a1460e3413c8bcc849338e43f2904101661ba43cc802116962b240e38b391cc63ac456f91b915620d1c3e389b712fe195c2258f291db502ce124864d0c9e053413380b32086416484288ba84cf1934327814d0f5e1b7424f9085071909261248cf704ce127c252908517160042133cf7516a5092617582e9094e2d4a0e3c6412146328464e41578f5231c209dc06b208e31ba08ac145018902ce7ba89a4815b129c175407790b2)))) (q (q (ReplayFast.packedGroup 6 0xaac3ab8097151a2114128833d068e29b40508a6084a3025c546806d00de0134038804b009e020443586ad013202545b089bd221e313c14341e9989e26f4701409b861a0d346c34097812e2a4404d87811529026e04d809715221044152806d00de0134038804b009e020443580971522104454487230d5639c44ce8c17134234ec69b8633192235141068a6d03d229a40398d5514e21ba46e141e9810e243c53883c70fc2203204dca750c1e2a5404b8a91109202040068a7900da01bc02680710096013c435841115121c8c355809901360fc204bc06d00de0134038804b009e020443581e915121aac1288a6914ea025c3078a9508560c245404097951201b4037804d00e2012c027886b14fa025c7ec842b054b2ee454040978132025c04d85a50bb625d437486eb150219044b44287848a085c536425183d22a241288a810d8e01b4037804d00e2012c027808110d61aac14381e7054a268446a82090c2a29b2152ca890132026c6e0876a850f07a4544825115021b1c177806d00de0134038804b009e020443586ab0132026c14388d513421dac3b486e90e462a54031845e850f08247a58a6d06663262128c06d00de0134038804b009e020443586ab0132026c0f986eb18c6295c3b541e9821e07a2104c06d00de0134038804b009e02044358099012a0cd421941e994d22154036806f009a01c4025804f010221ac8858a6d066a085c8bb8ce314c229d43d480f117e2204447f8e4723ed0786229854083030d0c19e8a6905b629b2040c181010239f454682ab151a1c9c53a81f70ace29841ab8d0303af2f842e48c2881030784548809900e201bc036804f0096026c02680811512075c8fb86eb0d621dac0f08a9114d20204544804d009e01b403780710096075c8fb81f304a22a343db86b10302191c04c80951342267c46a86531b1e09045388333066a0834536832f07ca47aa0ebc1d70302191c18781e9050e2a34152866f041209dc691869907523d4a143c081151229a40c08647050d0c3e0408a8903ae29a40c086470132026c3db866f151a1ba41a186b5182228ea0f4c081151229a40c0864703d20a94546828786861ad451d830f137a08346c682870d310a960408a8903ae078454881810c8e026404d82a50cde1c8437490a314f21d9c4cf8c3d1b7230ec53e430f813202541a1890c854b075c0c086470cde428c4e586e683d30604323820903d21a62104c1d70302191c6f741e98c8e060479881d703b608a40f482571e9208243a486cf1fbe19d40a3813d08b1082632386970412348c0a0813d08ea0042104c6750dbe10e4261814d205107a60ed8bbd04c102060eb80811e562a02040c2a503d229a432880810f6e2a34359834305be302c07d40818302191c4a88f3103b608a40f08a9103022544106820911a6194c53882e3189e26f432383dd1e920b7c546808106a6215462d82ff9bda35c2152c1e903ae29a4038806f00da013c025804d1e5647dc13b83910302191c15289511e623d4c0ed822905fe29fc54a42ff830207845488391054a25441068209189e26f44698c3d05be2a346e486e913650b7e1a183be854b07cc18741e98e6a29a40f08a910302191c038806f00da013c025804d05be47dc0f982a503d20e4417f8209041a2544187c7b70f7e2a3453686b312b50bfe469865314e20ea45ca42a5809a013c036806f00e2012c0c082df23ee078454887ab11ee25445e98441041a0bac1048a710006234a0f4c04d009e01b403780710096060416f91f70e6a29a40f08a910c8e07a4106820911a624943298a71071a2f4c096848d0dc2360c15281450f7629e48208a9514ea14942f38584854b360c0a289ca841307cc04c8095047a0d0c1a08a8d22ee29820f4c04d009e01b403780710096060416f91f70e6a075c0f08a9114d2191c4a8869b03ca1ea43db87bb0f7e1b845e98a8d152a3a1437487031b0640a422086b30fb235840a183030b42031453841d794d2191c038806f00da013c025804d03ce279415291f70412082c7b081d703a60a0c0f48863151107a60f08a910302191c04c809b0dd61ac41288a8d0f6e1a6419787210e961d94008899f03d22fcc53842df8dfe2eaa152c9e514d2060415282df0caa2a2216fca6913ca0a940f381e11522060432380990136094454687b71dde1ae477681d70dd21a6419787210e8e1d2c01080110ece267c61e81e91b9229c41c88bf2854b079c33581e115222eac5448251151a1edc32382df00c602cc5c2852f0f920a9216fc6470dc21b943a48a1a854b01cc538425186861ad41528a3a83c306040f08a811ea211dc0f3884b109e2a3454486b504a229a41a187c7054b302c7a542518776466c7c041e183c213ac54641e183c20d1c19e834314c229b453480e32115089e26286e483c3078454486b10ca206043238099012a026c3e389bd1b1a313c3b58e7101f6091437487210776083436f88030d3613142e0902883c3060442786470e6a1c0436f878d0982309448b41b3937a0efa0c0c2a503c2094419982270d76191c1a3833d068629845368a690776422c80282db061a1c346b18fc5030206cc347904883c3078415282ab96f229f20f0ca9104a20134027806d00de01c402586bb23ee07845468347067a0d0c5308a6d14d20aac37582de8557099454a87d90d42) (q (ReplayFast.packedGroup 6 0x2d4211ecab90d6a2c3a0f4cbe1009d04760598b4c815f0dac1b8815f015d026e1dd804f806e431201cc4810c5900d601a803785c21ec4071826e806b0d5c07191b9218a0c445f0845d0a8e152c3d684d3098a1992017c02f006e295401a8a31068628b201ac03714aa28f42b38a290ac6291401780e3145a0cf451a82db009d00be51e802f03d22912017c09b136a2dec4de8c4f136e30f401b8a55049229640178a4d007200d4516811d0c7e252423086bb061e414484d8cff0dd219c40a88a4103ce08040e987db047a159c5188d910fd60ad4514877f0722315208eca2d013626f4627803714aa00e401a8a4905561acc5188243048a079c15a8349065e04743d88a2901c60d5c18843499492092452c802f149a1bac52886bf0e6a3692197c09b137a313c51682ab146226dc61e824914b2047451489e7237242dc749409b813628b2184cf350c59026e19786a1006e29540178a4d0d661ad45248a510c7e327418787151956026c184432f806e1f1c52a430f806e29540cd802f21362932124c24900562912155ca49006e29543598e86849328f40f4c0371ee1047651e80370ace295201dc7bf1ac61d0466b4037805e293436087b7187628f4522802f149a1b043db8a8503d100be0178a3c80631ce46f1402f805e00c452a86a90d4a29448338a48806300bc33b8bdb14921a9c516402f805e29042928677007200dc01d803114aa04742b0894b131a324c5ed8a48823b179c2ed80210c1e2912018c02f148214940188677006e00ec2b18567148a28a41558989131e26344bf88c1137a15842ec85e714ba09245248633061e416c225811d14b21f6c61e87c706661fac49e839105e20b1c6818a30823b20dc2e586290a82152c08e8442861f1ba4187896d14b10c3e3748a490dd64564528424980621944230824904a240ba155c031007200ec6498687149218c42308249205d00be0178a5505560c262b18a44855716dc297802f14aa00e401d8cff14921a94649898d137a159c51489e714620b7c516402f80c6297401886770a5e00bc2db82ab14a2003452c842b0c250036424800c8557214c2db851f0c4a46320f4c565145100be0318a5d148a1594514917706ba397c528802f14b210ac524403183d2295401886c914a100c61848a49055628c40f48a55006229143078a5d0856206c52c4031807600e435083091492324c4c689dd131e23041558a3103d2295433b8037061e15842b285db145229041ad8030861f1e6c2928a4100c63d5452e430983d21b1c52a42ab83d229543508039007629246498989132225fc46c82ab14a229243508035145a3a1c6aa834118ca1bac5148a35103a2962155ca490d4200d45168e870682319442a8f6a83d31a8433b8039006e00ec3e182d7148214942b18567148a28a40f48a491926263c46085610bb23a6c3e186770d9507a62b38a290d8a11840f484610ac6159c5228a291812348c33982a58f5a0946322864318ad07a635081e703d228c410080e302a2151a0f4ca2d007200d41a181e9048509263d686771492110c3368677149201241248bdb14a909262b191271489090635f8ceb054631120a1c53702860322104ce0b0fc62c820fbc25f04ae051c09e849d00d5075e4bd8ae683031594596404b8096299207dc7bb0129026e82391c481331dc431740978b9215c204ac841202e349c3a190fa8103411c5ab4077871201c60a0806a80df0924211406d81ba114c4f7404b812e2a34025818106860cf41a38a6914da298453a856303ee29f4027c1d722cd012e02580fb14c101361719070809729d41048097151a026c03b8a9100da01bc02680710096013c040886b0d5a1f1c4da8c170fb2025440785d90bbe3a6c53e409580da01bc02680710096013c040886b0132025404b8a8d0d5a082404d87c7137a313c12282410d02085c536820d136a25141e3880914ea0d4419380e90ac214942b18a7914fa147c2db88591bf50906036806f009a01c4025804f010221ac04b8a8d0d5a082404d807715221f6447085d914ea158c53e80fb1d36298207dc0970481026e104806d00de0134038804b009e02044358097151a1ab454487231ce226846368e0280ef01dc534809b0a0e29f204dc06d00de0134038804b009e02044358097151a1ab443a807714d20eec036806f009a01c4025804f010221ac04c8095012e2a343568245042e29b416d8f4b03ce026a03bc06d00de0134038804b009e02044358097151a1ab41778251137a313c07d8077109a0aaa03bc20900ee29f4850871d14e101de177871100ed094604b8a8d00da01bc02680710096013c040875f10d508261048a9104a2310c5444241951a159c53a4209812e2a341288a89152a01b4037804d00e2012c027808110d61ab410487c706660cf41a38a6d14c2210c5bc8cdd14fa17f40df8f8c84132a54036806f009a01c4025804f010221ac04b8a8d0d5a026404a89bd189e082453482a5067a0d1c5368a61050e083412081e7054d0a961048a69137a313c54a806d00de0134038804b009e02044358097151a1ab404c8095048a083410b8a6d050f1ef416d8a8e841326f4627825115122a54036806f009a01c4025804f010221ac04b8a8d0d5a026404a8343060608241228a7114da08341f982e30f7a0cc44218d1323f5094604b8a8d152a) (ReplayFast.packedGroup 6 0x3d62222c02f00963e42221c04b005e3b1a220c04b1f2d10ce0178dbc801700bc00543f1805e21821e2c02f10c90f06017885c86df00bc0258b6a86c700bc0258892861f012c017888e861b00bc025888880fb00bc025807c860b012c43642998096222a02bc04b00ad09de025888684cf012c5c3411580962da2043c02f0096330a03bc04b16dd003603b80870f6e16dc3d491851e52281c3da87ab0f4e00346cb811506fa35bc042849f00d607f4734411589a201ac142828306b2300a006c81f00ee021c3db85b70f5246147948a07001a1ed401087ab0f4e401c039810d18ee004412e90b3022a1344035828504ce47645d082b1148d04562db87a9230a31dc00887ab0f4e33da043d1770f6e3ca42db87a9230a3144024801e80ef045440f87b50f561ea472f80870046043484282770a8a01dc06291771f8509de3db8115010e397c40f87b50046043484287ab171647641ef8011094a0f1c01880210f4e16842e1905923e645ec87490070e421ba49038b3f166e1dbc56341158f5216fc63740878f6a008472f87b7103e0d643f98a0f0efa177c3d5854f1fc61ee408a810d04ee425c0434277860a057e59b88911689021e01887b500421edc04389db1a7e30140a9c33b02872b0455f842b158504561ac87f31cbe207c3d587a9074a148403b86691f8a416429f838d050607f46a9814c810f1ed401085df0f721edc3d587a7216245cc3f783c70a421c847e28d9e80ef1edc3da87a90f4e01dc034849f20862a2c6b78cc91c7e13ec2688bd50eb62dc405c40778f6a1edc3d587a90f4e39b41ef83e100224524252918680631ee40188af11cbe1ee403b803115e20a643dc803115e2104457187b500422b942f387b700ee043418789d91c7a303457486330bee1ee40188af1010e206c57340878f7200c4578841115c61ed40108ae50bce1edc03b810d061e27644928e3d181a18342d3881f02862b2c3dc803115e2104460687ab0f52054c1e08cd3171e31ba03bc7b5004230343dc8ae300622bc42088077022a2b943db8087159605648c98ae71c7a207c0a1caed13f22ba42228142822b0ed43d587a90b8204520a1c04b005e18cc39187df1dd6276c4ee8d371a7622844988d8d1a66470c1678f27170101de3dc803115e21ea403b85a120da31bc84040778f7200c45788077028638f457187b500422b942f387df181a10445768eeb13b224942bf812d0f6e1e9c3868fb30dbe307403584f30ba6117426a414388221edc3d487a70b821c346b740778f7200c4578841115da30343da8021091a01dc24f91bb00d501de5718ae51c7a1f7c2f38e291dd500c63dc8ae3181a1ed401087a90f4e1f641b78aed078a2b9c6e2881f15d218cc018807715ca38f42d28143091a286c2bd895f124a239445089d913a232343f787ed06c61c8408692171c263d9a0a1c04b0f720f14573807715ca169471e8031181a207c574863306de2bb43da80211b8a1f6457189f90f4e050c086827704ae09740088183061a36fc035872109561fbc6b389db13b2228461e89251b7215fc37b80b102be4252186c0310f720dbc5768143021a09dc12e801104be095c1e28ae700ee2b942d287b500421f643d5813d061a1fb41c882a907110c363dc83c515ce01dc57285a51c7a1ed401087ab0f52271c60b8911031205fc78f42778f561e9c37286e71b061db475c8cd082871ee41e28ae700ee2b942d2881f06de2bb43da8dc50f561e9c01181431046360c37241438f6a00843d587a700463f1441183591b7e0c343908efe80ef00c43dc836f15da1ed41e287a90f4e01dc0a18cc90dca416412b810d0fe609d61ac802282871ee40a1836f15da33443d586db04ea43c413b8c21021909de3dc814315c61c841e28ae70f6a00843f789d90f56000c565854f0aca2a7213ac7b906de2bb40a186db15c61c841e28ae70f6a00843f789d9187a1f643d585a10b1a1fb41c8838d021a000c3f983591595050e03b87b5078a1eac3d386e10dbe127c253814300d63cdc13a827704ae04341f8831300450fc608680850045050e3dc836f15da1e9c03b86df094e1b8401887b5078a170c0a1810d226a039401141438f561e9c66f825f16ee036c0a1407780621ee41b78aed0f6a00841e28dc50f52360c2e18cc900ee04340a28fd480ef1ed41e287ab1046008a018c7b906de2bb43d487a70e7200c481291f322f612942e181270b3900c6025802f0f720dbc576881f0e72135c6068ae90c661ed401083c515ce37143ec8ae30f4e2b9471e85a5006236fc36f81590dd202746a489c7182e244464686bd0afe0da4058818b1d1100c6017804b0f720f145738ae50b4a38f41b78aed103e1ce426b8ae90f6a00846e287d915c627e43d587a7091a128c24d857b1132249447286f513b2274464687ed078e2df41c8810d242e00c403b43c5878a1ee41b78aed10a61ea46c185cd0a8a05d42ba43c58f720dbc57688530f6e0f1428f878d0e7246321e2c7b91f060dbe3f287b9181a1ed40108757103e41aa16cc4ff0c15089e1d28bf283b300bc16c41d583b207541138c4c86db3dd42628c4c83470cb40d1832886d71ef439b917e86b72d3c580434996962c0459e8b3515de18cc74a432f8dce13dc263430f8fc245ca104c20922c50aae3568b3a853f210c280426f853e2232124c7c3077e))) (q (q (ReplayFast.packedGroup 6 0x11b464a40138f4226d45bd833d007a11d46eb8362801b1ed427580750f6e003440f8a0e801b45dc03a800d09d61ed400f87b709de283a006c075001a043c567400d80ea2a842758b130f6a007c584800d0f6e2c34583904100620bbc19b8013187a37cc40f8411141d004e03a87b7161a1ed4010800d09d64104589801f16123a044ec880b0e462c3c58380311e1a0434390880f078e1eac3d38d9f05920bbc7658ab913ca004c58581f319460e742ff4075803e13ac0a78b2d090e0bbc3da800d208200c43db8319155e45dc71289db103e01d218cc01f09d606020a7c4870f6a003400f8e810a7200c416480210c7a14940a784eb20821f0c3298323063203d407983350d7a3bac653836310fe4404023881f00621ea48bb8a99154e319472388d2866b276c4ec88a1187a2494719863b0fd21fb42bd83c5073e0e7425982768647121c00f8539006218f4329847f066a2af4292803105921ed400684eb208200843d58f0d021a0c8c49e88bf1142276447289cd13ad0c8e29287b5001a007c74080210646251c4ec867b0ac10c8e29287b5001a13ac820801f1d0200c401087ab187a24943f6857f072204b40c4838913b60f1c69f8c59064511fe24387b5001a007c740853900620b24010863d0a4a194c17784eb20821eac3308f0d021a19ac61e88f3124a24f46ed8db90fda37cc72d857f0af612cc1c88115025a06241c489db078e11fa335c8ff128e276418f85610d021fba330c4870f6a003400f853900620b2431e852509d641043dc87b70cc218cc49e88ff20a60c7a330c01f103e2c92329c539090e18f4292803105921ed400684eb2082007c3db87a90b4216942a0844b0ca62f6c592465584aa01aa329c633113e2e4c4be8f9d1579053e2438031066e03c429c863d0a4a0b243da800d09d6410400f87b90f6e159440f8b250c66414c49e814e8a73007c3db8b270aca1ed4010801f0f6e2c9c31e85a50a4a003427590411d021ea43d38aa9103e45dc59880cf0dd6359444c8721091a1b7c4f58a47135a14e231ec4eb001a2c8400f8b170f6a00843db8b1b103e2c642158b1d22ee3b0a243c487003e13ac1ac863d165a15943118aae8c7b1ed4275801f021e1edc31e856517721df231ec7b506b200843db8623103e4812311c7ab0f52279c0718ef3209d13967e286e0890f007c569848722ee43aa243c01f0f6a13ac3db8bb9200d11fe62c8d3f0c7618e41e080f306470c8c2b0432197062c32051c3c7014500e61878114803f207c01c801f0d92139200fc03922ee0c8482380390586012442986c90a3e007c6d284fd18d110465858acf154200c419b863308221ed400690410eae00843118ab8864300e401887b70f5215042258321161a2c2c567917715422ae410b81f30d4e26147ce4321807245dc3d485451f861edc3dc80310072032c31e852510a6121c3d5804908fe2b5c54d8ab301e20cec10b8655120a0c7c1908cad078e3aa223fc0490a4a00c43dc87b708fe198455480f10ca519863dc847f00620b2402487b5001a1044820865301e22a6455381f30c6619e2329c6530cab253c2b08465003d194e01882c90f6a00843d58c27120a0bec18e8e9d07220f1c1c4810c8c7b00e400680310f721edc3d48b1916362b448bb847f1d462aec10b863c890f17647214075967e2cdc5908add0c6614948eb4039903e1fec3da80210f6e00e45608abf158610ac563403980721fec1ac87b500421edc80383330062283c1ae8fe301e201cc08682c9001a194c02487cb20821e9c32a8a1116762cfc5988b1b0dd61ac40f985251e9e347431b8635073e0e745378661128e27642b08beb08ca1c842438c0700ea1b7a330c1f312fe30f44798d1105fa09dc06683c48cab00c4164800d0f6a00843d48217063e23fc69f8e4713b62c647758b3288fb2b042158abe814742bc7dd40398caa215c3eb87fb001a00c43da80210f721edc3d3881f02ae19ac01c8a470146293c59040a3891a1edc3da8021001a1fec3298a0f2082215c0188525014617cc3918df9220218cc330833b1d2a1bdc0868623173a401a051c7fb0f6e1ed450785250062085c010800d0ca61a8482088570f52202c4ed89d91a7e34ec4928fbb0d0a1a242bd8b370cde1684902854108fa37ea01cc2170042194c50786a12082215c3908b9910160b644ed8d3f1a763eec3428689166e19bc90281bf0072028a337c0f1067619fa335c1570f6e1ed4010800d0ff6194c507904110ae1ea43d38b3b167e2cc458d86eb0a4a198452387211732359416c85a10f121502330c7a9091a22642d0854121ee1e2232ac7fb0f6a00843db8ac3158e2b04215881f157d194e50785e7107a2c7231ece47029d012e0258b6c8c4b012c748402f805e012c4574121805e012c0904623805e444a30ac02f009644b2309c04b005e457a2ffc02f1ced17de017804b1989172e025802f1711163e017804b20e51136025802f0899003e025800e807b00bc025803c8123012c0484579809641ba2bbc02f1a0915d602586fa8ae3012c0178b7c8a9f012c7974521805e270a28dc04b005e33ea283c02f00963afa280c02f1d1d132e025802f0f0d130e0259062893300bc0258ffe891f00bc0258f0a890300bc780447b80963d1a23bc02f117111d60178d2088db012c66a445f805e012c5e04459805e) (ReplayFast.packedGroup 6 0x5440a48b2508c209444334149814a1d5c1a18a09021605240f986b306860bf417c8167073a034c45188a90a0223ac4408305008e1bd41238c870cb106261a1864f1b022c940f9814905f228dc1c88af91d3e36b47ba81730b1a3e220a4c8f3136e0efa08dc7c3186e06cc06b87c3186e03840658e75008a297c01b856302362b9c164818900ba0524592405d868601720c4c3430c621eb4322864b164a41940f9818882371f0c0228a5f1cea0d0c01b8563186e01b41148b270d5a1f1c4db897f0642046c3d68645051d0c863d48b57051f15047f48b2482371f0c0228a5f1cea0d0c01b8563186e01b41148b270d5a0384065811b1ed22be40ad8397072241b4764411b806e158c3e1806d051e018c58b855f008a297c73a8343186e08a459386ad0f8e26dc4798c3d01960fcc77b811b1d9207741c883010fd61fb40f986e91b023882147c7c3008a297c73a8343006e158c61b8229164e1ab43e389b5182e26f44c680e11db6008c1478af91b0638ec8da8d810e42154c64a8b248453192c3df82250236417446b8caf23c106ce3e1804514be39d41a180370ac630dc2a5819b0896118422e8b250d6607cc0d987990f4218cc59386bf049226dc4da897f11e6305c5bd865d13a61ba41c88bab045201b401d42298f8639d401b8563164e1afc39a8757008a297c1a18ae706423b6c0118d8b1dba2be428d82eb1b56097c1e382290dbe4764814869a86431afc3dd847911ad06ce73a87c3008a297c01b85630a96118459281f30d66112c1a1865b176a06ca0cdc7ad0a8904a6292855f127904667408c84820b05442a240458f8600d461b40378f8630dc01b8045006a297a022cae303360bbc1648339008a2c2c55c81050d6607cc065812916263c3c08c8ff303122e3c2ea86310e1a367457a823d8f02008a094c10b15c62c241648339008a2ae45858105047a09244da8c17136e24944bf86b303e6256c1c880cb03360c0c2268af5161e191c39a873d02323fcc0c49217162a114c2d090590f3e0bac094423d96162c341908217047911360f986b30dd63c6c81d844b219a217a121cb1316162c3c5078123124508f619c86a50f8e26d45bd89bd131a0b2434390a706362fc46eb84e7031e03e445683628313423c3e3411f88e61454244411995c60b2419c80451616066c2a380cb020b2ae402ec6b303e6308a022c19b08c2151c70980cb04a240bc3628ab9161e28ec4db88f31a46206201bc7c3033630dc085803714be011402e846121361b142a39051205e04143d78645023e04647bc405d8eae2ae4621805c82530624583405d961607cc3598343033628045848b1306061f1c57a89b7137a0b8c4bf8c3d189e452c58683211dae3e7477a879d059a0b3c6ed844d1c8900de4f3899b040600dc0718d0300ba28ac2a3817f03fa41a2022c7c3033630dc0228a5f009e038c7908be0808b04a45858045161e08f455c819b068607cc1df89b712fe23cc12185a10a8a1504065844b0125090e55c8343077e26dc4bf88f303e60bbc0cd8a010486112c2298f9d0cb6197406e8b0d0f421bb43758ba700460242121c2ef0336151c70980cb05fa0c043ce8f7f0722217c1ee8f491b5a2c4c44d801b017104a63e18c3706a201145878ab90336118484d8b570406151c7098a5f01960d0c51d89b711e6348c09481ab171e37dc06b8643003619cc4d881e71efe0bf2094c461038e190433c867303aa0812022cb0f047a2ae43e1819b186e03fc1a881b507ce04a447d83271b9e011452f820d068628ec4de8c4f048a090c15a81e703e6107458584611fd62d5a364c00b12591a6682091830d321a7e9078ec480b71b4c02d87811641016e369850f107e016c58e8abb0d722c640068ccd154637c4568834114b6043411a874716361a7c22f8ae480b71b2402d86d28e231cac6dd46fd801a124237dc0690586095c626910685ff00341a98c5b07ba0bfc7a446d38da600346718b1c8da700843ab86d302ee008435c8b1909d62c842158b1b001a352c4dc86c12056102420a86dd8c8e36b4745815108e21f22369c0210d722c642758b2108562c6c1ac89b88da31ca41b746c7a08a2032361c3d318911ae6408885710aa2ee2358c6c702091a7e0068d290c1e0fa436146998fca410470587db07e62b941e3879d001a1eec58f8b1b22562aea34bc8310f4e367a348cb6705d51a0616e8f088cff023c04586048cf730946f042e580ae24b20d1c2e503450d3e042834f20450416230810488ff11fc24a46438c864734772467980d23d5a337cd230ce519ae16d914a8cc30b6c8b3465387e63854647463d8c8e1822101c0e30406399c0a846098e921b9a2d1ce0d161d14e6323809e89df141c2bf445b88b60baa259c54b0a8e2e3c6fb8150890f1924917447f92720dba208cd571fdd0d9e3d6836702a10f2632089c4866f193c37243358e4626f44da8d8d182e3d6c3b141ef83de0e744ad432d914a2a9a191d0551e52182218cc16b0881053e0a7852f237e129c32685a320b2095c87482851d5d06968328d60829f052c0a78f4105d60f845ec414f85d614bc0d381a51b6e168c0a5838917b2127c438897900d5028e196832b041a028a03bc20d00ee029412f83c8821f14dc0a6859c818b2cac58890bb0bb6018c58f40759d0a2b146f28aee806314bc062401f9b62)) (q (ReplayFast.packedGroup 6 0x7cc097857d15d907561fa82ad15d610240ea87e5049241aa0eac1d503ae2a72204c2ad03aa4382156cd1b001a1b044dc8d4b06b21054204883f15961b7415643f589d62bc20eac5b3001a0fd442a887903aa1f3460f8a2523f90fd60068ccc86eb0fdc1fa80110e861c042568bc509ee0dd437144ad8e021e9c370837586ea1ff2244c7e52082210439b869881ef26dc07b84cb15a111e61f583ed08f200440de840b0a2e360c2ca447987d60fb40088517108211362fe862c87f7147c1fd85fd206e18b416181b72066004221fc0e11a450fce36284610a3e40521d8c34b0a3a145c1f28fb4863b1c646bf42ff883a1e0c21042af8c96192406a83f8814f029c18e42ad821a01cc0104249801a0922154ce9f07120e3412b82a8845f08b411782ad055e378a030c00d06a60f7417f832b06520ea46b8887100c208aa1aac4d909c6368217ccc171222203c17c880a8643177460b8911101e1af42f0857f031617da17cc6bd0af615fc0c584e30bed0b1e0968f48851f08a430b4253846a20fc00683530b8a013462d84ff1fcd09461cd844282fb051c1c440a382fa00340518b2d0493214c63940a381464682114cc7b061e14320bec17d20be08a20eecd411d390606227865a82fb2d140518aaf0d722cdc0be8b4d167e07743698ac7162634f410b8af11912060211ec50b00ae250a0eec1dd0453028c8d141dd82fa2d3435c8f2908a6112c2db8a070a5e00347a18add224201cc331802c814707740068fa50d8207746448b2d221600347d286a11d820d5435c8b3702fa2d3459f85f30452425c86b89a905b6038c6818ecf145635dc19280a284532cfc8858b45001a0d5435c8b3702fa2d34026820d162634f45ad8b2083bb2b1c35c8b3702fa2d340068af10b662cfc10b8491199a2cb442a8b45192226244c689dd1c4a14bc4d48e4715b907560068a84831332ac0d9417d8c1e2cb45898d2f06ba467a0aac1d3045504a600685d90a1e3a04010852f02aa428c64d86410252150c3d9810d05c2008a0aad0b902fa04344038e81001a1f942ec852f0312191c3d981ab02aa1bac0ea82e105b6129c7c58dc50b4216fc1e68fcf148d075685c817d038f45bc08641ab801a338a0c4c10d100e3a0400685d9218202ec21590bd17de008a0bec8071d0200342ec8b5d0a5e095c0be90c10856338c85e417d8c8e1f242538609244210fa0aac5a3165105262ef85db0042018c02d4129801a14bc4398cbe824b26dc4da8e3316f615e208dc7370b2640d441440ad86ae4742018c3bb1cf20b7401880ad17762e3c12b867d076210240be8cd8815b0b7473c87070e1a39bc07284091c5e3f147bd40318a5e17048368145186a02b401841199d423a0c58240c788120492022cf5d17d500de3e18c37006e158c0228a5f1cea0d0c08d9099165204a45928461018e12cc3e389b7136a23cc60b81ab162e118406580e10e3625245938eeb165e04643d6853b0ce634e4401411988c22d5c1288b8f0ce60a040f389e505fa0b247b4899315cd031e3e180370ac604a45928461023639d484c804514be0d0c61b8ec912ae0c0c3e38af9136e26d461e88f3182e05240c482c915ce031c2d0853b02aa310484d89e50722264c0e38118818f038406584610c322d5c06b87ad0f5214bc0ea86e90ce6079c4f283010722031a0eac9570fd60e441a883dd03ba01320c4c4610292038406587c7136e23cc4ab82fd03ce05545ab87ad0cdd05562d0853b1ac209444d1414992ae152c2a385a10f5a14bc0a88d610dd207543394129806e158c08d8b291cea42643e1804514be0d0c0f9814902aa04a476489570dd6217c02e865d0b42032c83d4129806e158c0228129047a2be2094c0370ac61f0c0228a5f1cea0d0c3288249136e055402e80cb1e1e2c5c0948631136a305c3c080370ac61f0c7878b170abe3b6c7408beb236a1c840a890610959055601b856302362ca473a80450ca21f0c52f8343029207cc84c8a090f3a1e843d18f690cb2196c37486eb0dda112c764800b113610b458b8249136e24940aa8e8117da2eea0aac7c3006e158c08d8b291cea011452f8343029207cc84c87a10cb21bac3c08ec882932f0c594411b8f86011452f8e75006e158c5048c37023610a42298531029206cc592854701960552005c7a1059a0b3c32d800b20f105560f986b30686092402e89b70f420b34167897f1d62196c1e084bd124d052608d853108a6384c6c1411b9cea1f0c0228a5f006e158c61b811b02aa062476482291b06255c03f86e90b420d0c07085c302e62c5c292814915f20e5c3f889cd11ea228417c8a370c62079c59284611d2d05261758253164a3a7c0a4425388c21b142a387ad0ce227941c642298f86046c0aa81891d9201fc37485a1008a297c73a8343006e158c3ce82c705923da457382291ac211843628cab0d5a41440b98e13164e05441128d91195e0e220c4c5d518e9055608d85a10f86011452f8e75068600dc2b18c3703121e7416387a11ed206cc59286b303e608a42ea815502a2315c124844b1ad508a673a87c3008a297c01b8563164a07cc35987570686282461b810b1d9231046b08249073e0e7437a89bd0532099c62788ed10fa389a0aac5d3171e1704840815504a506ce23082a51b010626621811b1cea1f0c0228a5f006e158c61b8ec90312) (ReplayFast.packedGroup 6 0x16c58f86b31575065e274805b0f8e2c7a090c09f163a147c1c8809f163a216409086e900fe065c58c8cab037a18ba0cbcabb013e2c7407b8b21058a13a402d8b1f08b62b4435981f313e21802090c391013e2c7407b8b21058a13a442c805b163e1e343c986a1082e31042d0862e81ef00e404f8b1d01ee21640cb81c90242186c3c284228393065c04f8b1d10b2073a0cbc09f163a216461285cf0a3a1c5c3c984170c5d03de42c80f7184a173c28e87170c56105c3c940f790b203dc0908c750f0a372a090c51d10b2403c33d878b044503de42c831d100a393c63a409f832e00e422d8ad1140a1f940e48b23208204844db80f7187a23cc57b8de303ae141404f41d789d205641cf87ed0fd605a437486eb06022c640a881d703ce190465f86732036379a0e4c03900b6072458f409f8fca00e422d8a05207e04844db89bd136a03dc61e8d8d182e2dec57b8de3013e1ba43758b190c821b7c37083ff0fda0e440fbc07107120bac5b1868d0ce501c612e825703ee004424d84a300e10ffe50286f10c1a110204fcc3d12fe1f9481f805b163e1d5c22d8ad10c1a1fac3f482a30e461ca43958b1b0c8e103425b8151013e2b9454f807d11da10fc15d83ff0ed510fe02d8b1f0d6a34442be440d8c1a281418c42a38fca40fc02d8b1f09d228144058e01081a099c151894100f63d6c4aa440d80b62c7c2748757096e10fc3b0840996360ffe0298a228547064c08a8267061e23a423b84dd0a22039a0e4c45b15a221147628121136e072457b920f23050486274844c8073016c58f845b15a20d0c01c81210a3e2c72090c03907fe2c8c2048b2108b628143ab82a301ee2bdc289840a807304841ff840920822c8c01c8b1d081a0a8a090c05b163e0ffc5918409164241041e3845b15a218345028859163a0a8c4da80f7182e2dec57b8e01101e0f743958ae50592064468085550241113602d8273163d103602d8b1f16420f1c22d8ad10c1a28144da80f7182e2dec57b8e0107ba1cac57282c9032234040908e1d037e156a01cc05b163e0ffc59184091642410401c83c708b62b4430690dd0f2a1ba43508d610f8e16844db89b5187a305c5bd86931c02203c1ee85d915ca18ac16481911a02375c0df8e1d02411026206844d081112ce0de870c889b214461284010b9e18ba206c4090a323092205c3df176d10264288e5887ff0f1c1f483e307da0fac2fe8af7002200ac572805b163e116c5688b21039223fc4db8d010a260a8c8548ea28547016c58f8b1d04e728ec55d4039854600e413983ed0a260042139cb2304e629ec591805b163e00e428f8b1d04e60f1c8208c1b081109ce01c850307fe103428f8b19056a016c58f8b1d14461f1c4de8d8d0ed61da437486eb0e462c8458d88050c8e1b841398d7e80730ffc20682b500b62c7c22d8ad1140a12cc58e840b1632288c72c8b210dd62d7c4db89bd136a30f44798d8d182e2dec34987630ed60f741f1869909be2b94591885f0a0a2a7c1648a391dba12dc01c440b881629ec590440b88160a8c206844d00b62c7c2598b1d0fca0a8c1e38b232082306c58d863f1c11156e351880e89670ffc151840d078e116c5688abb0baa17642fe8b2309660f7457b81190bb62c642ad8b210006364a2adc31d0ab5176e02d8b1f08b6176c56844b38baa0a8c2fe81a70c162c1c59185d915760ffc20683c708b62b4402d8b1f219212cc58c85db8bb62c840e7c31d039d176e1628c5f05bd12ce5918f152082203c60c84b28bab102c206862c8b470994591459596321a9458d457d80a62c622bcc6ad0e6a2c6a2a9c6f504cd116e02d8b1f006a116a2a1c1bd1b0514ee35a8aba832f00ac590408b86960b6c1f2841d1d4a065c0458e55064e1efc0aa450d81c630a2274c05b163e0ccc26c83f515760d1c19e8aa315ca038c1018623054e0b6c13c82811f6e2f848238d770a3237ea22dc45b154507a60a88c4b0491025e0df809703d1138e3198c830b95136656884b580b62c7c1a1c343157512ce02d8b1f1576159c55184b306660d0c1018ad08967016c58f87c70d5a1022256c0f308d907160e282d30635122e0e2821c8913365c32f8e0688b7159c583443f80b62c7c5b089b7187a1aa45028723013a2e4425b8318882b3424339440980a62c6a1fac05b006e2c7a162c4891c150ab631d83c4852300f43928012833f09741378ec519da3b9a0cccb1900c62ce20bdc2e920ed014e35d863f205e11848ff86bb19ce18fc64e87a91aa214bc72889e5203a1c840bd84b30a96411c26985d70e8e1ec437485a1208e01fc0b9805300460e345828d65160505ee35d863f193a10fc3d886bb0c7e32743d4846123fe339c6a88e51203a067c0cc8d9113ca05440248fc91f86122c0bd838d09d21d1c25a90e32276159c7ee419f88c232ac3b880e12029066635c846123fe1ea435d8ce71aa2394480e8f050f6218fc64e81990e12348c5f380e102ea0d7c20e41998a7611848ff86bb19ce3544728901d1b2218fc64e86f90d3a0664245843f009106660cc819f227e032c390807513ca1ba42818cf30ee20b145f38629071a1a2c6568ee92242438c884851115922adc0398ab281b705442a0854508ba036c035424982a20a420ebc45b171907562758af108120754579860f15ce018c57282ad15d62ba455a8df11596))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c095825f0c9e00347e080330dd22e6c051840b07c60ea420190850802451c0108b951b06133439090870e9218ac07e877c8257097c03f836c820f01941fd40bd801a041c05e840307fa1f4a083c3e3004213ac051840b04a600cc0068e370c9a128c1bf86e70dca182439081c90e7213cc3748bdb01fa1df442b8406817b01840ea83e304a613ac1f08151017a003417591050f920e34318864704ae0be4064817900d6041c006835d09221f540dc812b1c2d05e60a881071de605e217cd04100660f1c06b81ab200e3f8c4628a0e817b003416e8e37074a19a474f80bd1e85094e006852f1f8214bc20590ff094a16fc82c859f210a095c0e4838d0f5e45ea030cb5b00c105ee41983b280c3094c030417982a2205a05fc64f02f501860308179014501862068bdb081a0b8c05f885500c102fe2068c890fca00cc01084c90efa1694006835318b60f743f280210fbe0b8c18b836121ce149471b82f9138e1fb41c88dad017e3d22206c00d06a6013411281510a7110266ee806a87ff043458043fb971e036a1fac26719f902ae3278fbe814f02ac053408987661fd404443b5900602260448cb486eb20ac5e58ba286d71cdc41a87011a2a0dd44159081076a1e9c5e58dbe85cf0b3c1e242df8bc61cc440542d983e60a32139c4c50dbd092634286890c7211aa0fbc5091329073e1e98f94832f0e9416e856c82ef0654211415986960b6c194413f9b5a21c40d08171003100ce01983f4824320c46f187ab0d2e046612b80f7a08e036e0a881e101b502660a881e10491016e420836a807309743208d9e8067016c58f80390e42026458e80f70bb20484591803310a240fc274853b11c100ce04c8b1d00b62c7c0908b23007203dc2ec872108b62b44019880b13b631b425a8272806704640199040824303dc861803881ef116c26c80f7164600e409f8b1905ce016c58f8099163a048458d87210ef62b946298aba827f00e407b8b2308b62b4402d8b1f01322c740908b1b16c226dc53d8b2100062bdc5838a050e4221142e28ae5007a2aea090c5a301ef026458e80390e42016c58f845b15a228140908197164240fc27480f70dd61bcc3788b1902ee073c0fb82d905be42141fd8b1b0e920c7457282c902b2099c09f8e0113b631b413941598c8205641cf806b1882328c87486a103ce286c33a413f81322c7402d8b1f0a76116c01c8099032e2c8458e80f702ee016c58f903f09d2073c09081f70de61bc416c82df210a0fec58d87c7136a305c09f43fb89d2026458e805b163e00e4390845b15a228143548c1b16c223846208193137a26d41cf8d8d131a305c133811511d20fec57283d308ee0c3c3b48043042e039a1fdc099037e0d0e1a88434827f1c843a4831d15ca0f4c09f431d86a20b8c63e42df88b6026458e8197207e2c8407b86eb163205dc09081f7037e0b160348067208e0b1431342d98242065c590903f01ee07dc0df845b01322c743758b190c8205dc37886f30c1a28142d084410c4e18640ac82a300d20b162608e071eea0542151d1d51da907de02d8b1f08b62b4401c8099163a13a43758b190c8205dc0e786f10de618345028aa3054607dc1c89085058a118c22086730cda079c350887713c50b1658c84e900b62c7c62084631fa50a8e58c86410072116c1118dad208e054412b90e9071613e450d916a8447172484241f788b600e404c8b1d09d21bac58c8177039e36b40a88b56839f016c58f83c70816306c3a48b1a832f2144090809908b631fc0bb412180b62c7c22d8ad102420d0c0cb41218dd203dc59084b30241065e37480f71642026402d8b1f0f8e288c677871a82431ba407b8b2110a2026458e805b163e00e439089bd1b1a35ec31585030ec229ec51140f781322c7402d8b1f00721c8422d8ad10c1a03dc354840881ef1f64274805b163e35843e389b7137a26d461e8d8d182e14143f5839f0545026601c80f70ee2073c59081970b4202647278d82813300e42ec809916461d142fe4099807203dc0e78b21032e168416284e910b21c8402d8b1f0132048447041cf8ee21dcc42c871718ea30942e881bd084618ac0e4c2b1034f069c27f8010832f0b14274803901ee1dc43b986e910b2016c58f8d61024218bc412862d00fe3cd47fa8422824303dc01c805b163e06f40db8cab0e82165207bc05b163e00e455d857901ee1534590851f10b2116c5688197136e000c57b904705860e9c3cb86c50df503de42c803907f63adc72181b705b1027e1648edc8073116c568805b163e00e404f8b1d01ee2c8409081c915761bfc32081cf16361ab40cb89b700062bdc6d68cb503ee1b7a0ebc51f0d8a1e320e7c09f163a072442c86b721c9072658c81c90242027c58e80f716420b1427488590072116c568860d140a147c55d81f3039e26dc4de89b512fe30f44798003189e305c5bd8af71b5a075c591828d1a2223bc11182df08460ad411f831d0dd2278418c87e8863b08346d6878d196a1afc58d821715ca0b8c7a480710dbe1e9c32680bf06610b7e02d8b1f01ee2c8404f8b1d0a3e0b1427488590072116c5688a05037e06f40db8aa31b0600444f1879306ca37ac26b8267083601ac115836f09362a7c6df8ae50f4e1ebc194422390b20b04517854321b9075e42c882f23b63b120e7c45b15a2016c16f8b1e8393) (q (ReplayFast.packedGroup 6 0x334437484d300fe428c5a2806b23b22cdc8e08283219e2f441068c811a2e13cc59f82d7192226244bf86570896120a05dc14b028a14d4253864d1df2482466d806b1dfa0042051c00d00c6425c0a6837d21461ba40a585370f322d2481189e7204102363ef858480c3190469182a280430e440f38d42801b0234051802100c2003482f89b906b2071a006c0a3001a338c27586b9141d028e0068ce300c2043441f8df11a5e20441998acf161e2ae45858a5b027d023604680610146417c0a040a3801a338c05d835306b20d740ea80490d6202f43e786a1019e183c5948b27157a2c948298ad3154a07cc4c284eb18c6028a067c00d19c602ec1a9806106b232b41ae810d234a008205ec061021a215c41f8022817700345128d2f0fa6307c42b877c811b0034306815306a6338c51289b9226643bc3ea80a300421a8405d8033011a033c05e847c811b183405d8353001a2894030810d137243bc5fd802305b6338c06d801d0346074c0ef81db1a1a100c1958103011a2e6426340bb86a600345128061021a26e48778bfb00460b6c3ea88470176036c33f8e350346074c2018d0c817b028c0a4812b00c2043429285a5017a1c8c3948a1116621bac0918f19138e27644888c8d0afe111409b836908b2352205ec12b0fde02f44ed89d90dd61bcc3788d3b124a283459891c3187e05240958061021a14942d284ee82a705240958061021a07540a9887900420f3440789d9187a003466688551952028c43c860d00c216cc8fa90d3009e26a41c88c0f0065054e275800d19c601240ea8061021a0b44306812b014605c4358815300c600cc6f885250b4a44f44e688a10aca3ce43198aa882a7028c030810d00423f8c078815303b905c60308141821a352c4dc883f04e904fe27580a28257018408687c30fc61f84095402f8c6e00ba095c03300c638b2094c063006504163d782ae81b70b6c0068a2b069e3de205ec5dd1e323b7a05bc4370789018627580db017a02dc0a888710a5e36b40968391027e00cc291806101461f6c094850f004204ac0828f7482571ba465291b4820b008409487db0e4212340ba858481b702f405b815110e214bc6d6817100320654095813f10ae18a205bc0610e4202f40068fc1016e036c17587c9028205340a386d91e3a0e1c08282230b420e440108e8102e6174c6b380a282e742042eb4105801a3f0405b80db03361f2206dc0b7017a003471b864d070a036c372843b020a33a47de4105816e003471b83850c9a036c372843b093a12347e08173025a04142a0803300c21c842d085d702f6008474087df0b0205d679f880a820b02dc0068e37070a193406d86e508760b742a386fd1201036e05b800d1c6e0dec1c280610e4202f437481e119d2134c386806b04fe036c0828a0710ae05dc00d40db817a02dc0068e37070a078467482dd0e1a028c2d086e900c21c8406d8900820b028c2d081290bae35947dc40db801a21e424880210252359205bc00d00c202f406080b70d9e0e2c142807f0a82115c8e540b7801a02f403080c11c6e036c082854708ae02dc0354105801a3f0405e8061018205cc06d8e3705ba240437e810502ea095c12e86db00d6115c348887909fa00345428ccd0eea1a3c3aa41758c9a0e2c3728bdd04a505ce0b98b84820b0ecc4fb87f7171e095c1c540db801a02f403080c108a6384a060c2eb1a9e1f2205bc7af05d610ec8744061820a02dc17587af017a378c12b815100c2022636f8b63093a384c0354061820a02dc1c2837905d61ebc00680bd1bc605cc12e815100c205fc00881790872036c3ff8de901121c34301854913ee05d406081a881b702dc1758179087202f46f181510a8202dc1758179087204143d7800d017a378c0b9825702a2411c06d417f816e0bac2378179820a1b5405b82eb08a62d9a06dc5411c2e134c13940b7817a378c082825701b602f417c83891bc60544082825702fe01ac2678547020a09740bc8011001a02f46f1817304ae0be41c490471c6e02dc11a81ab0c0606a20d5c00d082610643e94179801a02f46f1810502e600cc12b8b8f01461f6c17c838902fe01ac2d08391229a191c0a88cbf1c6e01840ea808d02f2032c7a180d7046a06ac8038fe3059216ea0bcc15102f2032217cc105001a02f46f181511c6e095c0a080b900d63bcc00680bd1bc6453471b819b8172066a0b9c25d04ae053c5ae9059002213dc69a810f070a3e82082c0bd1bc6003408281730f5e46dc17541739c6e05341c74105817a378c006810502e638dc05c838e82e705cc05e8de302a21ebc17586e704a710ec2a04173820a02f40068ce904a601ac0b982850e1a0e1c1c585d705ba12447e14173a10a32d2082c10502e6094e26984c50dc505ce05e810519d2378c0a884eb210a0e1c65a82eb1b0605ca082c0bd1bc604120b9cc970a8d05b62548a1b098a152205ec00d017a0e040b6914d0c8e18c471b814d0066054465f80b906ee0f1c03081d509d60f8c3348ce30042401c50782c9018505b600680bd070238dc1c18fc10c9e14bc7c480671daa13ac205816d0eda1d245ed91f882db00347e083e30a5e13ac8208021017a3e241c0840b02e605b401985230c9e38dc1c1812d17aa0cbc24684ed0c4e3a042c2892513b246d205ec00d017a3f0412f82531e8a102a129c253017a) (ReplayFast.packedGroup 6 0x1cdc75e86a904121e640818691136e112c53b402d801a02e432880172082023c3a387370d9600b206dc2eb02f902f605c80bc819f003408e8b4881730034328801700661f6c820808f0e8e2cfc5a487371d7a1aa41048f1d07ee1c8423289af131a26f408180db0172033c0ce81268173003400b80330fb641040478747167e2d2439b8ebd0d52194439084650171040e006801700661f6c820808f0e8e2cfc5a487371d7a1aa410482dd0205036e00b90410412023c78e83f700661f6c3a38b3f08ca0e1c63c838904ae067409e819500d602ec57880a3001a2d2419c833f15ba4314557402d802e4104104808f1e3a0fdc01682eb01b636b40be40db801a00b4086801704120bac01987db2082023c3a38b3f1e3a0fdc5a480db024f02ec578811d86720e9456e40db805a005c10482eb2082023c3a68f1d01b604740a3813d1eea0a8c50d84c10905047600b82092082023c78e83f710e2029400fc00d002e00cc3ed9041011e1d1c59f8b490e6e3af43548f1d03061c8450e8b131826007a086c00d002e082417580330fb641040478b491e3a42ac12f900b0219007e1e7801e805b00b406d800d002e00cc3ed80ff96921e64820808f0e8e2cfc39087371d7a314c56340db802e00cc3ed9041011e1d1c59f82091e3a0fdc57880bb001a005c82080330fb62bc40478b4901b63c72067c00d002e00cc3ed9041011e2d241048f1d07ee0ccc0678af10f7a0cac06dc0ff0219033e006811d169102f62288531089102ee006872116921ef4195833106664352051c00d002e00cc3ed8b130ca241040478747167e2d2439b8ebd0d521c844d7898d137a158c087855f0b9218a2016c0a3002e082416e82e3005a1a4205ccc13135d00b632880172082023c3a380330fc61f6c225802c81470034328801700661f6c820808f0e8e2cfc5a487371d7a1aa41048f1d07ee060c3a68721143a1e743cd86db1436111c05183870716264c75787ab05ba04b4578882d15ba2c4c19c810f214e26f44e08219043626344d7801f095a2e7c44a40a3893a005c8428208811f003400b9041041202ec04780a30c9a1b8412e85fd0179028e00680a30176005c01987db1692082482082eb13d2033a051c00d002e00cc3ed8b490412028c04781210c9a02e43d680bb2082036c37184f702d9048637080710dbd047619c8c3315b902ee006801700661f6c5a48037002e410405d81210411043e00680330fb62d248208b5f1d7a210476440db84ba033e2fe8036811f005c82080330fb6023c897826501670034766408f811e003400b904100661f6c5a48095a21e00da047c00d002e00cc3ed8b49012a470475e8b370dd20824578808f01b600440598339067e033a059c00d002e00cc3ed8b490f8e003400b80330fb62d244de8183208202cc59f80fb84ca00da059c00d131a363401987db16921f8c81f879d0516136c186891f07b602ca06dc01701760824820920f105620c4422867e810f063c04340cf95ba46e4557408f811e005c05d9041019e211476240cf801a005c05ec0330fb63b3205dc01704120f8c8204095801a005c01987db1692082482080950f7a405c01b4095801a005c01987db16920824820809501f63b2204ac00d002e00cc3ed8af10eae2cdc5a4903f0f3a2cfc05d8095067a085c1098d69214e26d4273829b0e662dec4cc831f031e01f204ac017041241041e380948177003400b80330fb62d2459f8af10f3a02ce8958ac6812b025400680330fb602ca04ac8410d3e0252059ce751691028e00b820920820f8c6f1401780c6425c067801705d6053412f864f01461b9c6cf84a50815028e03180b3019e02f403190970296005c0a682eb028a14bc05186cd0b2e421c6d68285024d028e3278373130201ac0088d851cb9005e031811d001a15cc0319097019e02ec0878535094e193400e814b028a1e643ec8b49017a2e5c1be86e91b063af48e080a3136e26f44bf898d0cae112c2248e4d08ca005c4dd825d24422cfa051c00d00c6425c06780bb1692051405e837d1b06470400e8b970146129c326814b0f8e036c199806904ae10bc27f81c9002e3f7c4a99221064e401c19c91fc821f2cdc3ec819881b7018c84b8b5d00c6425c06781450296162c326806b06fa134419140cf819e018c84b82eb01b60e3474f82570a6e0a4a059c7d90165036e06d8063212e0e9c842849f17aa4164087410d83f62aba06dc063212e0bac06d84a50dae1b6c366838f203e053c00840db80c6425c06d859f0b3614dc12f833700fe3a7a06dc00d00c6425c17580db0e42176481e810f0b42424c0e48389072200dc46840db84ae2f641c682b1050a1b943d681a70b3d033e0319097094e14d4615859d20b210bc27f864d04ae43a4142838b1d5e0ac400b40bd80c6425c0a2858d017a053432680bb019e36fc5d840cf801a018c84b80bd029a02ec59b864d0b1a052c5a48cd12382033c00b874b0562336c59f86e909a61c7c06d807f23b2254c081c7c705c6423206dc799136e26f44bf898d0cae112c68f40cf801a018c84b80bd029a02ec5a4814b19a247045a28721166e19342c681450f321d2427e8b3f144e112c267806b21d21ba432b897d176a25fc5f189bd133e1a143e38763046e2b1a05ec00d0b1a018c84b814b028a2d343cc8b4905d2097c3278bd5066e))) (q (q (ReplayFast.packedGroup 6 0x9ae135823506450d3e13a82d6869b0e9c1d48e068693051401943438d561aa408d433f84b20cf61188b5684d709ac139806a8673145c13a862a83ff052c14583890f620ac206ac21703fd006e00d801901a90cde1a080ba84830b5c8a98032831b120413b4105869a04120c4c3f318120622095c03d15650496095910f156602f40c68337001a049442286ad15ae147c12085fd20310cde19c826502f5063605e83eb07da404419b9179024a007c0bd818d0f761d44841433787d617f419b4339801a049219bd0110a26161a092c01f02522b3c56589f515b20ce43c08337002e0f1c1f19011195a135c092826515ad0ce63e380bc866f00ac5678acb108a02f44fa8ab3066e20bc390803d1b6a2b5a19bcab3001a2b2c42285fd066e349456b4337802e26d45bd80bd13ea085c01e87210e4a09f49078acd1a9a292c198c0f50025041631f8104865f1efc325822518b90cae3b184b90ed10c8e13a831d84a60b5a15fc23104b20b5a073c0e7057d02263268088805f04d4017400f8d4e003a000c2cd000101863d18060861b0f741a14121815604820eac7af03a90196032920885f315cc30542ed8ae6175a00cc5730031006e2b9801a85d315cc25440338b3a00ca16bc59700650ac62cc8032829b053401942af8b1200ca151c4a100650a7e2df80328537170c0194145828a00ca0a5c14b00650a4e2e08032851717e401942758bea00ca139c5bd006509ae2dc803284b316dc0194253894a00ca128c4a7006508de24f8032846b14dc01942318a5e00ca116c7e5002e376a113c7e5002e1fb2108c7e5002e217a044c5310111003e00482108003000400740618f3a018204fc339013d088e756861284431f6c44c42098fb6395a102cd0b0ae108061cc825083f70d8489e403b8d7e00ea0f1c3511d31078638980bc83bf26ac06741dba042033a0ebc3570c45028642280a083ab18fc1fc41d380d20eb20e4c3e50639047e35f811e838f0b7411341ab85c60fba0d4c34b1ca9069e39f896a833b191c910407184be01c20cdc32d00fd06668d7808e831b48b405e417f9e66033a0bece631c5905ee5ac80bc82f3088408d41778b3e00ca0bac6a90d0901d63f0880e801b003403a4173801a0bb2062c00d018905c6006835a80970034025416f801a0d220b6c00d11a10146006805082a70034135414f801a43d20a4c00d2235051e0069136828300348714113801a044a08bc00d022d04fe0068e2a8257003452f4127801a30da08ec00d1d65046e0068ac4821f0034595410d801a2862081c00d15dd03fe0068b4281af003442d40cf801a2d22060c00d162102f60068ada8177003455640b9801a1f02047c00d167901fe0068b3480ef00345aa40638a82112c82d40618af6160c0c6900280b72b742d28ad2803f003400f808f002e016c39b8063006601845a48b350b2201dc5778b11167a149431980b90dd202ec03f8adb158a1a9c7a740bb801a39ec1ad8d488173003400f808f00c22cd403b8b3d0c66018c0198b110a4a016c39b85911086005c05d835b017222fc1b288e5005a123428a901302361b8c82b80108177003400f808f00c22cd403b8b3d0c66018c0198b110a4a016c06287370b222bbc5a48e7b002e29fc03f87a715b61b7c164848d117e23942bd40b9801a007c0478061166a01dc59e863300c600cc58885250e6e1644421801700b60d6c45f88e5005a123408d867f03c5023e39b836b106a1c046608d15077a30941ba84c5206101fe39b8a7f0f4e485c1f18de3003e30cc0cb812102de360a03bc84300b61cdc3dd840f04b2351c3024061806e016e23c88410e6e3f843d3805b0b263b1430e82c1053e108c03086df1b7e01fc1dc800d1f260d7a030c8410e6e3b142c985fb04ca016c03188c30e061b542548e73003a08b200fc01f10821cdc37f81d6803f003400f8c36805b00340318033162214940628017169239ec2bd401f8dfe06ca00bc017208208240478f1d0e9e1d1c1fb8061003a01dc17187bd13fe005c01987db208208240478f1d07ee00b400f8b3700c201dc171819d0712115400b80330fb64104104808f1e3a1d1c1fb802d003e2cdc8978673002e00cc3ed90410412023c78e874707ee00b400f8b37225e018403b80b9003a0a0410240b98f7a0b8c00e83f70f220f0c21e867304623f2c18386528147411c30c4077801a005c01987db01fe2bc2030c00d002e00cc3ed8b13041241040478f1d07ee018443882eb17b22d242b38aaf006e054406b8e7e80c3003400b820905d600cc3ed9041011e1d1c78e83f7005a007c59b912f169206840ce813d032a051c030825f06da3dd42608077102a18ac7644077801a005c820808f0e9a082401987db0e8e3c741fb802d003e2cdc8978f75143636b41c88b3f16921cdc75e86a90ce6079c0e98201066248c2016c7a70f5a193c32681470181007e0068651002e00cc3ed9041011e1d1c59f8b490e6e3af435482091e3a0fdc0c18721143a00b437486cf23f202e41c390ab071e01fc14281a1032a01ac05d84cd15e2033c05e8b13003e028c003846900ee043c317803680ef1e644db89bd12fe263432c8fbb03ce01da05ec017041241040478f1d07ee00b436780b9070e1cdc32891f9050a01ac36680bc8173003404786cd0dd202e400b80330fb641043a38b3f1692) (ReplayFast.packedGroup 6 0x26dc61e8dd90dea0a6447682bd04ee24ac4678267136a2dec60b89bd189e25fc0f98009047e256c54f820f0fce0dbc24085eb093107fe00b802b0f8e26dc4bf88f3005226d45bd8c170cee15bc57882c9153e07fc0118b2d0122177425e84bf14a61262134c6e902e6087e0e28036843b005c18b86e900b619dc3e389b7137a26d44bf8c3d11e6313c60b8029043a376437b86f500060a6413b88cf11da24844cc892b0012060455e85dd185e0b7c6304181838a2b0a004c1f3051a0af411f821f001218dc0c0421d805602cc0ffc02b07022d120e2c85906b505a62b5857a82cb05a40b58300828b0ecc2da40af802e08443758b5f136e30f43f5816b0d5e46742d480af002e08442d48b5f136a305c7cd8b7b137a36344db89250dd61abc13682691a321d8c3cf87a10c6a064411a836312721164466849512060c6c18f88091d6902be00b87c7136a2dec60b89b712fe099c2a788cb05a20f345418edd038a087202dc3e715962b5402d801700562b741088ab3077e26dc61e86eb0fd605ac4fa8adf07f226d460b8f9b16f626f46c6890b12fe1acc057860d0b5a3c0c6ea802306c6153c495826d1b3502be00b816b0dd60eec3d08637032208d445a88dd122a25342d8805504960e841e680af1d39016e015801700b608c456c8ad515660efc4da8c17137a313c4db8c3d0d660f9c5658adf13ea2b7433b81651ac21fac2d0839102d607fc0118ad3159a16b46ea854f04da0a3428d8735078e0ddc6c1814506921b541c541ff8056005c56e8ad5077e26dc61e87eb07221acc6b085a115b226d45bd8c1712fe27d433b860d10b20eec31887a103223b7439a851b078e0f345668377242e36b40ff8d8304d600440de8a2e82cb005c56c8b7b182e2b2c33b86e90e6a0ddc5668cad079a0644200405b802e00ac56c8ad515661acc56e816500b635820b2c02b002e2b5455983bf137e25dc4da8c170d660f9c5658adf13ea2b7437a83fb18820e740118ad3098617746ea81650d7a0a3a1fdc02b15b2016e2d083b500b50f9e56f83e715aa2acc0158add13ea0fe410882310b4201b48a543f9802e08443758b5f136e30f43f5816b0d5e467426581230b52153c5af89bd1b1a26dc4bf86af0572287c3b543ed8ace011a1f3cad515661acc01580170f8e26dc61e8ad915ba0f9c569900905c60f741f687eb1b720e44020838887db00ac00b8add0dd2191c39a83770242016c83f8f4887cf00ac00b8ad915ba0e746b085a107690eee0b58659142e09b422043b58d7e3e4c8b480490e82047c6d283ab858200421cecad907032164374835b8e6a147c35f878c85b30e740fa89f0846b005c1b7837518f6383a0dcc02b002e033c37590ed0fd60ffc1c88539046a36b412f834f195d056e00b807b1eb608f208ec01709c50426374873506ed041e047807f0d4e046a070c39d03ea3472063c0170e5e339204fc0170c222a1c61e88ef239e000c49285e71bb2017c08a85cb091e0f0421890008137005c1cf8c4102d2056a020c1451b060e02018c017013e0b6455a4017802e00ae0158041081e026c05d80c500821e042078e2d00620ffc1dd81031c82276c69f83cd023605c419d8bb301810106207804110720472020c40f021e38b40638c430e0e190402085dd018214941da8140818f103c71680bd0776040c164807f188639e407f8141018203141d583f906b614940478647076a1c3438787f5024e0fec08380e1037236b408480c6876b0fe43ef83ab10060ed42d08b8f13b2100c87443bb98861e041f382db0776431409343e7881e05041d583dd1b5a0fb21adc5250fbe0d6a149c1b707ce1092045cf2d011501061498f81184a118c11b8040882f0f9463e40e981d208347b243f985260fe2209c31d0562052c00843f98756104c83683f90469104e1d5880320da0d2412882530daa0bac2058f16881f00ac01b40c99c9603221f7c23107dd10368a08178880f2bb456c8b3b05923a32156ce33055a24f2201c48d152500a60148025004e024c4fa44019dba146a1fec14b05160ac2195c7df0bd613842bd423d865608f43b443f9828a3a7a06dc25f01b50b9e16682e687e70b2c240850711be356413b43b989460ee21f7c25107710ed6407880b078e1c841da43ed85c619f41fd4007800e10c424743eb846e00cc1c0c381029633421e7c3cf00be1f7c60d8b0c808b2b7c0228ace820f41b474f810687a707c46cd43cf968e017c58743c3999e19721a7c4f50c790a8e151834e877b38dc7a1831283473e4c7ed916481a708940d140a7814e034a1b4c7a306d215fa1dcc453090d0ece182896685d3007471d8bd500ce0ba21d6c2370dc90e360908b74870b0e941a98dab081600440a58d6c870305141bf8e3b02990dfe128864d0dbd086e1e9872f04361b1a0e8c21903a10df63d7864d029a0e3212dc353046e40e401982d70342096a1bdc25308150de624084930789019612980651eea09aa1bbcdab0c8e02ac36f825304a208dc2058011210a036a1bac72b0da10dce3618dd50da2202a1a9c6470e920d4a12dc01104b606721b6c72b05750dae2f38525019e005c07f87e91aca352411089c70e421cac3948635091a305c5238d8b095611fa1afcd4906bb1494060435b8c661c8c7704359825a02d2088c1110ac10bfe65581b907520bfa1a9c2530dbd)) (q (ReplayFast.packedGroup 6 0x30f4477897f0dd608444fe8c630fd6285c0f6816b031a0c62018c2eb1ebd00a600b86f70fd609b432c400f802e1a943e389b5182e26f44c689b7001e0e6c848400f802e30f463386a50c66320c8e785cb088627ea004c0830052002c0048213136e25fc5a08ac903e6318c5a3906500062c1466389bd189e051458a801712fe07cc6318c3d1a2223bc6ec826710fa23a41f68246801300ac005860d20ca00a40418213136e25fc61e88f3198e0024007842b158626d44a28c17137a263450780170c66320c4bf8cc7013e08c412c81f30eb9003e00b88ef16762b0410881f31a22059401884408013002c00b9065042626dc4bf8cc7136a251460b89bd131a313c00180090c66320c0078ab71572027c0a2400f802e084c4db9065137a313c4da8c1712fe331c0048633131a320c0b4801712fe07cc7ce844b239e30f4477892502ce376408e811504ee17b4497892b101e003c4c3818b090216120b4c9b712fe07cc7ce844b20ca331c4da8945182e26f44c6809f02cf09641188540813f005c3198525127a0b3c04f40098eae000c5608afd03e60a340a2823f0011020e015802900164194803886915ae020c5678adf0f8e26f44c689b5182e2a1c4da8c17136e005c56689f5028a017c292893d02ce2b2c0f08d8b05aa0b4c2364167878e21640d19174828b2164118825907fa390c75b82750c3a0042041c02b00162b5c8328adf200e2b3c3e389b515662dec0418acb182e45d442c8e9b034617641e380748123005c29285270a5209641f88e43088a30e202cce9b1f26068c82383e50e0a0b0c27840298056005c0058b3f0c662d345638add20ca084c0ed89b7137a26d44bf88f3131a305c0638c8300522d1402c85f31836314c47081930bed00a60158add158e2cfc2b78f9d097a1d5c0148b03143a02441648af107ba00ac58982c915e221640d19138805300ac50e80291e0e15d2039c6bf0a3e0ed40e29047050a09fc3ca8741036e0c2202dc1f31b35002e01b8265001500a61ca88008017016c014800b167200ac5a68b5f136e25fc35782110b421bac5648f1b03023ac2005c03700560514005823100521d5c02d82590c8e01cc12882a305ae00cc14585c700221b7c37391f904ba3ec2039c0170056191c30681530f8e26dc61e85050eae01cc0b48a0d15f60ff417585c704161ba46b087eb063212ac0b34169802e00ac323860d02a61f1c4db8c3d0a0a25fc3ab80730dd6084475687eb063212ac25b8d1117222adc39081ff05d6059e523871f04a6102c7d440b3805602ca0a2c02b162600ac0a2914282bf00ac58941458056002c12c8029166e2d7c4db897f0eae057c118805b223e0ff410586e900562b1c59b81db03023c6a005c00b006d017600b86f10b523582018c6af0061002e30680290eae016c0a98073001600c455f801715f628343e389b7187a14146ec89b516f6305c4de8d8d233a183402e8d610fd616a41c882671282142c5c8876b06ea0ad454f8ae907ba2dfc0cd405d802e191c50686e90de236ac08a82671282142c769830f03062a7c2e3801115d23e8c090849b21b100c600b87c7136e30f42828dd9137a36344bf919d0dd6084475685a90532099c13b88ed128224ac2858d9b1c1e1dac0f9836c801700ac00b8b370052054c3e389b712fe016c563856f136a305c492890b11e61d5c039800b03b63c6c4f0879f0f4218dc31a844b00ba032c0b3854b0b42411c13183a3028a244c25788b319e9002e00b802b143a183437686ef012200c43d087a30016196c21681688053005c015817f043a2cbc5108b39168e2d34014805b159205f489281f3077e26dc4bf8c3d11de08b46888277125604246cd421d805209640bf83b5168d082e1a98efa83031e840c0417f8052082c599817f006d082e01b802902fe00ac00b802904b21834118805b02e62d1450a8f6d15861f1c0f989b712fe30f447988ef1a2207fc374809d02ca11020ffc3771b56171c145841282ff09641da402980522ce40bf8b3303fe1a8401b802b166e0ed42d09047013a0b0c4e38da5182e1c845f58b0a83ff00ac00b8b33166e35842d085a5076a2c920bfcb330dd2087a014c02b002e016c0148b4d159205f40f9817f1d6235841e187a10b420606225907d00b905fe5a386e9038a3b62054c563165d00a602d802902fe02a435081730d6600dc1da85a1208e027416189c71b4a305c39091028153005c33b8d610b4216940048abd076a2b0a004c0171ac216ac3e389b712fe3ab42d48c3d11de09dc495829911da233c08a8267136a2dec60b89bd189e249447981f31d620024146879f0a022a7c658836f015217ac69688e082ff00ac014805b02fe2b1c2b781db0f8e0f0c3cf87a10c6e18d44db844b00ba24944f081ff0056032c0bf87c7136a305c4db890b158e06040a241ff802e00ac25d84af02d10606015801702fe1f1c4da8b7b182e26f46278ac70cee098c1c98a6304162c0c10680bf02a23fdc59685dd0a722bc454f8d0709310516015801702ce287414c811511c624641e083a3015242d41b8880d052a092a018c02b143a05940a24029802e1ba402d867704d21f1c10e89b7137a26d44df897f187a23cc6278c1716f625dc01481ff0dee1bd46ec803104ce08fc55a8a9f06de31ec2f58181157a169430b85690c4908fe00b86f70f8e) (ReplayFast.packedGroup 6 0x50406780ff0dd6035c06080c51c5a043c086805b139a273c4e38d3711ea34fc16c8d8d182e076c1ad821306020f1c390808902060dcc494800103e63c6c32c879f08b202941f78987041100061f3822306c6233418788e7059210ac37580e709161dac18f8509086603c407985af000211641e285270569022632380ff019e0b8c08d8d9f19e209bc1c8841f08463d241a88da880b7033c07f842b0dd6043413f8d0b045a057404e8db9022a099c02b83910b422324496809f13b6277469b8d3f1b1a022408182c900b623a408487631b8e0aea084c72b06ea122c1ea831a811308c432383dd05c63d246d68387029601c40a6825d0b8e022416b409f819e03fc3758db904fe0434685822d04ce0dcc0dc8102811300441348e4c8027002406080c51c5a043c03f80cf0026018633b802307fe0146028875700c2271c60b81db06020f1c0a8809f0b4a14940c54051819e1ba408486470e6a1694292921702421b7c24681f5124a23944ec89d103b6089c1e38391071202241754013817a033c0478633002601440d6c36100c2271c60b81db06020f1c0a8809f0b4a149415a82c90641018604e8db90b4205aa028c3610c66033c0868051138e305c0ed8301078e0544030809f0b5e149419082c90475014606786f50dee0d84319810d045a045446d805102060b2410d824d035a276c4ec82430aee07b40e841ad872a088c1874051845a00c437a86f706c21d5c0b385a500a2089a0b3c23102cd01861b0875706020544030809e833b09740ce82510f91061e03c81ad07ea185a030c0310bba169437a86f7072a0d6c1fa806106de25bc0c342ad92e6276c1ca835b07ea0dbc0c3c1870c2d062e4888499031607fa00bc0170559086e00b821a86d3005c1b44007802e001a1b9c01706e50fce00b83f286f3005c1bc436b802e32da015c02b06d50d7e00b835e87db005c6ec42ed80560bb21f5c02b241900b6015802c8453005c1144355802e0d52190c01706410f9e00b8c30866b005c19a43c3805647e20d2c01703490ed600b8d6081cf005c07343b3802e306a1d1c0171db90e8600b8a9e873b005c4104395802e17821c9c02b0be50e2e00b8ca28703005c2ff437b802e163a1bbc0171e9d0dc60158fe286db005c71941cd802e07320b6c02b02d9010e00b804286b7005c35e43538056283a0efc02b03bd0d260159006861300ac4d64301802e46d217bc0171495053e015814e8293005c0a442f5802e238216fc02b19650b56015912085a7005c28d42bd802e400215ac0171a910a8e00b8a66852b005c7ad4191802e06420c3c017030d0a3e00b8504851b005c7914285802e272213fc01711dd09b600b84b084d7005c4ac42698056325a131c02b148d092600b889c848f005c45f4243802e228211fc0170f4908ee00b889e8467005c49e4223802e362a10fc017191908760158a1c8427005c405420b802e20320ffc0170afd07d600b857a83c3005c2c241db802e203a06bc02b01ad07160158af0819f00ac06741a380562b720cfc02b155d06360158b44830b00ac59f418180562cb20bfc02b169905f600b837082cb00ac59b4163802e1fa20aec0170fd5034600b87f0812700ac563407d80562c0a030c0170bba305c40789110dea1bdc2d28057006224ec1b78dd5031605941904051802e0c1445b82770bba18cc02889711312276464180c7101e0fd40c2836e80a3005c495863312fe0144719893d089e2f3c2404051924a23cc4bf806105ee0bd44c38092802700ac00b8633017a033c08683ff0596000c1cb898913b2320c0638dd306c601f41b788a711c6004c06887eb00a234744e689c704662284484909f02ba437a068c017072e0b2c37b8031045a16bc4e38163194624240ae8e1a802700ac00b80cf017a0ffc1cb810d002600c43f580511a3a273406681f51a6e088a018c6f70aa5004e00b8397059616bc0688162801305f4018910f0056005c018812900122cdc56a800b1662004c5998b61136e2c2c2928a0d187a141403b805d1bb209dc4da8b7b15d248647918475157d05f6015800900262ccc0058b3116c226dc61e8b250ac6090a018c00915aa002c009801700562cc45998077167237e40be8b25166e2d844da8c171016176460d83c7136e000c57d8b0b1dd608c412c82bf0826094411b825d006105f6015801718362cdc5b089b5182e202c0c989b7187a14144de898d1b1a28342f08563045a07dc8fb8277052e24cc1244013803e002c83287c7136e005c004817d1616149459c85e7006e002c5988a0d0f8e23844da872d182e017c55f817f15d248646c58013127905fe1e388590346066a0bec0370012002c56a90650056096459b87c7136e000c57d816b8462010404f837b0065027e04f8041210a3fe41c4825705d601ac128829b0065059e04f804121b1059600b852b0b4a12542c0409f853e1c0c1f54083802e16941904009806e00240058125013e1a9411d8167001221140b2800b024a027c35281290c1a25fc6638cbd02d614940418b0e82d7005c20386eb13f9059e00481650016049404f802b024a21140b48b4502523e3c0b3416980560b2465e8af082cf005c3198b6482cb007c004409f8056005c59f801f00ee2cec3e386eb136e30f400188450fd62bf41c883e304fa1eac0cf83868107005c31987c7136e)))) (q (q (ReplayFast.packedGroup 6 0x246c306836100b626d45bd89bd131a363458a8ae3059236c41b681331e3a060c0538be907b601ec08e40a785920c144548299118e099c48d88ab03f2031c65880f9004f029c45883da804b00940138cb113f10486089803702161834021836100b61c8409980e916c226dc61e83ed0d52017414789b516f6099c30a812115e62b2407a8d7882672c54090c84507c6045e34f827c81d31834004836100b62d844db8c3d07da1aa402e828f136a25144de898d1b1a249418b82e307ba443c58a8a2104ce045413b891b11b633e45648117238630fc1e2824f02320f6407485e506de0adc10a829c81d3149451086a9023a11a42b386890ac203a4558411d86de0adc11e41198a4a01e42f48133092a078208bc7211bc6190408c8d9e80b72d844db8c3d07da1aa402e828f136a305c4de8d8d0e460ecc775919d0426064c500826712360dbc7cd805a8227002419f8036818f0b2413386a9018e03ba085c009008600dc011810b13ea04940bd8adf159a1f1c265833e8217010c01b8039136e26d4479800316f62ffc57e8ab715ea042c6568ae1010f085c895803d010e2fc2085c60d062e443c3548b61136e26f44da8c3d11e6000c6c6898d182e0a3c5ff8af5160a0f9c39183b305ea17c42fb8295052e05d43d0809b0479016e354872307660bd42f6815b07ad00e651d8b611581004e1b08289007217dc0094047837e04a41188259069a455c18680b91fa1010e0118da300462cec56c88131c0626d45bd89bd131a016c1b08ac30d5a26dc50a803700862d1c09480a115da0b2410b912b161e0db45f8803d0aae03cc2a8818f1bae07341e2891d07b5010e085802316762b644098e03136a2dec60b89bd131a313c02d8ac30d5a002401b811315da085c0f781cf0742010c1b1852110fe011c1224113837e0f7418683a9210a348c2e482c50c3214b4724896480eb17c41e8807481df0a6413b88c703f227541e240c7843236c418f80ef0c29020e1f487bd06a20b8c7e582b31ac608ac78e8de280b72cec57f8ac30d5a0c0a028d141066e02f2011c05b00e6007c01b8e2d00b6043c0678677022e008c1ff80510181016e00f80c7010602f402d80bb0682046a041c05b010645f202dc0c700b6003402cc85900b1020e40980c680b7049c02d8037018e0034199802307fe0f7417f81b280b700dc04780c5018201fc0878e2d017a043406780c7001a008c1ff8633062e1d5c0b381ad0b4a149404186f50dee271c116805b044e0ab41788242821330f43ac8dd30239039e3a080e6820f017c0af40ed83ce0e2a073c7bf19ad035616480d481c301040bb825104a60bac15440c7a0ce007c06340cd991627b2063c0c700c201ce42c8072818f0024083801480e3485c204406f8a3e3adc8b48f931c8606f402482f909f6360c71880e680970f746ae4015801203047168061017a01fc067810d009603fc0a786eb0c8e03840378089023607cc68e839f002a040c164802b0b52099c02b80c7125a276c69b8d9a802b033c03f80ff0dd6046c0f98d1d07220d84323810d07ba0b8c7a48387025a095c137807116fe02ec00a84ab04c601ac09e85c6802b1bac68e839f0a4a0384133811504ee0424089850101da033400a82fc82273d3412441098a4a179c37587a105ce19644be897f182e2514488899f07ce017c1ad8235000e0af2063cbeb04460dd2048cc17128a0f9c7e640898c8e08c412c83fd0646171c008840b241e0672037c0091c5a0504025c06110b201cc03088590012030405e807f019e023c319804b00de0ffc0a285e70a4a02242d481630442273425790f281130024060806100fe02f442c808f009601bc1ff81450a4a033c0708633021a046c0f98d5506ee34744be839f182e2f8c4a2823b04ee017c14280c705ce17dc23382bc80df033c319810d0596000c1cb8a971312276468e89cd193e07b404882428097002403f808f0c661d5c0608061017a033c37486f70dea012c2f385250112044c08d81f300de091c1198381071623940818391058e07fa037c11b03e6030429285e7019e043416482cd059e040c1ee806f02120b9c13b839f07da27344e388f51da224441bd8d2a80df216482382c3074e01ba089c0c10a4a033c37a86f70dd2023c319810d0b421f9c2d58277023607cc08482e71aea08fa084c42901cf2164721851f1d6e45a47c98e49037a33440248965132d022629285e70c6602f4067810d07fe022416591d30b56030c396844280970024067807f0dea1bdc31980610c1a02f412c816b07fe0b2c001898913b2327c063811b03e628dc08981b111e201d4025823b0ab21a1a025c0cf017a0ffc1cb82cb021a1104771816111e2242411d909f0292149c29481cb07a2012a044c0bd019e04341ff8147059606c44e689c703da090c484852b07e50186004806101fe022409f811a813f12bc2168937130d0226004807f017a000403080ff0112023c06786eb021e04a409189cd05b2271c4888d37021a191c3a3802d091a098c255811b03e633c46cd839f05c90226067810f0252048c4e68d3718c607b437588fd0c66271c48885a5021a0304016852506d6261c216824301621b22030c01f0001004e390820a80030004009817280b709fc685822d04cd004e000800901820314716810f019e01840834001801202f403f8013029e) (q (ReplayFast.packedGroup 6 0x46c0b98f1b06aa027a005c005000200540028001001a000c3df8023066605040268c5b039208940a883b92399000e0058003000200341998127056619043de83e903c6020c3a68f251ca613dc00e8bc701ba282c194400b800a043c06780030252023c011800101fe02f403f8633024604bc4e382f30182149411d4003800a023c011814f0046001407f8e2d0e46043c0628005019e02f471680c10fde276400183ff187a0004005801580a2046a005c4610002003400280cf00160a9400b400180020054132806100a6005601e800107c6009413e87ab008600e400a4043874e377a01cd047007100f600283ff000a0004012910f0206033c05e800311fe0b2c0478015018200e4823803d0176035408d403d8e16443c0818641108a023c0df811b175a0f1c13d8dcc807309f43d48b56804b0054002810f004a030401c80050002043c09480cf0b4a0f8c05e8083020608bc164803d02a236b405f839101d900f6320846116ae384c1768d2300d2131420a40398aca02ea012c015000204a400280cf021e1694011808f01fe02f408683ff028e0b2c00181b1139a271c4cf81e712220304062802d0a4a0dac2d3848d048604d409b86310c7218ec230837907e20f2433886150dd21a843b181f702360ae413b4015800a023c011806100fe01dc011800501fe000405e8015221e040c067845f0235005606786eb0c6604a4165839701821494121826b047e27342258c2701a2436c17d4001802a014c0004015800a008c07f8153002900060028e2d0046053c00080c1004a046c0178005017600940478023029e38b407f80bd067e3bac2f389db13b234fc61e803901aa040a01cc0050046053c23086411c5a03fc047872307ba005c2d08b570a9605447e18870805f008c00280ff011e03040238eeb0a4a179c4ec89250c8230242308d23147e1b947968673091a102c046812d10e21a32012c023028100060128053000100960008005021e008c71680ff017a0434067808f0e46046c1a18141018203143f789db13b2277469f8d3b187a363461f91c3045a0a3c0fb8461022a09dc2bb82e7048618c423a81030016005e0028e2d019e05b404e83910dd228fc025400b8b42169419e4005801600dc13280048017002c00b81a28017002c012881315bd00960058017159e00140298ad5006e10340df817900462b644fa8005001a1efc1998025159a009e62d804d03920c34112908502a2473422e8497090d009600280370666003401285e70a4a1bac35a8711004e267c4ec83e700ea017c11a8929007227344e38d37122200f401785ab026207fa01ec05507a500be13385a904da0da415a802f03e900e601181fb02ba16a41004027800a00dc199800d004a1bac35a860d004625fc61e8c6703f616842d585a900da099c02b8417128224b426b850b1b36110c11c805f1ae61daa012c25900da105c13a851304e1005e409800b800a014c00540098ace067a003c217136e26d401e823316f61c94198831e800b008c002818d030a068c01b8009033e0d145b089b516f6024c003910f038a085c0ef4007800e00140498023031a06140d18009033e0d145b089b516f600dc16a815f221e03540e240138ace057a004c023000a06340c281a3043a00dc4098093007226d45bd801306c20024422910f02d20714043815e8013004c003c023000a06340d18813007226d460b800901260614354821d006e0e4c0bf82f50416064c0af85e707ce00f400381c48027008c002818d0346204c01c8093030a087401b807d05aa0b2c05081c522560f2c0af829105ed0016009800510262b5a009c005001a00dc0118013024a0d24320801705c60f745678567153606fc2308c09067e0c346919085069a28fc6d79147071e068417c4017806e004c09280230692010c56f86411eba27d43548005159a2b3c559840d002e01142f3852513b6276469d8c3d124a470c61f87d108c230246918673004a16a4283904b0119009623d81ff026e0f0200bc12500460cfc1a44013902600160118005024a05ec3e389b5182e01140028ad7008600dc0928adf0766008c0bd8f5d05ea064c3e389f50216002456785ef000e04ac56540078c8226d460b83c706c20c5c17180130bee0cd43748016800b042c1b08043006e18340028a11161a044c2928007168221141f1910f15d60b2401c8ac1136e26f44da86b503de24941198d8d16f6251402e809b00ae099c49a8025004e016c2f2811c80b7284402b8935004e0c1448f88b704ee2b04164852500b601ec1ed8d01063603cc1078139016e078202dca1104ce2b0435a811c804f149403c85e901ea0442012c721022d001e0898005161a010c2f380071f560bd2003c113000a2c342f388070a4a284408583610086008c395872900722b044db89b50d6a30f44928c17128a017414783ed079e015c435818f126a0af40038090802f019460e8011046e052c86c400582160d840048651008600dc30686a916c226dc4de89b5187a23cc492898d182e2dec147811300ba0fb402d80e9004a045413b812119f2029c29291c305ce005c1198119000a11d429e827d0f521eac1f1834d1b5a0e1c052825701450016002802504ee0b9c18288a90532231c133891b156a07e407780f3004e32c2053cb61136e30f414786a900ba0fb4479802504ce) (ReplayFast.packedGroup 6 0x40a882db1cde005409d85c9076e3fbc238803f1c6100d601c9205068e050a013c001001e013c80283b7005e00da010c001004e00840034027800200d40038333006e0b6c0138e6f1b060152028ccd11b061e4a01cc19f068e024a01ac001000e00840038035009200dc199801d80020ec400e90470b920edc7da8fef04f20f940fe853f1466021200ec00110b2390c00a801d1c9225945f090d104f100d60008097006d008601a8e6a802f2b241a38ab080270a7c0008d83046e19941209114801300043d382db1cde2f847f7806b1f8a0b0c141808a800f002400b800704ca02ca004c00700a6005c009818d02fe05945af89b5182e008400482df020d002600080070f7e008400b8013031a05945af89b5182e05fc0af805f078e30b40ac80390011008600b8013031a05945af89b516f6305c0bf807d004207147208e9d0aaa057a010c047000d004e00380530002005c0b2817f000e024c1df89b5182e01cc0c08021185e004c16f40218462005c0b28093077e26d45bd8c170eae01f40038677004201440e2405980020d9c2444057982a311a02ac00106960b6c737873510b2025c1d8803d1bfa0d94886826100d6021424e86e2809b0004323804d0dc20dfc7e282e1223a039432a808480a30b441e683a303220b4a023c231004319ac0004017800e03ec00080071bfe000401a805100421ba400b81730f8e26dc4bf8c472262011c6d14051800200843748017000e014c11883c302e6191c1f787c7076a19ac17089b50b4200d45bd8037002a04ec12a81fd03ca083488c909d150635346008b14808f132c88c402180a2011c0148017000e014c0b987c7136a2dec8988da32232008426580cd1d39014600080070c8e08c41f782e10f66013401b918904b2026412a81fd0dc21a540f2404d8462191c034829f04b5011e0148001000e01241a5801700a6011601b803d002a443482385c9010a14fc1db8fef08e2121401fc61f0c42109a01ec7bf01a500ee1188004805f0004823850d00d5005e0038073006d004e35f82db06960cbc3df864711ee069c0738471007e06a2006c00105b6041401d4007800e002e0148013033d001e0068037000e0004230827d0cbe1ea40404007800200bc03b87c7136e25fc6638c3d001a00dc8878129006a00f402e80170fa2001c5988aa915d61bac10882d102ba16842d58391002a045413b801d038624ac17084811b360a340f386350a020c4c28380eb019602d2003c00d005e00dc88780770f8e00f44db8017025225fc663827d136e25fc3d4800b15d22c2c55f82d1000d005e0178077001a04a402e87c7136e25fc6638c3d15fa2bec7f88633042205742d58016807b000401a802f1b4500e600080e3064a4432017c01f001900a601a8000802f000c57d80290a9d0036006818502fe00e40178393031a1aa417a85e702bd00360068017160a00e40178b41168e2d847328a21159200f457982d1162a001e2928006802f000400b802f0072011402387c7006a38140cc4047936a008460b83cd079d011601b800d007b00041a582db1cde1044000846300d21c241b3813a807300dc19f800c805f00dc0c4800c804f000442c82db06960ec47378cab0822118c2e483671e7a152426a8753010a125c33983e50616108420f81b70755009600088590696019c0de82731f6a0ce41f2402385562b0a010c9f909962bb200bc00d002e1f1c57a8afd136a305c01b833f1dd6062457f401795fa1ab455b400f80020d5c101400d801a05940c286a50c66057c0bf807d0f8e26dc4da8925182e00dc00785250bce017c5f5823307260da442c85a100dd003e000800d006e057c118825913ce0022006c001001a2c2c2b38035154d0036006800f16822c545828af30c661a943e382f71591003e000800f161a159c00b400f8002008401b86a50f8e26dc4bf8cc7001e0fac0118af48043000401b823104b2003405c8607002b0264000400d801a0054832800116722cc458580370bce0d2c16d8e6f05ea1c846fc8d8310b20ec41b2904700dd0056000800d046200dc12c89e703350036012800d168200548328a110f8e132c59d819900b200da00ad065000228443e389b712fe30f463380370c1a005459d82110dd605741c883191a8612ec8d8400d8002003458a86a50f8e26dc4bf8c3d0152009c5a386eb18c600840ae402780022c5404b8bae802b0004118825906460f941a582db1cde360c7da800104620a7c11b824101b20c42006c02500021a943e389b712fe331c00791cf136a305c3198c3d005226f44c68109001a10ac118803704b2279c0138da3000208c412c8323069600547da82c1046e004414582be804f0f1c1f281db0bb20c72012c3eb15ea00dc0008023812e445a00bc0351551005600083b110b20d2c14986e919a21e4a006c6a50f8e26dc4bf8633187a00a41da831902b9002e10886eb0b42018a002c00105b63f1c71b80852219000e177800180460014000800d0006002c08d80a100a1002e0028001002a008c000800d00161efc0018333000a06fc01381408017000c000800d221e00140008015000600140118e2d001600bc0a0400b800a000c000800d0046443c0a740038016014c001400b800a043c01180ff019e01fc00581290b4a048c4e689c71a6e244401680cf004603fc03f86eb017a))) (q (q (ReplayFast.packedGroup 6 0x8c4023810300fe1bac0b9811b01e20cec74e81dd11fe34fc087897f187a276c12c81631b922dcc72082230a8a0eec1ba85d901961e7c22c8359056100260048015001d0026001808f003a004c03f86330182006c00181030236085c001827d0f561ea409485250206055c04c80c700d602ec19d80f100120f8c021401b801a001c0018005018201fc3758129021e16942b2835f0176006c0b8401d80260194036910f016a00743208087056608ac03e809108c2037a00ec00d000a000c0038017002604a4887810f0b4a0c5c047807f00ee04bc37581230c66271c1518911023607c40f580c1005a14941b584af085a0ad428380b10165004e00280030026053c00ac46100b202f4691904700d2152a009c003000a053c007c00f024d0036002800301fd002e3d08656800b0014029800b00e60012005c127003e000c003800b020602341ff8097021e015403380051c5a024c00685a50bba39044ec8c3d1e32466437483910e6a1394056400d8006001c0058103011a0ffc71683cd012e003406292110722013a006c0050dd21cd4026400b801a001600f80048013000c08183ff02e23534482823e800b419c00280090026002c05c851f00c221640378e37208e173405382c300a1004e00183ff00120014047807f0c6638b404b80bb0182149408d800b020605c41e6833b0739002e04b804900da0072004c009011a049a004c0031c5a001408785dd0eae00241ae816e8013000c003811b07fe38b408785dd0b4a023c03f8633001202ec05280c10722149460789cd138e090c60b891106d2087a004c003000e005c03f86a707fe17742d28633001603f41098d670dee1bd44ed89d9073634ec4928277228a30fc341848106560022005c003000e0ffc2ee85a50e5a1cbc0048003000e005c397872d00fe1a9c2ee85a50c6636e478c89cd138e276469b89111ba6076c5ef836900160d8a004c003000e005c03f86f70dea00244ec89df187a25dc3ac81870061002600380170dea1bdc6e981db0452081422189d1035e290a002c009028a002400280b904b208c403c8014800b01b401282590462001419187a707ca004c05140098082000c004810307fe043c03f8e2d011e046c3538217018203144c1816f13b634fc69d900d0aba324a004c06d00ca01ec013803b0f4e004c004402780ca01b403d8081013a020c02d82070c9e004e1188012804708c4040808b053e020a00bc0030219001e06780038046014c00181730046009c0248007002e01c401b40238052000c00f8022805300a483280038006001c02283e3016e00d413783e3013e017403086411b5a453402b80d51e3a20540ca810080af1904030805d1b5a453469182a10129011600180530052000a01ad067000500a60038045000e03a402e8027015201b41ee8f4902aa369c1934019808636b407b400b83d6120411d40038006002a00bc01f000e08c40b5805d0082038414d82af11f1000e00380030052018c3dd812900c2191c01a8747229a0f0c6f180a107ee0062001c029004e02ac00b80032261005e00380610c8e009c3df914d04be089401e834f017e015c0d5400380c600a433b80271cd61f1c4db897f002e368c19680271cd6000c0578ab48157001c0148089006d01c63238735242e411c00a811f05d1018e003805d0052009c03086470e6a03a490b804b1cd601c43748d83076a01a42d08063019a05ac3fc905d05d101c690b80d50156102c066806900e100a6014800700c2017404f83e31b5a010c0668faf01a6172401b4029804e00a407340418462018402e804b0172039406c8fc501c500c6018836e8053009c003804b1cd603a402e8061017238dc0538cd1002200a40d286e90156054404280d900ea03347e280430dc613b42024029800e012c05c80290b421694020885900dd029e02e80a707c2036a020c0271c3100a600380611c6e01740138231008200a407080d10191012e02e804b1f8a02a2074c3df04ba02da073c3710ace0d4a01ac7bb00c2191c3a380ab2299008e01a802281cb018411887b281c7193c1be400380060fe2057c003015d0006286800081bf0d9c00040dd870a000206cc3bd000103561c6800081a707a400040d19e860002066c1970001025e04b8000818f075c00040bd8cbe000205bc681000102b60568000816b0a1c000404f809e0002059c00303b102a66a18000814f071c00040a58cc20002051cfb50001028679d8000813f30cc0004085810a000204ec2a70001026e17080008133365c00040959de20002049c1d5000102463338000811b46e4000408b93ce0002043c7910001020e5f0800081034314000407d9ee6000203dce6f000101e6303800080eb28ac000406d86960002034c0e50001019e071800080cb0b6c000406386260002030c2dd000101761d2800080b70edc0004057860e000202ac3570001011605c800105ba19041178bf71c2100fe00080e30462279c2a3829b053e114c03588bd03fa05340e940298002010412f8e9f0c9e0ebc38183ac803700041ab83a5025230cc1f186811f8a09bc18a841d01be06d400d401780ae2852003c017000e00a404a8e6a806b1aa47d540218e92094c4f540178002001c19980271cd60b6c73780170822118c01b8d2300b1005e0008007004e39ac024801700420ccc02280348073) (ReplayFast.packedGroup 3 0xfc00480050462003c323808900ba03a406e80a701ae0f0c2e3801103823824010825308460c2437383830065003e004800d000a000c0038017001e0ffc716807f0dd605cc08d86470026040c0b883cd0e2203042f3802b00be030c90885ab0b52276431a863707320454485850711b6092c0be4013800600240028e2d00ca01b4060807b0026043c00a803d009201d401c8084802b02740528281005d004e001800d000e005c29285e700fe1bac09185a501fa3c644e3872913b2244402f81ff088a0da409b84590569003e004800307fe38b402383ef02e2026c00780230175003e00280090006001c00680170182)) (q (ReplayFast.packedGroup 2 0x134c000400b800a001c0068003001238b4008800f0182179c009810f00fe1bac0b9811b011a012c05d804902060cec00a83c70816017c7c384730a26276c4be84851a7e112c0058bb2802b017403080188027000c0068007001e01fc09189c7000e000c71685a500c20304292805d03750046004800f07de) (ReplayFast.packedGroup 1 0x900a600240058265000e00340018009000a002c094807f021e048c4e389110e8e191c060802d0aca123405d853304c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469695 : (runProg 6 (evenMask 217) (s2469695,get4 s2469695 0) p2469695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h64 h84 h96 h100 h106 h107 h117 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469695 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3208 u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,(R Z3919 u107 107),Z880,Z880⟩,(R u96 Z1616 96),Z2424⟩,⟨⟨(R u71 Z302 71),Z3355,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4001,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1844 100),Z2613⟩,⟨⟨Z512,Z3575,Z512,Z512⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,(R u117 Z2781 117)⟩,⟨⟨Z682,Z3778,Z682,Z682⟩,Z1466,Z2300,Z2899⟩⟩,⟨⟨⟨Z35,Z3254,Z35,Z35⟩,⟨Z935,Z3937,Z935,Z935⟩,(R u96 Z1636 96),Z2476⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3410,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),(R Z4022 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,Z2647⟩,⟨⟨Z574,Z3611,Z574,Z574⟩,⟨(R Z1347 u59 59),Z4138,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2061,Z2806⟩,⟨⟨(R u71 Z727 71),Z3828,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1502 u32 32),Z2329,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3298,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3961,Z974,Z974⟩,(R u65 Z1679 65),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u65 Z408 65),Z3479,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u96 Z1198 96),(R Z4042 u84 84),(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,⟨Z1389,Z4157,Z1389,Z1389⟩,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2839⟩,⟨⟨Z787,Z3864,Z787,Z787⟩,Z1525,(R u106 Z2361 106),(R Z3050 u107 107)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3319,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z3979,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u106 (R u100 Z1733 100) 106),Z2570⟩,⟨⟨(R u106 Z460 106),Z3522,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u121 Z1252 121),Z4063,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1971 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3739,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,(R Z2196 u59 59),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z835 65),Z3886,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1563 96),Z2390,(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3231,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z895 u84 84),Z3923,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u96 Z1620 96),(R Z2433 u107 107)⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4007,Z1110,Z1110⟩,(R (R u100 Z1850 100) u108 108),(R Z2619 u59 59)⟩,⟨⟨(R Z526 u107 107),Z3589,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1309,(R Z4124 u107 107),Z1309,Z1309⟩,Z2025,(R u117 Z2785 117)⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2304,Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3258 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u84 84),Z3943,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1640,(R Z2484 u108 108)⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4026,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1900 u69 69),Z2652⟩,⟨⟨(R Z578 u108 108),Z3633,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1370,Z4143,Z1370,Z1370⟩,(R u57 Z2080 57),Z2814⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,(R u96 Z1510 96),Z2337,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3302,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,Z1687,(R u121 Z2528 121)⟩,⟨⟨Z417,Z3498,Z417,Z417⟩,⟨(R u57 Z1220 57),(R Z4047 u84 84),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),(R u100 Z2690 100)⟩,⟨⟨Z619,Z3719,Z619,Z619⟩,⟨(R Z1400 u32 32),Z4165,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R (R u106 Z2168 106) u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z802 1),Z3874,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,(R u106 Z2366 106),Z3083⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3324,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1763,Z2583⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨(R u121 Z1260 121),Z4070,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1440,(R u44 Z2242 44),(R Z2884 u64 64)⟩,⟨⟨Z847,Z3901,Z847,Z847⟩,(R u96 Z1567 96),Z2395,(R (R Z3179 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3236 u59 59) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z3927,Z902,Z902⟩,(R u96 Z1624 96),Z2437⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1857,Z2627⟩,⟨⟨(R u44 Z540 44),Z3596,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1319 u122 122),(R Z4129 u107 107),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2040,Z2790⟩,⟨⟨(R u7 Z704 7),Z3792,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1481,Z2315,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z3947,Z952,Z952⟩,(R u1 Z1653 1),Z2488⟩,⟨⟨(R u1 Z385 1),Z3437,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1156 71),Z4031,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2660⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,⟨Z1374,Z4147,Z1374,Z1374⟩,(R u121 (R u106 Z2098 106) 121),(R Z2829 u53 53)⟩,⟨⟨(R Z760 u32 32),Z3841,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1514,(R Z2351 u42 42),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u96 Z3306 96),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1034 117),Z3971,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1720 100),Z2541⟩,⟨⟨Z433,Z3508,Z433,Z433⟩,⟨(R u57 Z1229 57),Z4054,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),(R u117 Z2732 117)⟩,⟨⟨(R Z628 u69 69),Z3725,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1407 96),(R u44 Z2174 44),Z2849⟩,⟨⟨Z814,Z3878,Z814,Z814⟩,Z1550,Z2371,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3331,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z3987,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1775 100),(R Z2591 u122 122)⟩,⟨⟨Z484,Z3563,Z484,Z484⟩,⟨Z1270,Z4075,Z1270,Z1270⟩,(R u71 Z1993 71),Z2767⟩,⟨⟨(R u70 Z667 70),Z3759,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1454,(R u44 (R (R Z2249 u36 36) u42 42) 44),Z2888⟩,⟨⟨Z858,(R Z3905 u84 84),Z858,Z858⟩,Z1572,Z2401,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3244,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z913,Z3933,Z913,Z913⟩,(R u96 Z1629 96),Z2464⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4015 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,Z2642⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨Z1328,Z4133,Z1328,Z1328⟩,(R u100 Z2048 100),Z2794⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2325 u125 125),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z3294 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z962,Z3951,Z962,Z962⟩,(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1176,(R (R Z4038 u84 84) u107 107),Z1176,Z1176⟩,(R u6 Z1921 6),Z2675⟩,⟨⟨(R Z601 u5 5),Z3663,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1379,Z4152,Z1379,Z1379⟩,(R u106 Z2148 106),(R u117 Z2835 117)⟩,⟨⟨(R u96 Z777 96),Z3860,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1519 96),Z2357,(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u96 Z3310 96),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z3975,Z1041,Z1041⟩,Z1725,(R Z2563 u58 58)⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨Z1237,Z4059,Z1237,Z1237⟩,(R u7 Z1962 7),(R u117 Z2739 117)⟩,⟨⟨Z633,Z3732,Z633,Z633⟩,(R u96 Z1414 96),Z2181,Z2860⟩,⟨⟨(R u65 Z828 65),Z3882,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1557 u32 32),Z2382,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z3997,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1828 100),Z2595⟩,⟨⟨Z496,Z3569,Z496,Z496⟩,⟨(R Z1291 u58 58),Z4082,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),(R Z2776 u53 53)⟩,⟨⟨(R u70 Z674 70),Z3763,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1459,Z2289,Z2892⟩,⟨⟨Z868,Z3909,Z868,Z868⟩,Z1578,Z2412,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3209 u122 122) u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z889,(R Z3920 u107 107),Z889,Z889⟩,(R u96 Z1617 96),(R Z2429 u107 107)⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4002,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1846 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨(R Z522 u107 107),Z3577,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1298,Z4088,Z1298,Z1298⟩,Z2011,(R u117 Z2782 117)⟩,⟨⟨Z686,Z3780,Z686,Z686⟩,Z1468,Z2301,Z2900⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3255,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3938,Z937,Z937⟩,(R u96 Z1637 96),Z2477⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3412,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4023,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u117 Z1890 117),Z2648⟩,⟨⟨(R Z575 u108 108),Z3613,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1348 u59 59),Z4139,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2064,Z2811⟩,⟨⟨(R u71 Z729 71),Z3829,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1505 u32 32),Z2331,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z3299 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z975,Z3962,Z975,Z975⟩,(R u65 Z1681 65),(R u121 Z2522 121)⟩,⟨⟨(R u65 Z409 65),Z3488,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u96 Z1204 96),(R Z4044 u84 84),(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,⟨Z1390,Z4162,Z1390,Z1390⟩,(R (R u106 Z2165 106) u108 108),Z2840⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,Z1526,(R u106 Z2362 106),Z3052⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3320,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z3980,Z1057,Z1057⟩,(R u106 Z1736 106),Z2571⟩,⟨⟨(R u106 Z463 106),Z3524,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u121 Z1255 121),(R Z4067 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1974 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3741,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1429,(R u44 Z2229 44),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z837 65),Z3897,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1564 96),Z2392,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3232 u59 59) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z897 u84 84),Z3924,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u96 Z1621 96),(R Z2434 u107 107)⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1851 100) u108 108),Z2624⟩,⟨⟨Z527,Z3591,Z527,Z527⟩,⟨Z1312,(R Z4125 u107 107),Z1312,Z1312⟩,(R Z2033 u36 36),(R u117 Z2786 117)⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2306,Z2904⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3259 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u84 84),Z3944,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u1 Z1644 1),Z2485⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4028,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2654⟩,⟨⟨(R Z579 u108 108),Z3635,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1371,Z4144,Z1371,Z1371⟩,(R u57 Z2081 57),Z2815⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,(R u96 Z1511 96),Z2339,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u96 Z3303 96),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3966,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1693,(R u121 Z2529 121)⟩,⟨⟨Z421,Z3500,Z421,Z421⟩,⟨(R u57 Z1223 57),Z4048,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),(R Z2695 u84 84)⟩,⟨⟨Z622,Z3721,Z622,Z622⟩,⟨(R u96 Z1402 96),Z4166,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u117 Z2845 117)⟩,⟨⟨(R u1 Z804 1),Z3875,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1546,(R u106 Z2367 106),Z3087⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1768 u36 36),Z2586⟩,⟨⟨Z477,Z3548,Z477,Z477⟩,⟨(R u121 Z1261 121),Z4071,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1979,Z2764⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1450,(R u44 (R (R Z2244 u36 36) u42 42) 44),(R Z2885 u64 64)⟩,⟨⟨Z849,Z3902,Z849,Z849⟩,(R u96 Z1569 96),Z2396,(R (R Z3180 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3237 u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z3928,Z903,Z903⟩,(R u96 Z1625 96),(R u44 Z2446 44)⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1863,Z2629⟩,⟨⟨(R u44 Z542 44),Z3598,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1320 u122 122),(R Z4130 u107 107),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u100 Z2042 100),Z2791⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2317,Z2909⟩⟩,⟨⟨⟨Z88,Z3291,Z88,Z88⟩,⟨Z953,Z3948,Z953,Z953⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3441,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1158,(R Z4032 u84 84),Z1158,Z1158⟩,(R u6 Z1915 6),Z2662⟩,⟨⟨Z593,Z3645,Z593,Z593⟩,⟨Z1375,Z4149,Z1375,Z1375⟩,(R u121 (R u106 Z2100 106) 121),(R Z2830 u53 53)⟩,⟨⟨(R u96 Z768 96),Z3854,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1516,(R Z2354 u42 42),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3307,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z3972,Z1035,Z1035⟩,(R u106 (R u100 Z1721 100) 106),Z2548⟩,⟨⟨(R Z443 u42 42),Z3509,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u57 Z1231 57),Z4055,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),(R u117 Z2733 117)⟩,⟨⟨(R Z630 u69 69),Z3727,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u96 Z1408 96),(R u44 Z2175 44),Z2850⟩,⟨⟨(R u65 Z821 65),Z3879,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,(R u106 Z2372 106),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3333,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1086 70),Z3988,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1778 100),(R Z2592 u122 122)⟩,⟨⟨Z490,Z3564,Z490,Z490⟩,⟨Z1271,Z4076,Z1271,Z1271⟩,(R u71 Z1994 71),Z2768⟩,⟨⟨(R u70 Z668 70),Z3760,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2276,Z2889⟩,⟨⟨Z860,(R Z3906 u84 84),Z860,Z860⟩,Z1573,Z2404,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,Z3934,Z916,Z916⟩,(R u96 Z1630 96),Z2470⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3401,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4016,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u117 Z1881 117),Z2643⟩,⟨⟨Z556,Z3608,Z556,Z556⟩,⟨(R Z1344 u59 59),Z4134,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u100 Z2049 100),Z2796⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R Z2326 u125 125),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3295,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,Z3952,Z966,Z966⟩,(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z402 65),Z3470,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1184 u32 32),(R Z4039 u84 84),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1923 6),(R u100 Z2676 100)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1383,Z4154,Z1383,Z1383⟩,(R u106 Z2150 106),(R u117 Z2836 117)⟩,⟨⟨Z778,Z3861,Z778,Z778⟩,(R u96 Z1520 96),Z2358,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3311,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u117 Z1043 117),Z3976,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u106 Z1727 106),(R Z2565 u58 58)⟩,⟨⟨(R u106 Z454 106),Z3517,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u121 Z1246 121),Z4060,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1965 7),(R u117 Z2742 117)⟩,⟨⟨(R u6 Z635 6),Z3733,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2183,Z2863⟩,⟨⟨(R u65 Z830 65),Z3883,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1558 u32 32),Z2383,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3351,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z3998,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1831 100),Z2606⟩,⟨⟨Z501,Z3570,Z501,Z501⟩,⟨(R Z1292 u58 58),Z4083,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),(R Z2777 u53 53)⟩,⟨⟨(R u70 Z676 70),Z3767,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1460,Z2297,Z2896⟩,⟨⟨Z870,Z3910,Z870,Z870⟩,Z1586,Z2416,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3210 u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u84 84),Z3921,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u96 Z1618 96),(R Z2430 u107 107)⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4003,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1847 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨(R Z524 u107 107),Z3579,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1301,Z4089,Z1301,Z1301⟩,Z2013,(R u117 Z2783 117)⟩,⟨⟨(R u7 Z694 7),Z3783,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1471,Z2302,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3256,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3941,Z939,Z939⟩,(R u96 Z1638 96),(R Z2482 u108 108)⟩,⟨⟨Z368,Z3413,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4024,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u117 Z1892 117),Z2649⟩,⟨⟨(R Z576 u108 108),Z3620,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1356,Z4140,Z1356,Z1356⟩,(R u57 Z2076 57),Z2812⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1508 96),Z2332,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z141,(R u96 Z3300 96),Z141,Z141⟩,⟨Z976,Z3963,Z976,Z976⟩,(R u65 Z1682 65),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z411 65),Z3491,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1212 u84 84),(R Z4045 u84 84),(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R u70 Z1940 70),(R u100 Z2685 100)⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,⟨Z1391,Z4163,Z1391,Z1391⟩,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2841⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2363,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),(R Z3981 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,Z2579⟩,⟨⟨(R u106 Z466 106),Z3540,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u121 Z1257 121),Z4068,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1976 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3743,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R u44 Z2230 44),Z2882⟩,⟨⟨Z840,Z3898,Z840,Z840⟩,(R u96 Z1565 96),Z2393,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3233 u59 59) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z3925,Z898,Z898⟩,(R u96 Z1622 96),Z2435⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2625⟩,⟨⟨Z529,Z3593,Z529,Z529⟩,⟨(R Z1317 u122 122),(R Z4126 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z2034 u36 36),(R u117 Z2787 117)⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1479 u125 125),Z2311,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3260 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u84 84),(R Z3945 u84 84),(R Z948 u84 84),(R Z948 u84 84)⟩,(R u1 Z1647 1),(R Z2486 u108 108)⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),Z4029,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),Z2656⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨Z1372,Z4145,Z1372,Z1372⟩,(R u57 Z2083 57),Z2823⟩,⟨⟨Z746,Z3839,Z746,Z746⟩,Z1512,Z2343,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3304,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3967,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1699,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z424,Z3501,Z424,Z424⟩,⟨(R u57 Z1225 57),Z4049,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R u117 Z2729 117)⟩,⟨⟨Z625,Z3722,Z625,Z625⟩,⟨Z1404,Z4167,Z1404,Z1404⟩,(R u44 Z2171 44),(R u117 Z2846 117)⟩,⟨⟨(R u1 Z806 1),Z3876,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1547,(R u106 Z2368 106),Z3096⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z3985,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1769 u36 36),(R Z2588 u122 122)⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨Z1263,Z4073,Z1263,Z1263⟩,(R u71 Z1988 71),Z2765⟩,⟨⟨(R u70 Z661 70),Z3757,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1451,(R u44 (R (R Z2245 u36 36) u42 42) 44),Z2886⟩,⟨⟨Z854,Z3903,Z854,Z854⟩,(R u96 Z1570 96),Z2398,(R (R Z3181 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3242,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3931,Z905,Z905⟩,(R u96 Z1626 96),(R u44 Z2448 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1126 7),Z4013,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1875 u5 5) u53 53),Z2638⟩,⟨⟨(R u44 Z543 44),Z3599,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1321 u122 122),(R Z4131 u107 107),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u100 Z2043 100),Z2792⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2320,Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3292,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z955,Z3949,Z955,Z955⟩,(R u1 Z1656 1),(R u57 Z2496 57)⟩,⟨⟨Z391,Z3443,Z391,Z391⟩,⟨Z1163,(R Z4033 u84 84),Z1163,Z1163⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨Z1377,Z4150,Z1377,Z1377⟩,(R u121 Z2107 121),(R u117 Z2833 117)⟩,⟨⟨(R u96 Z771 96),Z3858,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1517,(R Z2355 u42 42),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u96 Z3308 96),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1037 117),Z3973,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1722 100),Z2554⟩,⟨⟨Z450,Z3510,Z450,Z450⟩,⟨(R u57 Z1232 57),Z4056,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,(R u117 Z2736 117)⟩,⟨⟨(R Z631 u69 69),Z3729,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1411,(R u44 Z2177 44),Z2857⟩,⟨⟨(R u65 Z824 65),Z3880,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,(R u106 Z2374 106),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3335,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),(R Z3995 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1784,(R Z2593 u122 122)⟩,⟨⟨Z493,Z3566,Z493,Z493⟩,⟨Z1274,(R Z4080 u107 107),Z1274,Z1274⟩,(R u71 Z1997 71),Z2770⟩,⟨⟨(R u70 Z670 70),Z3761,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2280,Z2890⟩,⟨⟨Z863,Z3907,Z863,Z863⟩,Z1575,Z2410,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z921,Z3935,Z921,Z921⟩,(R u96 Z1634 96),Z2471⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3403,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1132,Z4017,Z1132,Z1132⟩,(R u117 Z1884 117),Z2644⟩,⟨⟨Z564,Z3609,Z564,Z564⟩,⟨(R Z1345 u59 59),Z4136,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2051,Z2797⟩,⟨⟨(R u71 Z723 71),Z3826,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1499,(R Z2327 u125 125),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3296,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z972,(R Z3959 u107 107),Z972,Z972⟩,(R u65 Z1675 65),(R Z2511 u53 53)⟩,⟨⟨(R u65 Z403 65),Z3472,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1187 u32 32),(R Z4040 u84 84),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨Z609,Z3684,Z609,Z609⟩,⟨Z1384,Z4155,Z1384,Z1384⟩,(R u106 Z2152 106),Z2837⟩,⟨⟨(R u96 Z781 96),Z3862,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1522 96),Z2359,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1045 117),Z3977,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u106 (R u100 Z1730 100) 106),(R Z2567 u58 58)⟩,⟨⟨(R u106 Z457 106),Z3519,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u121 Z1249 121),Z4061,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1967 7),(R u117 Z2745 117)⟩,⟨⟨(R u6 Z638 6),Z3735,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1420 96),Z2185,Z2871⟩,⟨⟨(R u65 Z832 65),Z3884,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1561 96),Z2385,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3352,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z3999,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1837 100),Z2607⟩,⟨⟨Z503,Z3572,Z503,Z503⟩,⟨(R Z1293 u58 58),Z4084,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),(R Z2778 u53 53)⟩,⟨⟨(R u70 Z677 70),Z3775,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1462,Z2298,Z2897⟩,⟨⟨Z876,Z3911,Z876,Z876⟩,(R u96 Z1614 96),Z2418,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z894 u84 84),Z3922,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u96 Z1619 96),(R Z2431 u107 107)⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4004,Z1105,Z1105⟩,(R (R u100 Z1849 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨(R Z525 u107 107),Z3585,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1306,(R Z4123 u107 107),Z1306,Z1306⟩,Z2019,(R u117 Z2784 117)⟩,⟨⟨(R u7 Z695 7),Z3784,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2303,Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3257,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3942,Z942,Z942⟩,(R u96 Z1639 96),(R Z2483 u108 108)⟩,⟨⟨(R u1 Z370 1),Z3415,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4025,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1895 117),Z2651⟩,⟨⟨(R Z577 u108 108),Z3632,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1369,Z4141,Z1369,Z1369⟩,(R u57 Z2078 57),Z2813⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1509 96),Z2333,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3301,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z977,Z3964,Z977,Z977⟩,(R u65 Z1684 65),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u65 Z412 65),Z3495,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1216,(R Z4046 u84 84),Z1216,Z1216⟩,(R u70 Z1941 70),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3718,Z618,Z618⟩,⟨Z1395,Z4164,Z1395,Z1395⟩,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u117 Z2843 117)⟩,⟨⟨(R u1 Z798 1),Z3873,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2365,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1067 6),(R Z3982 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1760,Z2580⟩,⟨⟨Z468,Z3545,Z468,Z468⟩,⟨(R u121 Z1258 121),Z4069,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1977 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1431,(R u44 Z2233 44),(R Z2883 u64 64)⟩,⟨⟨Z845,Z3900,Z845,Z845⟩,(R u96 Z1566 96),Z2394,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3234 u59 59) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z3926,Z900,Z900⟩,(R u96 Z1623 96),(R u44 Z2436 44)⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1854,Z2626⟩,⟨⟨(R u44 Z531 44),Z3595,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1318 u122 122),(R Z4128 u107 107),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2039,(R u117 Z2788 117)⟩,⟨⟨(R u7 Z703 7),Z3791,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1480 u125 125),Z2313,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u84 84),(R Z3946 u84 84),(R Z949 u84 84),(R Z949 u84 84)⟩,(R u1 Z1649 1),(R Z2487 u108 108)⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4030,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2658⟩,⟨⟨Z584,Z3642,Z584,Z584⟩,⟨Z1373,Z4146,Z1373,Z1373⟩,(R u121 (R u106 Z2096 106) 121),Z2824⟩,⟨⟨Z752,Z3840,Z752,Z752⟩,Z1513,Z2345,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u96 Z3305 96),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1029 u5 5) u53 53),Z3968,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,(R (R Z1715 u36 36) u42 42),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨Z427,Z3505,Z427,Z427⟩,⟨(R u57 Z1226 57),(R Z4053 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R u117 Z2730 117)⟩,⟨⟨(R Z627 u69 69),Z3724,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,(R u44 Z2172 44),(R u117 Z2847 117)⟩,⟨⟨(R u1 Z811 1),Z3877,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1549,Z2369,(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z3986,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),(R Z2589 u122 122)⟩,⟨⟨Z480,Z3559,Z480,Z480⟩,⟨Z1269,Z4074,Z1269,Z1269⟩,(R u71 Z1991 71),Z2766⟩,⟨⟨(R u70 Z664 70),Z3758,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1453,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z2887⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,Z1571,Z2399,(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3243,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3932,Z907,Z907⟩,(R u96 Z1627 96),(R Z2459 u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1127 7),Z4014,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,Z2641⟩,⟨⟨Z548,Z3602,Z548,Z548⟩,⟨Z1322,Z4132,Z1322,Z1322⟩,Z2045,Z2793⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,(R Z2323 u125 125),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3293,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z3950,Z956,Z956⟩,(R u1 Z1659 1),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1170,(R Z4034 u84 84),Z1170,Z1170⟩,(R u6 Z1920 6),Z2674⟩,⟨⟨Z599,Z3661,Z599,Z599⟩,⟨Z1378,Z4151,Z1378,Z1378⟩,(R u121 Z2109 121),(R u117 Z2834 117)⟩,⟨⟨(R u96 Z775 96),Z3859,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1518 96),(R u106 Z2356 106),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u96 Z3309 96),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1039 117),Z3974,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u106 Z1724 106),(R Z2562 u58 58)⟩,⟨⟨(R u106 Z451 106),Z3512,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u57 Z1235 57),Z4057,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1958,(R u117 Z2738 117)⟩,⟨⟨(R Z632 u69 69),Z3730,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1413 96),(R u44 Z2179 44),Z2859⟩,⟨⟨(R u65 Z826 65),Z3881,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1555 u32 32),Z2379,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),(R Z3996 u107 107),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1798 u107 107),Z2594⟩,⟨⟨Z495,Z3568,Z495,Z495⟩,⟨Z1275,Z4081,Z1275,Z1275⟩,(R u71 Z1999 71),Z2771⟩,⟨⟨(R u70 Z673 70),Z3762,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,Z2283,Z2891⟩,⟨⟨Z866,Z3908,Z866,Z866⟩,Z1576,Z2411,Z3200⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z3936,Z924,Z924⟩,(R u96 Z1635 96),Z2475⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3408,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4018,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u117 Z1886 117),Z2646⟩,⟨⟨Z567,Z3610,Z567,Z567⟩,⟨(R Z1346 u59 59),Z4137,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u100 Z2054 100),Z2805⟩,⟨⟨(R u71 Z726 71),Z3827,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,(R Z2328 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z3297 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R Z3960 u107 107),Z973,Z973⟩,(R u65 Z1676 65),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z405 65),Z3477,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1189 u32 32),(R Z4041 u84 84),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u6 Z1925 6),(R u100 Z2679 100)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,⟨Z1385,Z4156,Z1385,Z1385⟩,(R u106 Z2161 106),Z2838⟩,⟨⟨(R u96 Z784 96),Z3863,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1523 96),(R u106 Z2360 106),(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3318,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u117 Z1048 117),Z3978,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1731 100),Z2568⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,⟨(R u121 Z1251 121),Z4062,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1968 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3737,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1425 u84 84),Z2188,Z2875⟩,⟨⟨(R u65 Z834 65),Z3885,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1562 96),Z2388,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3353,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4000,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1841 100),Z2610⟩,⟨⟨Z506,Z3574,Z506,Z506⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z679 70),Z3776,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1465,Z2299,Z2898⟩,⟨⟨Z878,Z3912,Z878,Z878⟩,(R u96 Z1615 96),Z2422,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469695 ok2469695)
