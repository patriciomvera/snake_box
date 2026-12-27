import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 17046683700) (lf 1335331) (lf 1335331)) (lf 103916332482716) (lf 53332287348761)) (node (node (lf 385041) (lf 3211583) (lf 385041) (lf 385041)) (node (lf 128104447402149) (lf 15435874404) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 84023517546408279781031942) (lf 13422862408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819243183) (lf 3837319128084159971336) (lf 7181492323)) (node (node (lf 6241361947) (lf 12483436602) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 7449731147) (lf 8389435469))) (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 14564270233)) (node (node (lf 1695903) (lf 3260747) (lf 1695903) (lf 1695903)) (lf 58827831894059) (lf 13624713411) (lf 123710025162911)) (node (node (lf 18143619768341) (lf 1089660) (lf 18143619768341) (lf 18143619768341)) (lf 12953460911) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719529) (lf 12396644407632502292496) (lf 17248690353))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 12885917760) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 5570207763) (lf 3195245) (lf 5570207763) (lf 5570207763)) (lf 1053937981860438178) (lf 47834058006599) (lf 1843297)) (node (node (lf 119307817394327) (lf 12483354682) (lf 119307817394327) (lf 119307817394327)) (lf 29140480991253) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 10671579287) (lf 10201366552) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 1810649) (lf 70927023726687))) (node (node (node (lf 237573) (lf 3227943) (lf 237573) (lf 237573)) (node (lf 6715398561535624495238) (lf 14362280022) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4722659250934043246624) (lf 15101305051)) (node (node (lf 10182836931263069331460) (lf 1187845) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12685025453) (lf 127007486173379) (lf 141302345490593)) (node (node (lf 87421711769747) (lf 15704580202) (lf 87421711769747) (lf 87421711769747)) (lf 252231819058266134) (lf 6241755205) (lf 7181459531)) (node (node (lf 87046200935750735069642768) (lf 128654135607336) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 423386749323591702) (lf 2105473)))) (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 117659958689846) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 647175) (lf 3350935) (lf 647175) (lf 647175)) (node (lf 128105521160359) (lf 17046683748) (lf 128105521160359) (lf 128105521160359)) (lf 1597507) (lf 52232909938719)) (node (node (lf 100615985504407) (lf 14630821978) (lf 100615985504407) (lf 100615985504407)) (lf 855780697969082534) (lf 119311039013063) (lf 7181459491)) (node (node (lf 4093878293) (lf 13422960712) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 4058707078566841499718) (lf 69826438324327))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 52233044189267)) (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (lf 10994736881380318609451) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 48929945346057) (lf 1187847) (lf 48929945346057) (lf 48929945346057)) (lf 12953460905) (lf 8560262142083443753096) (lf 495453140528185382)) (node (node (lf 4228128799) (lf 1187964) (lf 4228128799) (lf 4228128799)) (lf 105565532897448) (lf 123709085556937) (lf 17181573296))) (node (node (node (lf 1122313) (lf 3195163) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 123158724870216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7084410014100092207262) (lf 122060489179290)) (node (node (lf 3422773267) (lf 3211631) (lf 3422773267) (lf 3422773267)) (lf 3020251173) (lf 56630687883331) (lf 53332555800609)) (node (node (lf 7969714099905612644488) (lf 13422878792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252230719546621972) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 14966579351) (lf 10201563160) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 1810629) (lf 70377267904606))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707295297670) (lf 14630551642) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744825) (lf 14832853149)) (node (node (lf 702645114753925252) (lf 10201636888) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719403) (lf 8486430125394151096454) (lf 123709622460577)) (node (node (lf 120407060603027) (lf 1106044) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 13758980293) (lf 61030076801067)) (node (node (lf 123705863954589) (lf 12214255668) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311925) (lf 122610110881991) (lf 70927023808609)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 15101272279)) (node (node (lf 9961593105864873607174) (lf 3260741) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 1089636) (lf 118208171532435) (lf 118208171532435)) (lf 35737416605737) (lf 128106595147913) (lf 6778806309)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 13893198023) (lf 69826438324271))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 94569074278532) (lf 109964048269376) (lf 94569074278532) (lf 94569074278532)) (lf 106115691372719) (lf 423388948615282762)) (node (node (lf 1187977) (lf 3178845) (lf 1187977) (lf 1187977)) (lf 102815948431523) (lf 11953940561512599404548) (lf 140202699579599)) (node (node (lf 3246879176145877778452) (lf 10201653272) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3557187619) (lf 58829979623499) (lf 15571148966)) (node (node (lf 6375596059) (lf 10200973336) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 8265082710607389065360) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3211553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127004935774371) (lf 13422755912) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588483047582) (lf 53332555816989)) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (lf 401453) (lf 98531217821735768159698950) (lf 4722803383716721328160)) (node (node (lf 7969822190145161560200) (lf 14630838362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638441930791) (lf 1053962173263995074) (lf 15638257865)) (node (node (lf 35736342749209) (lf 102265856147496) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 120960776175764) (lf 69826371108926))) (node (node (node (lf 1286277) (lf 3244337) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 14630748250) (lf 57727649128487) (lf 57727649128487)) (lf 106115557171361) (lf 1826911)) (node (node (lf 30238650343447) (lf 1089588) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 120409073901723) (lf 10201735192) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 14832738501) (lf 15772237994)) (node (node (lf 106113677893785) (lf 14362001460) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 122060287959238) (lf 70926889590849)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 139650191573046) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 123709622509721)) (node (node (lf 1302663) (lf 3227975) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 1015928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570650179) (lf 140202833862875)) (node (node (lf 7895918115861830975622) (lf 15704563818) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751783085) (lf 128106595131529) (lf 1892455)) (node (node (lf 12684894365) (lf 1187940) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 1712209) (lf 13503516619794991923246))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 12885721152) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 423388398255423514)) (node (node (lf 1204243) (lf 3342685) (lf 1204243) (lf 1204243)) (lf 129204361715875) (lf 918844288368394372) (lf 9371954918371161194654)) (node (node (lf 88520954929301) (lf 1105972) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 12175328519692063703115) (lf 15503769766)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 2287666513556575436826) (lf 6107586627) (lf 8658067517))) (node (node (node (lf 7379454313395251101828) (lf 3195173) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059360931) (lf 123159664394326) (lf 100617059360931) (lf 100617059360931)) (lf 35738356260897) (lf 68725987057693)) (node (node (lf 29138736029715) (lf 1105925) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 50031738707987) (lf 1106020) (lf 50031738707987) (lf 50031738707987)) (lf 30239992635415) (lf 630859) (lf 128108541313192)) (node (node (lf 53328528777241) (lf 119858042454056) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 52232641470487) (lf 140754602934462))) (node (node (node (lf 1679517) (lf 3277113) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 128657893703776) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197695665) (lf 53332690034719)) (node (node (lf 47832446984211) (lf 12483338298) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 3837319128084159971396) (lf 6913040483)) (node (node (lf 1286173) (lf 1187892) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 5436465223) (lf 7181475917)) (node (node (lf 7084274890716363292816) (lf 15435874356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 122060220711062) (lf 17249067201))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (lf 105565801250972) (lf 66526426882121)) (node (node (lf 647185) (lf 3244351) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 15704342628) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (lf 11745452199) (lf 3837319128084159954952) (lf 6913024067)) (node (node (lf 2214830101) (lf 12885426193) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 6375989319) (lf 8389435437))) (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672799) (lf 123709622395033)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 58827831861283) (lf 13624729795) (lf 140202833862863)) (node (node (lf 13745439023113) (lf 17046683653) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 8560226109437932765320) (lf 495453140528414790)) (node (node (lf 1302559) (lf 983057) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 114912858317001) (lf 17181769936))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 139650862661696) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 1812127763) (lf 3309933) (lf 1812127763) (lf 1812127763)) (lf 1053944578930204834) (lf 56630151028807) (lf 53332690051161)) (node (node (lf 88520954912905) (lf 12885426183) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 14832836757) (lf 70927023726655))) (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 14362312790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4722659249834531618848) (lf 123709890977997)) (node (node (lf 10268876947) (lf 1089553) (lf 10268876947) (lf 10268876947)) (lf 12684992677) (lf 127008023044291) (lf 123709890961617)) (node (node (lf 102815008792731) (lf 983047) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913847318) (lf 630853) (lf 7181459499)) (node (node (lf 87046201075363972919820304) (lf 11275272232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 396364601467912214) (lf 70927023841401)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 119858981978166) (lf 3422871587) (lf 3422871587)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 128658296356966) (lf 128104447402121) (lf 128104447402121)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 114912455614601) (lf 106993846205060452603936802)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 14027448523) (lf 61030076833871))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 88255274414894044026257412) (lf 12483231802) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691405487) (lf 52233044189211)) (node (node (lf 270353) (lf 3227987) (lf 270353) (lf 270353)) (lf 96218878664867) (lf 55530505150531) (lf 122610245099679)) (node (node (lf 48932092846103) (lf 1105937) (lf 48932092846103) (lf 48932092846103)) (lf 7084346957107568115856) (lf 1663051) (lf 495452590436827174)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 105565532897432) (lf 14027432137) (lf 140753059315888))) (node (node (node (lf 40134926082057) (lf 3244315) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952352403462) (lf 13422592072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371810785588751548590) (lf 1810525)) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (lf 4094009387) (lf 56630687948871) (lf 53332555735073)) (node (node (lf 7969822190145161576596) (lf 14362001415) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270245118056103956) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 14832672917) (lf 70377267904574))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 15101305037)) (node (node (lf 1237015) (lf 11274616837) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 8486466157489772093574) (lf 141302345441441)) (node (node (lf 120409073885339) (lf 17046683655) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 106113677910169) (lf 12482723892) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311917) (lf 122610110881943) (lf 70927023808577)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (lf 69823350956079) (lf 14564384969)) (node (node (lf 1302673) (lf 3342661) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 15704457322) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 105784551419033653416149022)) (node (node (lf 118209782145171) (lf 15435874309) (lf 118209782145171) (lf 118209782145171)) (lf 11215841098488869093392) (lf 128107132035269) (lf 7047258149)) (node (node (lf 12684861595) (lf 15033171985) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 14966972619) (lf 69826438291535))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 94569275629700) (lf 117660629778496) (lf 94569275629700) (lf 94569275629700)) (lf 106115691372703) (lf 423388948615282714)) (node (node (lf 1319057) (lf 3195229) (lf 1319057) (lf 1319057)) (lf 129204227498147) (lf 13490495683) (lf 140202699579551)) (node (node (lf 3246879172297385738248) (lf 11274616839) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3557187603) (lf 50033081278531) (lf 127558852591782)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 6107619411) (lf 679987))) (node (node (node (lf 110512261243017) (lf 3244321) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059377319) (lf 13422788680) (lf 100617059377319) (lf 100617059377319)) (lf 9371806279240076607646) (lf 68725718605901)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 113812943986883) (lf 4722803383716452892704)) (node (node (lf 1269787) (lf 15033171975) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 1679437) (lf 15638257833)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 1761367) (lf 141304358756543))) (node (node (node (lf 1417349) (lf 3309873) (lf 1417349) (lf 1417349)) (node (lf 26940786647049) (lf 139652607492186) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 53332690034775)) (node (node (lf 47830836387863) (lf 12214255621) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 57729796874311) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 11274616849) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 990906280989769924) (lf 15772237994)) (node (node (lf 123705863938201) (lf 14630469684) (lf 123705863938201) (lf 123705863938201)) (lf 95507501207548606221221916) (lf 122060287959190) (lf 70926889394241)))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 105565599039546) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705591) (lf 119311441666201)) (node (node (lf 1433735) (lf 3342663) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 17046683768) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 7896026205551489900678) (lf 983045) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11879702701) (lf 128107668971721) (lf 57731273482279)) (node (node (lf 14832378013) (lf 15435874321) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 53331750412361) (lf 13503584176538449985582))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 30239724216359) (lf 126456722931776) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (lf 129205167055019) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 84122774184073) (lf 12214255623) (lf 84122774184073) (lf 84122774184073)) (lf 3959840803) (lf 120410416455883) (lf 1908841)) (node (node (lf 10805829783) (lf 117657945423896) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 6107586579) (lf 8389369917))) (node (node (node (lf 237585) (lf 3227941) (lf 237585) (lf 237585)) (node (lf 127005338427555) (lf 14362116182) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 12839366271999406604316)) (node (node (lf 29139004497941) (lf 1089543) (lf 29139004497941) (lf 29139004497941)) (lf 11611234469) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638307581975) (lf 5436448837) (lf 1925227)) (node (node (lf 53330676293661) (lf 123156577386536) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 47834326425623) (lf 140754602934462))) (node (node (node (lf 1679533) (lf 3178813) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 15033368672) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197630113) (lf 53332690001999)) (node (node (lf 47832447049751) (lf 12885426181) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 3246987285079943315464) (lf 7181475939)) (node (node (lf 2214830107) (lf 12214255633) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 6376005711) (lf 7181475885)) (node (node (lf 8264866511433774596240) (lf 15704342580) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 864795044787617948) (lf 1777753) (lf 141304358772929))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 105565330604086) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 48934106505241)) (node (node (lf 253959) (lf 3277119) (lf 253959) (lf 253959)) (node (lf 97318121824393) (lf 983140) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933327044768) (lf 52232909938767)) (node (node (lf 100615582834835) (lf 14362386518) (lf 100615582834835) (lf 100615582834835)) (lf 12819226795) (lf 128106595147973) (lf 6913024035)) (node (node (lf 4093911069) (lf 12886089792) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 7449731143) (lf 1639368545190641708))) (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (lf 96111964126363120197550110) (lf 1008925627905540248)) (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994520702001000833058) (lf 111063963566275) (lf 140202833862815)) (node (node (lf 18143619768329) (lf 17046741118) (lf 18143619768329) (lf 18143619768329)) (lf 11879686313) (lf 8560262138234951729288) (lf 495453140528414758)) (node (node (lf 2214846491) (lf 1187960) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 14027448521) (lf 17181769904))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833775) (lf 122060556427418)) (node (node (lf 3422740499) (lf 3342701) (lf 3422740499) (lf 3422740499)) (lf 1053944579064422562) (lf 56630687899719) (lf 53332690051153)) (node (node (lf 119307817394325) (lf 12886007872) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986916) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 1777861) (lf 70927023595583))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (node (lf 8486322021408760414342) (lf 139652339056726) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691421873) (lf 123709890977949)) (node (node (lf 10537312403) (lf 1187973) (lf 10537312403) (lf 10537312403)) (lf 846773498580123812) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 120407194837147) (lf 1106040) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091751) (lf 761933) (lf 7181262891)) (node (node (lf 88521357631641) (lf 11275305000) (lf 88521357631641) (lf 88521357631641)) (lf 35738221977645) (lf 423386749323493398) (lf 70927023841377)))) (node (node (node (node (lf 548899) (lf 3260675) (lf 548899) (lf 548899)) (node (lf 3615787041520735256611) (lf 123157516910646) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 647199) (lf 3195205) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 15436021862) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 118209782161559) (lf 15033475168) (lf 118209782161559) (lf 118209782161559)) (lf 26941189365801) (lf 128107668906183) (lf 7047258211)) (node (node (lf 6241624093) (lf 14362484822) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 14027448519) (lf 61030076833839))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 95119098552483) (lf 12483264570) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 51133398278171)) (node (node (lf 401425) (lf 3277139) (lf 401425) (lf 401425)) (lf 102816082665643) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 18143619751945) (lf 1187975) (lf 18143619751945) (lf 18143619751945)) (lf 3691421747) (lf 50032947060803) (lf 128108608413863)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 101717040758936) (lf 15101206733) (lf 140753059315888))) (node (node (node (lf 79790579942186610048679940) (lf 3277083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 126457259802696) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751548574) (lf 53332555817037)) (node (node (lf 3025491222364862709779) (lf 3309935) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 368683) (lf 98530627489893313900199942) (lf 4722803383716721393744)) (node (node (lf 7969822186296669536392) (lf 14362402902) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524872212) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 8191210140627843104918) (lf 11274715176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 1810581) (lf 70377267773502))) (node (node (node (lf 1417361) (lf 3178801) (lf 1417361) (lf 1417361)) (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 15101304989)) (node (node (lf 30238247673875) (lf 11275378728) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 8486466157489704943750) (lf 9445746397716005191888)) (node (node (lf 102815008776339) (lf 17046757502) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 14027432133) (lf 1925322)) (node (node (lf 123705863954585) (lf 12885426228) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311901) (lf 119311441649815) (lf 70927023611969)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 93469629776035) (lf 12214796342) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956063) (lf 14564384921)) (node (node (lf 1433745) (lf 3162439) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 15704490090) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 118209782210711) (lf 15436128358) (lf 118209782210711) (lf 118209782210711)) (lf 11215908654132681342992) (lf 114912455598217) (lf 6778560549)) (node (node (lf 14832345243) (lf 15033573472) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 14966972615) (lf 69826438291503))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 423388948615217178)) (node (node (lf 1450129) (lf 3244381) (lf 1450129) (lf 1450129)) (lf 129205167038635) (lf 13758931139) (lf 9371954918371161194702)) (node (node (lf 3246879176145877778440) (lf 11275395112) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3959873587) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 5839151171) (lf 6577340466))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 139651399532616) (lf 127005338443943) (lf 127005338443943)) (lf 1581121) (lf 68725718605853)) (node (node (lf 84672462880915) (lf 3219847) (lf 84672462880915) (lf 84672462880915)) (lf 368677) (lf 118210990497987) (lf 4722803382616941264928)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (lf 34638307680295) (lf 5167996997) (lf 128108608430249)) (node (node (lf 53330676293663) (lf 109962437656616) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 48934106488855) (lf 17181958366))) (node (node (node (lf 1679493) (lf 3309875) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 15033204832) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557105825) (lf 53332690034767)) (node (node (lf 47832447000599) (lf 12214902838) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 44535120453641) (lf 9445746397715736690848)) (node (node (lf 837756402579759250) (lf 11275477032) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 1695823) (lf 15772237994)) (node (node (lf 123708011454621) (lf 15033172020) (lf 123708011454621) (lf 123708011454621)) (lf 95509714830349899919622172) (lf 118761685827734) (lf 70926620958785)))) (node (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 109963645616186) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705583) (lf 15101272265)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 17046683772) (lf 1400875) (lf 1400875)) (lf 3615931174303144902723) (lf 123710025162959)) (node (node (lf 7896026205551422750854) (lf 1089656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751783081) (lf 119311039013001) (lf 61029808365639)) (node (node (lf 12684861589) (lf 15436226662) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 53331750395977) (lf 17248886993))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 128655746220096) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (lf 129205167022243) (lf 47833655337027) (lf 9371954918370892693662)) (node (node (lf 101715094462613) (lf 12214919222) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 12470404365078690807826) (lf 70377133539388))) (node (node (node (lf 368657) (lf 3162407) (lf 368657) (lf 368657)) (node (lf 127005875298467) (lf 126458199326806) (lf 127005875298467) (lf 127005875298467)) (lf 4722659250934311747632) (lf 12839492372788972978204)) (node (node (lf 10182728842672787832836) (lf 1106053) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12684992683) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913945638) (lf 6241787981) (lf 7449960523)) (node (node (lf 53330676293657) (lf 11275108392) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 52232641372183) (lf 140754602934462))) (node (node (node (lf 918828892453732484) (lf 3277117) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 15033401440) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 84022336846697872777953286) (lf 12885991488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11879702699) (lf 3837283095438648967176) (lf 6778806339)) (node (node (lf 1946378261) (lf 12215001142) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 7449747535) (lf 8389484621)) (node (node (lf 8265006124671624773776) (lf 983092) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105565801365676) (lf 53332287348809) (lf 17248821441))))) (node (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 109963377180726) (lf 6644080675) (lf 6644080675)) (lf 35738356244535) (lf 66526426882073)) (node (node (lf 385031) (lf 3309887) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 1015908) (lf 128104984289447) (lf 128104984289447)) (lf 9445602263833815416992) (lf 69825364451415)) (node (node (lf 118207768879251) (lf 14630469637) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 110514274869385) (lf 7181459523)) (node (node (lf 6241394717) (lf 13422362641) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 7449862223) (lf 1639378441197944876))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 96114251527134608856825886) (lf 1794139)) (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (lf 10994736874783114616866) (lf 1613893) (lf 122610245099727)) (node (node (lf 31337759301641) (lf 139271) (lf 31337759301641) (lf 31337759301641)) (lf 12953460909) (lf 8560262142083443769480) (lf 468430992672604198)) (node (node (lf 2214846487) (lf 1015825) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 15101206735) (lf 15570960560))) (node (node (node (lf 1630343) (lf 3162395) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 119860189937736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 120960977551514)) (node (node (lf 5570224147) (lf 3162479) (lf 5570224147) (lf 5570224147)) (lf 1417261) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 6789122479188201341064) (lf 13422362631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986900) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 12819095703) (lf 10201530392) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 1777813) (lf 69826438225983))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (node (lf 8486322024707362447494) (lf 123159932829786) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691389089) (lf 14832853197)) (node (node (lf 10537345173) (lf 10200743941) (lf 10537345173) (lf 10537345173)) (lf 1433647) (lf 7896134315035445444742) (lf 123709890896033)) (node (node (lf 102814874558611) (lf 1015815) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091735) (lf 14027432139) (lf 61030076801099)) (node (node (lf 106113677910173) (lf 139649252048936) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977629) (lf 423386199232135190) (lf 70927023841345)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 12214632502) (lf 11208532131) (lf 11208532131)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (node (lf 101716705222793) (lf 15436054630) (lf 101716705222793) (lf 101716705222793)) (lf 5570601027) (lf 69825364418639)) (node (node (lf 100615985488019) (lf 819205) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 119310502125705) (lf 6778806341)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 14966989007) (lf 69826438324303))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 92370051022980) (lf 139650460008506) (lf 92370051022980) (lf 92370051022980)) (lf 140200686117051) (lf 52232909905947)) (node (node (lf 663569) (lf 3342675) (lf 663569) (lf 663569)) (lf 129204361732267) (lf 11953832472922519257092) (lf 140202699612319)) (node (node (lf 31338296188937) (lf 10200743943) (lf 31338296188937) (lf 31338296188937)) (lf 3959857203) (lf 58829040083011) (lf 15571148998)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 105565532782744) (lf 15101206729) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3178785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 128656283091016) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751483038) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (lf 3288703013) (lf 98531217785703672605851654) (lf 4722803383716721393696)) (node (node (lf 7969822190145161576584) (lf 14630469639) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1499191) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 1613973) (lf 576530578674532414))) (node (node (node (lf 1679505) (lf 3211569) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 14630715482) (lf 22542605918217) (lf 22542605918217)) (lf 106115557171377) (lf 1008927827197264028)) (node (node (lf 47830433718291) (lf 425989) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 120407194820755) (lf 10200743953) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 14832771277) (lf 1925290)) (node (node (lf 123708011454623) (lf 13422362676) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 122609976533143) (lf 70926889590881)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 12214829110) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 123709622509769)) (node (node (lf 1695889) (lf 3211591) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 139653681234026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 6715326495144419672198) (lf 15704342533) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 128107668906181) (lf 468429893160960036)) (node (node (lf 10805813397) (lf 819217) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 999913480378728646) (lf 13503584176538450182190))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 123158187999296) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117039) (lf 414381199000682522)) (node (node (lf 1712273) (lf 3277149) (lf 1712273) (lf 1712273)) (lf 102816082649251) (lf 13758963909) (lf 8265145767599913156766)) (node (node (lf 3246879176145877762056) (lf 425991) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405347) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 5839151123) (lf 8658067549))) (node (node (node (lf 7379382255801213173892) (lf 3178789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875314855) (lf 119861129461846) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 1220629) (lf 57349) (lf 1220629) (lf 1220629)) (lf 499757) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 50031738740763) (lf 819207) (lf 50031738740763) (lf 50031738740763)) (lf 34638307680279) (lf 6241755211) (lf 15638012073)) (node (node (lf 35736342732825) (lf 117659019165736) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 52232641470535) (lf 17181958334))) (node (node (node (lf 1417373) (lf 3211577) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 126458870415456) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728433) (lf 69825498701915)) (node (node (lf 30238650327059) (lf 12482723845) (lf 30238650327059) (lf 30238650327059)) (lf 4228243495) (lf 44535120437257) (lf 9445746396616225063072)) (node (node (lf 981871590655615122) (lf 426001) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 5436465227) (lf 8389484645)) (node (node (lf 123708011454617) (lf 819252) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187757) (lf 999917878962077846) (lf 17249067233)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 15101272217)) (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 25841543503907) (lf 13356277955) (lf 140202833862871)) (node (node (lf 1253401) (lf 1015813) (lf 1253401) (lf 1253401)) (lf 11879702697) (lf 8560262142083443769540) (lf 56631493189671)) (node (node (lf 14832607389) (lf 15704342545) (lf 14832607389) (lf 14832607389)) (lf 94300641436780481776779288) (lf 12396576851988690042896) (lf 17248886961))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 56628540153895) (lf 12885884992) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 3422724115) (lf 3228003) (lf 3422724115) (lf 3422724115)) (lf 837765199746654370) (lf 56629748359235) (lf 9371950412022486253726)) (node (node (lf 101715631349911) (lf 12482723847) (lf 101715631349911) (lf 101715631349911)) (lf 92484965266054652776169490) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 14966595743) (lf 123155503644696) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 14832836805) (lf 2089087))) (node (node (node (lf 630801) (lf 3211559) (lf 630801) (lf 630801)) (node (lf 127005875364007) (lf 128657222615126) (lf 127005875364007) (lf 127005875364007)) (lf 4722659250934311747616) (lf 12839492374438441746460)) (node (node (lf 10182836931262867980292) (lf 139269) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11879686309) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 10404369013426501156891) (lf 15704342535) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913945622) (lf 663629) (lf 7449960491)) (node (node (lf 87045020344130017658339344) (lf 126455112319016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 423386749323591750) (lf 17114579134))) (node (node (node (lf 253969) (lf 3162431) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 139653010145376) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545776) (lf 53332690001951)) (node (node (lf 84023517438318590189256710) (lf 13422362629) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702695) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 4093878299) (lf 12482723857) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 6375989323) (lf 8389484589)) (node (node (lf 8265006124671624741008) (lf 1015860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105565801365660) (lf 66526963769431) (lf 141304291655872))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x239c30a891b000203ac47088d9160e23bc5dd8b49071e0dfc47d88f30bea17cc2ca86a1156202925a4cbbb11de03ac59c8ba911e52c1e48d88ef1216202c47f860901d600b401385f509762c1c1bf88f3176613fa583c91b101623fc3048bbb0976246c40588ff01d62ce45d78bb09017000447386210002239c02980eb11de202c0a7802b00522c1c5d581f716912c1e5d28bb901d623bc405800111ce014c0a680e31236053c0cb8b0711f62f1c1bf88f3176a12cc5e28524976b23640128bb4978b23bc4058ba50002239c02980eb029e05340cb8b0711f607ac5e28b1a979710d43eb4bc781d62f2a5d2c00111ce03ac02988ef10160534071891b11b2009439d8bcd06fe23cc5d2852509662ed65da8022974b23bc48d800111ce014c075880b029e05340cb8bc7160e23ec0f5873b178a2e944894bcd8002239c02980eb11de202c0a7814d032e2f1c58388fb17972ce44798b8917932c1447b4bc78e76000447380eb00a623bc405814f123607b45d2891317822f1647088d909b602945e1c2550e612c1e48d838f08aa23840fe8b3901422c1c479480b8002202c4734bc18b5e149a5dfc37f16712ef618f87aa9777000447388ef101700ac014837710152ee63aa8b1a976f13642fa4bb5849e0dc25d9c91b0e761d0c5c38912975f1d0c5d74bb1967a23ca5d7c02d004e13fa5d6caf516792eae1bb891b0002239c075814f03ee23ec1c788ee974f0e4c4774ab188622ac41b948bd974e23bc59c88f301d600ac014834d160a23dc5c488bd11f52ea62fa85f30b2a2c1e0758b06974f23bc59c88f30002239c015802907462d265a488fa974b1cf4487480b874a202a5d1c7530f4d2e8625d8738973f08d41ae4b9d88362e0a5c5cb8b122d2bd601680270e862bd25cdc4110f952e0611a837096e719f45944b07960a23dc583836e965b0fa45874b2988221f32000c91b00020e5447748858122109441888cb1109000600080f511e6246c0758b2911f623bc58288f7171210a41d0837511d608d4596874b121d2d8e2628722965300ac0148b4911dd22f61f4891e800303ac000891b120623bc5b188f3165223ec1ca8b0511ee2e2421483a106ea23ac11a88bd16592ca61ca802b0052009c1a6813708b22ca25b1c91b072a2ce245ec7450e9e22f2580c57b16e522f65808912906b22f4409c091102620d25afc3df07792cce202836e91bf05cc324480b966e23ca095c49f09d100065c08903025617ec48d860d0c1e242c47f88df11f62d8c59988e111b203ac48185f315e2165435080a505ce137448984bb036623ec00088d70b5e2d7c080884311de202c4418b0508492d7e190835b0f561cec39386f9121d2cce0758b5f124617ec5994b638c1a1ff448548df923603ac4818b5f1246183c47f85fb11be03ac5b148df8fd6240c07588df0002235c0d9841108260404421880b15e217cc41784dd0ce202444898b998f261f225cbc3e908bd2e5626e85f497271be43da4b918df21c8a5c7c4c5171b1be43934b8b8eee243a5c4c42906dd2e1e12b8730970b10fc1e64b838cfa1f325c0c60712352dfe35887d496fb1e543e54b7b86ee0dba5bcc23506e92dde18380a496eb1fa434086d316e715f43e44b718ce21f225b7c6950be52db62d78b6b8eae1eb2599cb330fc6247a5b4c3d507991cae3c4872a96cf0cd41ae4b638bf62d7c49187eb16c52d96436884791a6211a5b1cb3312452d8633887cc96672ccc3e64b5f8c1a2cbc4854b5d8052009c09b4b5b8f9a161c3e54b598d5219125abc69f0fb1212646a884896ab1f2417d842496a70afc3b74b518fc61f325a7c5df0b0a1f225a6c6870f992d2e38087249693247c1f4834c968f0f643de4b458d4e2d0e2a4864896831aa43ef4b3f8652121259ec9131677095c1b84b39805600a459bc32d06912cd63f486770f992cce33885f2966313743974b2f8c221a7c2f94b2d8056009c13c4b2b8d5617e2594c1dd121618442f986710d3e248c3f587cc964f10e43ee4b258c2217ca591c54b0c912c863308644963f08d43984b1d8b5e1ff43d64b1b921e2c4c4894b19960623ba58bc4bb0bf12c4e37c8b12962b0ca41494b13805a00ac38b4b118d5217e2587c64f0f792c362618722961710141ba4b098fd61f2a430c8d110c12c1e47088d9087a10ec0524b05865e2c0e015802906912c0647f8aff89ba2bc257ec4cb0bbe161c3914afb8d421bd257cc82f1133234444c4af78e021ed257ac4c509fd1a162d986850996177a579c4bb0e692bc630985f495df00b401384ff0af2140a576c32f07be0d12575c32d06f60d22574c2bd0ee92b9e3f187ca95cb1bec3b54ae3847e1c92570c0fb01f22ae256fc3c90c912b760b183cc95b7110c35987de95b305cc3224ad78976165a56ac0f506bd2b4e11f835c95a320b4567c069100f201c4104acd9002003a565c54b0ee52b2600780691002234c40f4ac7913a234c4524ac58a922b0e35686429583106c3e54abf8b2a17bc35e4abd89ba17c255dc54509492ae61218245156f003c048880511aa20b255ac82d01212ace250876c9563094c05280b1016625c4557c3a5029d2ab612b873495570e3c5024aa9955229643048a44955317fc3018a48954f281c3018a08954b2a8c502838f13d12a8e1bf838513d92a8652d85ff14e92a7e0ba801100f9) (q (ReplayFast.packedGroup 6 0xd7267cc2bb079533de1ea83ca99eb0f5406b8346911b23544464af38f8e2bcc2f24cf3842208c2678c213079533be1bf836099db090c382872499d71e243e44ce98cee31e2673c2bd0795339633885f099c7129c38b4ce18ff21f5a66fc1b9031e07ea66ec1ef02e20732668ccd10e45336e2cc852099b30ca43d24cd78a8e1db266ac5470949334e33887de99a31ebc2f14ccf8b5e1eb2666c3030edd332e048882b10d9225646988949993095c1b64cc7866a106c1de4cc588162812226c25d06e9112e226809f0895330e26285e4998319643de81850d9d32fe2118cbd8d221f3265dc0f50c0a178a65cc4e70b1a1e9a65bc67b0da615e42ef4cb58e7a1c9a659c43302120dba658ca2907b228f2657c7f317a932b619a8cab880e0d725bbc04516ed32a622087d6994f0c043d44ca5865e0cb45014ca38d661f62650c9650149327e0e385f8993b1be437d8a8a9057234c4154c9b8942153a64ac6730bbd31be6218c95135a31bc64cc7e10fa931be64a89ad1352269462180b30162192c3ef87d5080a1fe44c28b47130210fc4be85cd0b820e144bc83e9065a0d1c22f835f024231ba64acc6b192a2fe264bc75118d932564d489a50fc626645dc80a711c2192c2ff867d0f7a1b343678c111706061416b87770f022c0417d881f80d21e6440f88c791a6231a649c09101fa20c4465884499230cbc1a24c81887e0dd262bc0b7016212ec2628c56988f152c3b64bb99772269261ec6f90e8230d25dccbb9131930be3098abc97f319844ca4bb99352192c61e89ad0fc61ef41ea8c37177231ac64387ff12f22f444c08429079a266431f8bbb8eee30ba5dccc3712fa26a46238bf9187a26b43f18c6b0cc2265432587bd07aa2ee4640898097731c6449480a708360cd4560835d05f22eec5dc4c8198d6310c4cc877713421db42e0863f12f20f342f9832d18f7101462a4bf992fa30f44d689a90fc6310c325899d17f210444c287fd132a32043de899905ae0f544be841b130210444c28421084610143f18929014e238437c878118f61e4c3e38091105a20ac46a88d31042229403481850da21b3c304859e98f702d4059847d12fa1c94391823f097625d42fc83a718f5323e3fe898497f32fe40758c43191b17042f94bf992fa311c5fc835e99170cb41bf835e991303ac2fc4c3d9352321c4ca87ef1879321e3308c6a990b007c0698c16987b310c4d4864b0fbe1f5420287f9130a2d1c61e8981087e17044be85f312f203ac5f74c83816e02d439d87a699031cf44cc4c7f803e138c08b85f898fb08d45d84c7b812624b408b80d30799314e629834898f31fa43e44c77816e02c449680970a4e14a425984ec98eb31542f94c738ffa26144d28c71871e25e2637c0eb029225c2636c0b7016a1e9a635cc43016e1704059806b00de19bc37a89a90c9625e43f087fd17aa2612634c2510e61319e0258278985b311c616897c985310142058c2898cb16cc5e34c638a561db2630c40b0f95317e1ad872898bb0d7c570835c905f20bc0484c5b898a178a5e7c39d179e25d262cc01f02e6305a62bc52113113156075835e98a7088c4ba4c5181d61792627c5b3183d31364ba8bb51339310e621864b186e1fe44d289a9130a2f144bc4bfd8df22ff2625c40518930f5423e4c4786fe25e2622c4050f99310e4d489a5135a1f8c338864b016e02d404b809312f21f343de8bc5080a0f541ef898513021ea43fe83cd0c7a1aea620c7010e4530fe1968344987b02cc0588377070a0e6c4be8971021a18540a74c3b821a2ce261cc60d184d30de05b80b50f5130d6111871695f32be40484c3384460d12618c10d0746053a616c0b301620ddc1ca8c2c985f1db44d04c2d92e230ae086814e98530f344c04c2783ba1b3a612c2230691308e1f48c2184460d3260fc0f50bc1307634c86f296e71fb45b94c1b83a61b4a5e7c0b501620ddc1c48bce9833097439c473584ba1cd260bc54f0c91305605a80b10e761d2c14d897498271e243914c118cfa1f22607c33506bd30362628726981702d40588257052130263c48724980f0e841484c05895212f427f4c038b6a2b32600c0f517ff101c1af4bfd847e1c9a5fdc37706c22fe6196897897ef075c06d8130900b23544024bf583b62b46568809097e70b4c167846297e303d41b04bef865a0d7a5f6c76b0ab214d25cdc78917352fae0ea840f08c12fa63bb89a897cf036c1a34be583ba1b4a5f1c3d708bd2f861c78bdf865e0f5c1a24bdd84ae0dd2401c00f10021de44018bdb903e01a25ecc3a712e92f5e4d08bbb13512f561f487bc97a70f543de4bd187be1ef25e7c29904ae25f2566c80315992f361ea8482978f13142ef4bc587d21fc43de4bbb8eee26625dcc7cb0f9a161c341889d81221e6441988bb11990ffe469889c87fb0ffc03b83fc976b0e8412b82989767096c3984bb187420db25d7c4e50e5d2eb6271872e97570e445d4c04b026d2e9e5d38a4d0e9a277a5d3c73f0e8227525d2c5f30a1217e23eec4370fb922f621a87d89017246c40588eb174e22f25a4c6230de92cf626d872e967318542fa4b078d3a1bb257ac7510e612ac611a82789017246c075880b11fe2ac44818b0706ee23bc1bf88f3167a246c3018af4960f23bc59c88f30002239c1d2891b101623fc55889030c0603ac5d64ab18002) (ReplayFast.packedGroup 6 0x36ce2d985e09b6336c41cc838f139936c64e9839313d936be6d78387072627a26d7c9cd06fe273a4a4c3d7129136b66d68daf14ce1a1c52c4daf8cee19f452b4dad94fe29943398a729b570abc3b84da994f6193c5374da78d621acc00d4da58b1e16542934da3880e0f6422e4da1945228f420383bc9b3f22fc3bb88d49b3b03d42f24d9b94261ddc5074d99873a012c13e4d9795121d2c4f34d9584b61ce26c9ca851b231ddc5494d8f857a1dba6c6c5930ed9362e3a8872e9b13011c02185f49b0f072408d4d85936a35d44d94d8383ba1b426c0c59509d930263808c089aef29e43278a6c998b33146bb4d7f8816106c5024cc58f9a35d46624d7d838a05d26bdc09701261af26bcca970eee2a226bbca1b1652280a6bac41b0f9935ce025850097fb2a244f38a9117fa286235cc09f0d791ad635c80a10d6935c60e481189adf35bc6b886090c1e26fa6b8ca490c1a26e26b7ca7b138e182c5284d6d896e14826abc4b30a4133ce6ab8cf29ad7072408e4d69816201626b3cd67139e0e0c4d74d67872e0e044d94d6594ea18344e04d6394ea193c5344d61803a0c0c15f806d002d357e507895113d135764de80f51415355e6ab8a590c0e26fa6adc11306dd356616c876e9aaf17fc30689ba9aab24ac2ff80229aa722bc327892a99e729ec5308601138d337e01880350ba125b64fa89f10bfe27f24b4c047008a1ce24b2c6f912c308fc4aec7b50e4e25662ed836092ab084c1b6495184462bb24a6c63b0ed92526197838b186525162a584a4928307741cb8462927b0cd4203838115a524e63f28c1080472414011493591fa24e2498c8f5126924b64908930925724344964909923a24aa46cc92511b1235648c88d491a7240446948d191e22342465c8e91195230648a88c0917f244445f48bb91da22ea459c8f9116522be48488ae814b239405248ad91ca22b2455c8e3115501060178040806f236c01b4889804a222246ec03319bd0166017805880ab00bc02a4057805e015a027c0a9009d0136054804c80a302a4028404f8072013a026c0390099014601c8050814b2374052401b8036029200cc0190149005e00b80a4804725340114939928a008a49ac93d004524c64b48022925b2554011492b92ca008a46cc96d004523564b0802291a7252401148d19272008a465c931004523064ae8022917f256401148bb926a008a459c941004522be4a88022915b24b401148ab9256008a04dc09b0045026604c8022808f011c0114045808a008a020c041004500de01b802291132364011409d813a008a021c043004501a64448068801f2224007481d91122072048c8bb0121203e45d880e904b232c412481191962042406c8cb1019228646588a09123232c448481b9196206a385c8d10e1520a6468882890132344404485b91a2216a421c8d1108520ee468883a9033234440c489f91aa230243fc8d5116521d646a889e90cf2354433485991aa216241cc8d510712196469887e90bb234c432483f91a62172419c8d3107d1c2e45f870a8b7b22b42de4831915e16f2414c8ab0b790cfe43a833e812320cc048482590620242034c82900d1208e411806890232094034400f9022003a407c80f001d2036406800e901320240074cc38c06330a570c03b15c12ae601e8ab89973011c65c4c7f803631fa61cc7f5187120060158800996b1be465a4bf7871a2fda5cdc7eb17351cae380872a99670e8c65947dd8ff21f7207fc03b01fd0c560568314862702b418941df8156077a0f1c0ab03c5078605581e081bb00a406e40df8052037a115c02b0455089e0158226845300ac11441018076040207ec03b01f9092601e8248848f00f4123424b807a092a266c03f0999134601f84d0899f00fc26744af805a12ba258c02d0961013e013804e809b009c02640e1805203822d0c0af0b41167e057859e80a3009c0284cdf85b633ca095c047025513b602384ec89cf011c27344eb808e13aa274c04709d1016602080588b6302dc2d840e9806203a2195c0b5065507e605981f883ff02cc0ff40558082015202bc04100ad07ee05981fa957f072455f41178086045a08cc0430231046e021811a84cf01141334261808a098208ec043023908ce019823283fb02cc0fe4265808a0992134c04504d1098e0228262897300d425c4231806608c2117c033045d326e0598cde90af15a464d48018df21c0c382800f0452200446988569aa3181c60f4d4f83ba0e3422f4d4d80f6100a6a5c053029d35262a486429a8f139439c4d45898a342a6a1c3290f5135062a4876c9a7f014c2934d3d8a92165a69dc37d15a934e63f087d69a6f014c0a8482d82e20f32410cd210f1e024441688d510421dfc3be80689a6b0ab41844d33838a0f32698c5ad0de534be06c81309a5b1d4c3d24d2b83161ef2415c82b012134a629e876c9a4f13146684c41898a3102692c2d50689348e2808503091612c2690c6591a3f0fc43de4d1d85f60be41ae4d1b8846346634187cc9a2f036c1f883469a2b0cb41bf8d1387e21ef4688c18b068d343e3d983609a1b16443b6482780d222ec4134d0b8d0e34262d985de9a0f0cb407a837d06c13416251876c9a0712543914d018d2a17c2402c805001d201e034880710dd33fe37c87230f6a12542664cfd80d212bc411888f91a2223a67dc2ed05d6))) (q (ReplayFast.packedGroup 6 0x2406e47ad864e1eb2733c7891519399620d8a15138e39742058a3f1346258c48d841d083e10141d88bd11a42195c6f28a610bfa29445428d930f062b3c55a8b99151a1d443d287310ede0bfc193825d057d398e4908e491c870ddc1c983911c8539864288ab503be397e2cd86d29c87106c50a89c71cba268c4b189a51236102c20e841f080a189c19783df198239045e887c91c86192c32b8821159e2a4c16683c102a6057462386450c8e02e43b785931212084c15c83730212006272ec6710cfa37dc5304e5b8d02388458086571b7a1b4a697c029004e00040994101883a106c20f832f0d0219f43638825156a2d744268845159e0b341e0815d020234ba72cc10d0299395e58086d09c933924725c3df1c26265a724c32f160639245e8865707be348420e841f0c4e0cbc725803b000e00e44b1860d1bc6393409a882707821b1c43587c90ebe0a9a725c62717a2195c690841d083e0cbc1ef8c911bc6393410c8acf104e0f0455a886b0d020a9c41087c89c930f7c7258e491c262702727c40b083a107c7274e4b865e19f472b8b031c95395e01f803b12c617fc2f24e4b97a2195c6908e4b0bfe25445424e559922378c729c2191591392e33e840b083a107c7254e518b6e030c2f04e4987be39247098a5a9c9f378c5678ab50d023902724c40b083610147278e491286379c49d4e4f91f6379c4794e4997a2195c1ef8d21083a107c313832f1c921b0c3e488211c9e0f041668827118625443c24e4f883e0f7c726c32f1bc60d1c40880bd109a0572724c41b07be392420f841d081634845e886571c8a392e7208de3159d39267098a0e9c8f002400685bc9c8321447208ab49c8b19c46fb4e43909a211c412884f0d02390658081df0da538fe0d486ce8ed31da41534b4f8d1e2d3a71ec5850bbd38ee3478b989c731e045644e379bca275a710c6811c41248649089fe9c6b21d455a4e338dfe1bf44024921924229f2080c0c3020138c636585029c5f084c15f4e2d87ae353a715ca43080e28625cac10d172938a6713825d0bf21a9c70f4b958c362e52713c25d09ca387a712c0a9015a09f2711c2ef05f209da17ac2f515a1124624887b49b7f0d7c68e8dbf01fd388658086cc9c330acc3b74dd787ae371e0ea845e92430cbc6e3862712ce269c48f89e5153a2a641c9817b150e088c3a58e1307ba0f6c49086710d061a0433e8a631c321f1c7048a8f185e294c6b989c91bee185463a8a169ae71d2c6cc804b05de09e455a8235159e1ce4256859d097613f2490ca9907262a1c111832f0e960d2470983db07ba0f5454e817b148226a448f8921134e259c6eb87cd0f9235d4202841f083a285c7058a8f113a15d458085851c4235cc53185ff0cba17940e7812109020e8c4e44d73985e37dc52989c91ade35ca710cabf046a097412f82770616387c0df84829c3f006c00b8044957f0dd455f87389c3b012c13d4e1b8ab21daa70cc74b14c6269c4b387cb1582107450b882b102621b444d8df7062a27246cc8a5319fe30bc5474e17846a09da70ac04b0a0505ee1c989a712ce102c3e587cd0b0e1a0c0bd4e0984461be43ca8e089bb31e446ec417b865e102c1eb817a9c27088c648465d923e269c36786d30aba01a445c865c82f70d1c1de845d1a9e117c05e817b061e037441d882e9c23164c42b4e0f8e061c1455b4e0d89ba362a702c3931bc70cbc6f14e038c9a2b3a6fdc10d0295371e53e8dc713fd372e2dd88089b8f2a746e38e0313ca2a645438e0504460e4c197874b068a0f6c1ee834901ae2c144a487cd0f92101420f841d076a29c44b389a7152a29046e58dfb0f5e18cc31c864d0b022b426fdc717094e1db42e8852b1bf5382e11186f91732382638b8ab50ac62b3a6e5c9a712ce0e4c197834507aa2c142fd86150c262724529804b1b320c2c24181cf16ea1b4c3678ab5105616746e54e078f0e01a44624e058cee29c2268c48b09a1380e70189e485470a8c1064e03953a29c45438677123e269c4b38a991baf088c1c98dd7192138064cd895b15a137fe18a827c9bfb1d3c5254dfb8c9618d26fcc04b03ba04d26fbc6151beb04342f947078e0e37ce2dc87b49be3077c36a4def847a08e455b4ded8b321ea26f5c64d1bd316743664de787463796086836e9bc70f6c6f0c21f0689372e41c86510d962b3c09a821f1b95377e13e827b0406092a6eec53707fe2f6a6edc5990d9937263b086308ecf166c568470b88360d7a24bc393160a1f34205841d083e1f243d785ff0bbe17846e2803f092e1c742c28dc9105e08643b3870a9ba716342d84dc79ba62a1a3b3c8090ece371a6e9cdad14e229f44ff8a99123e298c4f28a9d0b6617fc11189491ba5376655a8779159d375e3e687c90f1e1de43bd83dd1bab107c20e8ad09ba7177c2f08dc90f99203606e880d1079201e40383149ba303ac1b74dcf82b22b226e6c83b104537260d98dc5007e10743e48585104a20ac41e88551b9618cc36781551b91372e19786510c9a2f6c1ed834b192202ec1c880dc9b930ed40ef83911921371e061863895f300fc20e87c90b0a2be42674dc5815e02ac36949919322006c00b8019115d370e19787b49b6b36d40ad4dc1834e030c0bd815a9b7f210c4174dbd83be204442a4dbb899e003c44d4db993e619cc4f84db7909e077a6dac8491569) (q (ReplayFast.packedGroup 6 0x20cc737882a892f27941c9891f134e259c0bd87cd083a107c7028be715622afc5388ba114a6125c5318c2f151e35ce5438cff8e8a382a5d0c60d0f921f343a7804b1bd633fa55fc9e5072618345f38e05123e269c4b387cd083a107c3e4832f0c4e197455f8a63150e088c3a58e0b06922a3c0968c2f1ae6294a55fc9e5072618345f38e050c4e197448f89a712ce1f3420e841f065e2a1c111874b1c160d24547812d024209e42f2823517412ac64f283930c1a2f9c702817b1aea285c48f89a712ce1f3420e841f080a0cbc55f8a7115622dd43678e031d5935ce74c8d72957f27941c9860d17ce38140bd8d75142e1f3420e841f080a0cbc313865d15630e4c48f89a712ce2a1c111874b1c160d24547812d15622afa6ecc78f1bb13b2e6f286b49d9307143234e4f87261f34205841d083e31d4727864d0d9e3884763c1df104a2152762c6d30aba1b3a761c74f00963a6257cc25f0e711c762b286cc892f18346e287cd083e1f2419785b30f6a177c24b86fd0e3a2be26dbc19101a203a267fce991ba931d63e6840b083a107c19783dd1d7636dc1a3417b82f62a62582c6130be505ee33e86810d0619c463a8395160a2f9c4b389a713ca298c702817b0f9633fc5478c2f14a62a1c1118d7299ff27944d389670d021a0c3a28e09150d05ee4f28e0502f6269c4b386810d0610740488873062a33fc3a78d991d83088c5434cff934e1a0c3408967083a20bc44c87c70cfa298c4f28671065e294c6178a8f0e8a33fc54344d18096140426885029d7f08fc5b34ebd81ba0d2275dc32f1d7531d633e8671065e27944e48a63072637dc30a8c75142d3aee1ee8d109d7315945674eb787ae0ef275ac21906912f9e19783dd17cd3ace71b83ba9d3f205402685009c6f0a743b74b53815e02ac36a4921924238dc5008b5313ea27cc33b87cd0816107420f84051aea27a44fe864f12ee24dc47787bd05ae0f8c74f860d1d553a7e4f68977126e23bc4fa8e9f13613ac61f082cd07753ab620f841d15693a8e2cd84c10a013a6658085850a011c2e19a870a9c8310c47484b539c6e27f449083b1140225dc49b88ef13ea39043068e991aea1f3466089e9083e107420589ed1d56192c32b8ea314021f243e6840513ea15d45ba8b990b0a1e3c0e789f913f62d4c3b782dd0802064c3228ead0d7a027c0e4844d057d3ab63558e9104be2afa5a9c8f109060c841938e911d5a27c42f280eb089a2d4a757c0e503413ab635581150c861914226854b02de0262755c7cd083a107c3de86cd1c420f84754c55f15a13a664e6862712ee24dc47786710d061a0433e89f11d32195c32c8ea70f963aa455a8849159e0f8416683bb077e0cf40ae4ea9873a1e5475489f90e9e30bc4f74ea792ee24dc477841d1d473a9c55a4e998cfa27c434086830ce227341ce8977126e23bc3de83e107c63a6c75187cb1d323aa6177879505f227e413d8c2f009627ba751c6810d0625dc49b88ef083a3a6655a8acf0f0227da720c9b113fa25dc49b88ef13ea3a6432b86591d4635d43e689e9080a107c20e840b13da0e8c6f2896d1c823a9e5678ea58f0627da751c6710cfa27c430a8df713d236bc19a8c75883631d2750c0eb0be53a664d889fd12ee24dc47789f50f7a2d1c1f083e313da3a646ba87cd13d2101420f841d1d3f0e8c6f88e9d9bca25b274dc74b13ed3a664d88977126e23bc4e686710d0619f44f88df713d236bc19a841b15823a6430489ef185e2b4c4fc4e999a3a37c274bc5670b613a561ec81dd08bd3a464bc8017003600644684df19c4220ac72d884f0abe37c2745c5ff14c938de71b89211d223a2c1c989211c6e3a4e6d48bd09d1738dc4908e8b1d23276c747ce8313b13a2e4908e8b1ce53a361de862b0f993a2e71b8e89124136de6e28e210d9e20ac0c18db69d133a0c743c3df1c2629a2493c537114601a4493800e9d07193c5e84e379c6e279c741839315353a160d680c302b93a0e71b89211cf6279a740c1b3035204d227dc59b098213ea73fc1b70cf62ad273ec6f90e821c5a73dc3df1c262a2271bc9211c6e276c739839314f539e61978bd10aca378c68b8e758cb6204445b4e7387be384c53a4e638aca196c45c8de300d138de4908e371cc639cc73a87cc9cef006445d4e7593c639ae6d783951cd626ba739c7cd0d021a0c690893311d625cc17ac3df17a2195c1978c9107761f2c16a82f49cc71b0c1bd83930722392c3e64e5d934a37dc6f286ab0d4e10c46504e4d80322422725ca151cba271a361c6c30c4e392c726891b16bb2efc47946c38c4e392c3e68bd10ce219f436186c71c9a2d744818df711cd37366e680dc9c9b0cbc1ef8bd11a420ef43e686570d06393271bc9211cc638dc4f14de98cae37a271bc41b139e1014313810106ee0e544d78e370836102c20e841f1ce32f4432b8d21139e26bc735893311d625cc7208acf0f062772737c5851cdb17942ef80c701f939ae338867d1bee275a080c41b139e24cc47589730816107420f8405065e0f7c735860d17a2348464883470cae0b5406c810110222f6c41387c9109a2174461882102ba1e141e0821d054d39ae4e9893311d625cc4d783a31cd638de2ff8e369cd70f7c5e88d211922195c16a8e5a9ccb02ec2db85e09cb72b3c72d8ab49cc72484724839107260ddc7328e629cd3) (ReplayFast.packedGroup 6 0xe4c19785311ae63ab46ea8839092e16ec2dc80dd1d6a20126b9c3930b0218e431a87af0c962a1c111834901ae3c02298c3b30a620f6c20e841f07ba1f246b98dd9150d35ce40988cf0f9235cc3cc45318f920e4c205841d08360cbc3c985850a622a1c111834901ae285c5208a631bf6272267fca631dce2722298c3db065e0e4c77f8a8704461d2c1a480d71e0e3c0c05d85e687671f241d983b507b60f7420e841f065e33fc7608ead1baa204c46784970f5e16ec2dc8805043208346f787990a62159431a4ec18f920ed42c086390c6a1ebc3258ec101ae0d0c7804cff87b60f741c9840b083a106c20f832f1d82035c06c8343150e33fc783ceff150e1d2c78187b51c661bfc42f886f1e0b092c18a82769e071ebc67185d09d830e4c1978ec106913c062e884a7150e1d2c38b4eff8cc229c277ec3bb1df7081416482a69df3081c1144ef787761d7c3e54e6397a215941c98ebb1baa1a2c7314dfb83ee37ea77ac6530caa3752779c15902aa03726fdc3a31bf53b5e2d9860317a2177c3e4818b0ca613142608ed6906b07dc3784693906a1a4a778c4a30b22139a777c6a10d3a387a776c039007a255c11182789dd7389411189969dd307dc1d184809dcb38cc3da4c439dca02cc05b8c430ded3b9e0fb861918613b9605980b70de93b8e01f803b0bc53b8640a804e9dbf156c6ea4edd809e3b6e13e8ed984f20bac18a4ed580d222a2768c6191be93a9e3018e6c9d4b0e4c1c58a3e9d3b28ec6178a32957b185c55e4e4193da379e20587cc924317f426288078e461ebc2ef44d18c161342362c65907c61ef2361c88f104508ae6608de917b5019e7688e73140225dc49b88ef13ea273449089fd0ffe115403388070ce21a0c340867d13e21b0c4f786090f961b144f48daf066a0d7c5b38d1d1d6203ac11b8ab5105621b474e85f30bf212ec1158615136108ae42c874f0096366407684ff045612a440246c58cfa27c434086830ce211544bb89371bce1e243ca8ab51056227c4368e9d0d8a37dc4d846c58e9e18241ce804b1b3209ec39084ff0a02156c36287bd07c21c543c24de7869e11544bb893713f2379c72089b09bcf1d3c1ce804b1bce3a6e17782f904f5379e415882f10da218474e8dde8d8727f44e687cb0d8627a46d78b67047e30bc4fc46c38d8627e43c489fb0c2617c42f984d509b2044c08a88d11d220964190843105720c22403c7cd00cf11544fe8977126e23bc4fa89cd083e106c20e89e900ce19c4340867d0f8e3ab4415882f13e221644368861100e379c4d8839d0c1a3a6c4f7804b1d3a36646ef827b1d9a3a9437c82d504553a960258723097612fc2fc8def01d60cf409980c10f693a7616883149d37201c36189f90c2617c425d87230df227da361c7510d85201e4e6873b0e9e1d144f789f90d8713745d687350bf2044c4684067883a107c22a89fd12ee24dc47789f5139a019c3048cc11bd21b0c3048cc11bd21f2420f8ec31d4d019e4e68e9b0f92106c4f4841d083e101422a89fd12ee24dc47789f500ce0ddc1ce89b11d3a330475586570d873a9472d406793de106c4f4841d083e101422a89fd12ee24dc4fa880713620e8c0338793105620bc40a886d1086013c361827b04f20b3c18a46c3936227a411a872106e604344b68e6d13e1019e4d889ef083627a420e841f08aa25dc49b88ef13f21b0c415882f102a21b4430804f1bbe0c5403180671dad1b0e3a8897911e215d4398825d0d85201e4bb893711de18346608eab0cae201c3c98ea51ba9201e4778977126e18346608eab0cae10744fc87511dae2dd42c28ed516621cc44f882350bca049413c82cf100d3b5e20e841f10263754467877f0f313b563068b750b0a2cc439889f1046a1794092827a9d37273474d89fc9da70e5c0ee84609da339cc4ff4e41821a3904767c4e50bf139061d18de5086639026f3c4050836379c4f44ecd8e0a08e43924ecb89423b262b484b89ce704044f38e731cf62a6a749c1cf0da139ee1c98e7a9d1f131427c4e899032208a743c1dd01b939ce0808a9c9ce312f47214e6f83b6062c3674e6b9cca203272ec0bb01fd393e176827a9c93159473a4e438b6a177a705c02900560d2a701cdf7131531d63d7871697432f4469086570f062f6a55fc14d029e065c0fe42f58b661ed20bdcec90c850406080817b14f60bd47418a6e956320ec06e42f582f60bd45e8465d84462a1217ac10113c605ec49087ff05ea0dec53d83911c961f3450a89c706ee195c32c8e5d14c219742fe8a51150a268c4b189a5123a246c6c98783159e3ab42ba8b99151a1d44398876f04261b0e12f8cb31c3d1976080817b13c60bd41bd839114f6392c72187cc85eb29ec4f186c31d2504060bd810113b60e4c7394101820224840bd87ff08aa0e4c735839506fe36bc1bb87cd083a107c20289af1bca275c2ff8e70820305ec32e8e8f126623ac4b9862702021f345ad86831a420bd232ec17b0cba19dc74386c39c921b0a32ec7cd1c923a222abc4bb187505ee0bd8a7c892f18cc2ab863882f72a640bd8d751242259c4d3891f13ca1ffc50b849713920e8c5588df714c617fc727865c956327246ba8a1713ca1f342028ecb139235d450b87cd080a189c32e8de514c519761c989a712ce1f34205841d083e1f246ba85ff1c0a31d432e81df109e)))) (q (q (ReplayFast.packedGroup 6 0x3e2e47488e3006a00c400a8013004a004406e861f0182126c45786610ba13e0e1bf8223065a13f63dd834482bf23d41bf8f7707623dd4492845511c6236c01a8031004a3de43f184fd0c963e0c4808f8b121a195c32c864f0c12174448887490f06346c5ed884702be3e3c4748e5b0c2a10845c189049f1f238c4868659004a195c488878300d2208c5ed8acf0c9600d401885d10c9e240408f86250ba63e347c78009001a20c27c7c32d11c6236c0128f9701822024247849509f213fc2cd81231f1d3e5e1968f958f760d1a7c6c32d11b600943da8f130dfa2b3407680d901993e2e27e8f75124a23d47c58f8d12213e4e2ba8f709f2305c43224f8f9d822ad27c6cf8312021d241bf832d005e005400980110066184430f8905119603d41b0835f046a0ca414a875311821be42628cc30f8e1c8a7c5c64b19bd3e2621180f106bd3e1e256855d09f13e161d38ef495e70d8411a8af29f07192c1bf832d006a00c401780150026004401983290eae3cfc14a83a7046a232c1b080f500463dee30985d09eaf00d401785af0c2e14a227ecf791eee0ec47ba892511ea0054009801106523d5c48687fd09fa234c7aec75716393d5e00a801300223d5c304860d11a623a43ab8f7a9eaf1f8c1bf832d11c6236c01287bd1a42346c71083ef12221e047ab44fd92221f8c135837f065a238c00a8013004a00443a487bd0f060fc43c0877717b6208c56788190f521e942cc875311821be43da8f830692087438a8f5d09f213f4307804c9ebb238c46d8025098612fc56680c706be3b047ae4f838df2217419688db004a03041a1871709522b34121820d06ba0bcc1544f818cee1f3431984051eff054c1e64f7d87ea204443e4f77802a004c0088f7712593dee1d38f3e9ef30054009801112593dde47c8f7711ea3dd447886c1124a005400980111ef224243f183df08360cd4471802517a23ac47468ebb1c913bd6018802f1de93de61bf891c9eef3dd449288f911ea0054009801111a2004400a8013083624343f283df066a238c012890912220dfc3bb8ba110ba0d141dd87cb1a3a3bea7bacf6d19c210dc21c80a51b1a24647b4c011002600547b4892c9ee72f4c1e64f7185760292233c4670de138fe33f8e3e9edf03ec2f04f6d8ff21f521f9c81110fa0fca7b5c6af0c853da63bb89109ecf1fe43ec4f65802a004c008864b0c86354a7b1c615022d375e2048dd69ec3107c68c4f5f8c3617ca7aec42315693d6e129843106e53d6611283e506893d5e5678ab51eab108468e87ca9e9738843e487cd11c6236c01287c705f633047a586ce9ea715240524f5185761dba7a7c41106b93d362cf81d90da93d2e0d48ad09e9307dc2424f3f805e00cc79f4f478b5e14a27a2c6a501493d0e07581cf028d3d060e7845e9e7f0ca414d4f3d8dfa1bfc5664f3b918230f445d4e59806200bc72c4f398f061bf437f8ac89e6f05440a681bb03f93cd639380f31bdd3cce2c986469e6300c401781eb0212051a797c1bf03f936ee3da85e30bc20ccc198848b0b0636ea796c23f0e060d8407c88089e571d1c3934f298992132c55b4f27893e13b2792c6010cf63672791c0f513953c861e982dd08053c7e1e682dd07a50bc6178820905493c761f681d708c53c6e1af8ec1081e20aa78cc7b106893c5e21f83ca9bbb15542574761932a006400b892a89371ed4319863709361d8434585591bb93c563228649033e15ac03e4f138dfe0cc43da4f11807e2b3c7814f0f8f6a0d7c1ae870301da3c360788ab89e170f7c1a34f098ff62d5a783c1c1022d3c0e2c181b715693b061af82f706c139e62da84bd0bc5382e06c8333068d0ece029852480b30ecc1ef80671c160162731c0190036010a02cc06707620ecc73c83fd0ffa0f7c20d84051886398c70980591429398e03383b1076639e41fe87fd18860f7c20d8405141e016676080591cc53b061d883b31cf20ff476080669deb07dc0a84ed78d162e6273cc3b307be019c77a8e0b9c16187c731c9c71382384e1c98e129c170f7c19786c10722187430889511c16378c1a38a8512ae265c5258a5b1cc63b5c73c4f018b6a201277ac3b307be102c77a8ea51c2628e277ac3b307be102c20d840500ce1ff477a8ec18ffa310c1ef832f0d82047c1c880551dfe25447058de3150a255c4cb8ec114953bfe08f87fd188616bc5e8864b0dda1bdc66f81f503de1ea4190832700fa12dc6b685d10b2a005c0744ef5892e384c1bb8393090207dc4e34b078b4e2c1a774c60f0c0a2982760c60f1cc61f245e88e791d863bd21d9c06707662a6470283930c3e27245f38ec08a0702bc0548503130d3b7e34587c89d83247c4d389670bf6102c20e841b083e18743088a5314c61d3c0258ec1098a1304417809110c221cc6efc3151bbd3b0628084ff16023b7a02cc1f7074612141708401033e067437b81510b5e0162712c5ad0ded14c60fb83a302a1125e51c8a0f1dd227021d9c3b315310f6e06780e88767019c1d983930a6219c41c9840b0836101419783d507ba0f6c4b3891f150e088c3a583491c4a035c52084970ffa03647608eff0d163ab46ea8e330ac61c5a760c6ed0ba216642d784a714a635ce3078e148767269c03383b3072614c67098a86892f285c52089c90ffa3ba21dac3270f510ece4b3891f07661f241da83db07ba) (q (ReplayFast.packedGroup 6 0x23441ca88e9072623b4488802f00663f2c460873d0df20ca414882350e4e336c3108615120213144824cdb92220054009801112123f2c460873d06ee23441c988ed0df200bc019839511d20ca414882350e4e12ec7c2890d02be00d401881511cb2337c0e789050c96131436a8cdb11a53f2e1bb80150026004448488d1072623b41ca88e91f0a057c7d98cc89f0b187c7c24fb3886a057c21488f9121a004c008801511a239cc0af8f3100e200540098011080a10d42148431124a05d405287cd17061f2c33b8023115e04345a283711232095c3c488c09f4b043430c85f49f47188c77a4f9d835206ac3e64f8786d617e27bbc3a31e8b04345c44f43821a18645b74f41887e1f7a6f0c0eb1711334e131837499971fe45e548f585ee23d262ac20b04060d1247ac2eb08b915ee320876c84e319043b8426d8d463d120afc8f104e223d40af88fd04da24942088f87121a1fb466544b188220cb41bc8b9e84e312c4480815f11fa23d41368925082209c2258c57b0c4223a2136c011002a004c13688b31f0e24342bd88e902be23f40398071006200bc48487f50962332c2028c551f46052262ac15f18aa2414039807108063e92665c8f51f0e15ec474832d02be23f41bc8071006200bc1af80eb1e820522448c3e51bc115861f28345059f0b3c22e44fb84aa1cda258c8f502be23f462a89051f0e243400a8013002224242ff83791f5615ec474832d11c6236c310890104e2103466984b1001216dc07c83610bc2178c33d84c51f6620ba258c5ff0fea238c46d8ccb102e39fc55a804d0b3613047bb8ea309f61b342ef8f9d0e9215842da883d112212c2665c8e311b620e47ce8f7719963d0a7cec1db08b203741a34f439072005400980111e8603747ce83469e87018c1f3831308c5334e0af88fd11ea004400a801304e2103462a89051f0e243448485ff0fea3eac2bd88e911c6236c018802f04d60ea46698e7f156a13047bb8f430bc9334e0af826b0752004400a801304da22cc13884051f0e15ec474807300e200c40178cd301d6051c7d1c1fd03723ef2669c011002a004c138840511ea31544828f87121a24242ff815f11fa0de419688db004a0d8473c8237100a16dc66985e084e323d47c3890d002a004c008890902be23f43fa83790af623a41968071006200bc1af80eb103609c413583a9028e3d060e781fd037a06e47d1481b8fea0fee1f381db08bd09c60af88fd002a004c0088f9d18aa241447a832d02be23f41bc8f87121a17fc3fa835f01f20d747d5857b11c6236c1a3827108b909b647a8c55120a3e1c486857b11d20cb40af88fd06f2238c46d80150026004420383d707f617ec310890912021fd422f81db03aa32441a38b6706be117405d826d04e309c467d80dd106e20f4415881b009a3a8a1fdc011002a004c484815f00e601c41d883fb11fa0f5c47a840718aa24147c3890d0af623a41bc8031005e1fd47a04c558af623a40af8f8718aa042c7e44fa382be23f447a8379002a004c008845f17c60f547d14fc980e200c401786151f8f052479785f298ab3e1c486857b11d2057c47e803500620054009801118aa24943f686150ba23f164968fc38c962f527e0c7530e613efe5ad8dbe98ab15ec4748f8718aa1aa40388035006201d430a866f0ba13ef620183cc9f770aec1e94fb99d1201327dbc5830e4531560af8f8700e207f42bd88e91f6a18540af88fd0af623a447a832d06f200c40178c5502913ed620287de9f6721841244fb185761dd27d7c2bb08820f4a7a0cfa51e8205227d6c3e90fce11727d5c32d06f2103c07d835e9ca7087c7294fa98fee1f52138c30b046a00bc019873b04e20a544764fa78d1e13042ef4be386f2101c5f14fa591ea174c196815f11fa0de400a8013002203ac08e81c106be071c2038fa3879a22ca7cdc6fd10113d1e01a802f0eae3d1a7c3c57b11d2057c47e80150026004430f892d19be192c5e289088af700540098011121215ec4868f9b0c963e84482860711ea15ec4868f9b0c96004400a801302be23f41bc832d121224b47d0890501ea0fa470583451a2e0d7c7608361081e080c3258fa1120a238c46d8035006200942e8861d1222240411287491cf220144048ab5104613047c34fa1806a00c430885d09f3f1f345ad86929f3b0fa44964f9b802a004c008890902be23f47c9cbc5125915ee0088013002a15ec4964ea98ce635422bdc0150026004448488f502be23f43fa81dd0d820cb41bc88e311b601cc038802507d2345c20183451a9e2fcc2028407081a103c45983cb079a15ec32b8d53159e05c455a8f931b3d15ee0ee87f50c1a238c46d802518721b542bd8ea89eef19ec72f415f923a057c478449b84c21ce20afc8f51eea24947bb8015002600440af88bb093624427ccc3cd0c8a3e5e1ea8f8f8c961ef27c6c78f1055126e7bc82230e960dfc19683b108aa238c01287e30f060d241a283f10f022b3c5ed882310de211c4478f83093603640ad8f8d0f5e1c5c24784af1b3233ec18a4f8388460d7c0da87cc89370dfc111832d068a0fc41a483b1108e3e0c24d8f8b817a056a24dc7e306fe1e0c012832d068a0fc44718781104620ec00a801300221ddc46a83d50692115446d803500623e2c48680dd018202ec24d835f1d8222bc2028df10eda0f342fd863f0ba1) (ReplayFast.packedGroup 6 0x1d627a5c011002a004c48887771fa6235272cc15f00220054009803111a20e8445d891119b6254445984290eee235436180231eea24941d188cb0446115479f8e7d0ac61ff4239890d07960f3415d8171014a15d435385491cb23d943418f4a8d871b0c7ba89248d87244400a8013002200c40af890908aa23441d188cb074222ec1118cdb1c763dcc73e856311c6009472c8f3f01e63e7466185e50262132425780db0d853dce00a8013002200c40af8cdb07420e8c46584550d1e1a4472cc911002a004c00889090df2234445d873d02be0d3c47188db03f63cfc72c87250f9608f44424f3f9222005400980110f0624b272cc8e311b61e5455a889f0f1224441118e7d0ac60094704878719730fc406d834c83f71efc00a801300222424488873d1176234447188db004a01645f38e051c121f2a018c03102be07ec665892483f707ec0188cb90eae3cfa65cc0150026004445d8f7903f600c422a8cdb1222057c65c8751121223444a888b308520db411a82631cb20bfc48687fd1e6316bc3d44ef5999a098a65ccf7903f600c422a8cdb02be005400980111dea242465c88b308520db446882351cb23e8c4864ef59ef207ec018845519b624440af80150026004465c88b308522e241b6823512121d2c46882231cb209dc486830b1eae1ff408c81ef09093966488874b11c6009411187810f06348413b882710e60c5417782ed15cd32e67bc891119b62544478428782ea19120fdccb9002a004c008803102be01c41438e590c2224340fd8405085210cc21a8175124a1f343388677115e23962e0864483f7396430880150022004c47c815f00e20dbc08a85eb03f624b400a801300223bd41ea87bd0c96354c47286449deb12043cf847c9cb3004c008801511a2057c66f864b125a2f444598429171204540088013002a24b466f864b122201c43de83d50eee0f3446a8177153f18fc3b648f99cb2057a143c03102be0a1c75e88f901d63ecc1b748f980620a1c75e890d02be3cc400a801300222414468890111f2249421a836d1fa22a7c4574ebd8c3e3bd254fc015002600444848901153e057c33886ad1986029412f8914953f057c21a8f6691f339e408f8cdb1222238c46d8015002600940088fcf115e24b43c188f919be187c486867d1a4217841158de910221ecc2db8acd107a087475e48f98022004c00a892d1222192c330890d0f0219f47a548e591ca01c40398075153e00440098015125a24441e387770ede2352476c4291ee50a1e00a80130022241465c803102be232c7f08fcd01d604646b8836b038206ec143892d1ece24947e78f99115d0a1e0098011002a23440188cdb122201cc03888f9125a10044a8847d050e23b27e7c5b31f9d3f3600a80130022234466d89110062057c471802517120dbc47c8405086a2f9c4928b4d170624b43c183df1f9a1ef27f0c15f00220db41b88433023132e648e803119723cfc4764cb991e2240466d89110e9200c47f08911044632e248cc9190eee24b27f2c7890f9532e6008801500262444480826b0e92057c65c88c11fca0db411a8cb509e209e27f2c15f085210c4219843511f202940338fe38ffa3f1265cc90102be00543978731046a09dc13c830b009632e44748e598c2a39627f0c911044639f448a872f0e6212ec11a84f904ee16647efc30b0f4d3f7625486fd0e2d3f6e46d802506663f661988acc9faf057c21e843b01492e060758b809fab12ec65a4fcf8d0e17827e2c5a70f45374658085a096672054026426d887e1f5a018c0130022005446888fd166600c47e28fa080632ccc36080150022004c48480311196244446888fd19b6238c0128905125a0fa46e8840508be075c136892517aa2d343c18fcd8f0239d2136c15f088a09b47d44dd1802a004c00889051196057c6e8892506de35c47c2c7f70fb13746360801300220054468891102be238c0128bd50f06192c3c08cdf0c3a24047c28e751ba22fda7c2c8e311b600942d98b4d0caa3e9c209841515a12cce00a80110026242401888cb11a223f448681dd1f0a24b466d815f07d22ccc22f4f85921a005400880130062232c46888fd1f0a101449683e91a9d3e160af8011002a004c018890d0066008c08a88cb125a2d660098011002a234447e807300e2100c5ac8d5317892d661f4890d1222005400980110eee353c46a8b5911660f2c15d80a50a921a9c7b28bd496b301c400883b108162d1c0ba89250c962d62019c0eb0026004400a88d100e601c42e981191ae2071c0e08fd1115e24b42018645079a192c5e888f8806324440098011002a234447e815f006200bc7c289151f9a187c30a890d120a3f3c0a380eb02123f44457892d07d21ddc46a803306da097c7e9cd41014900ce4888cdb02be00bc00a8013002200cc202836b08ba0c2c14888bb129222cc5c1843f12493f462d986730bc13f3e0af8071028207f40de836e9f9b004c008801511a23f3447e4f858026004400a88d111fa3e147e6ccdf1f97192c7c94f8592221be439e80130022005446888fd19b6238c46d8031005e009430f86210c2a24344808905098a32d4391823505f23e140a380eb1cf2330c2f1867f0cf616dc4178809125a0fa462a4f8582be01c40a081fd037a0dca66dc0150026004448488d119b60e3c47e4cdb802a004c008890906ee))) (q (q (ReplayFast.packedGroup 6 0x3ef63f087e9188626527d0ccb5098a1d5c4c449598f662562764cab31d913e6622087de9e6b201c2ef85e50f261ebc2da85b71e693e4e3028bc68bd3191c32180d10bd217426e5c5b91b953de634e85969eeb0cec3da4db58c7218c40d781811b693dce426815a9ee316bc30e86ec9ed31d4c5e14f5787be0fbc212886517b53d4e6f486cd0d9e166c0c28ad09e8f10dc3eb4f3f92fa006400b801b12613cce3de8f158d8e117a77fc7cb16b63e741778ab4834b1f9c3de8eb107760ef45ad845f08ba159456782e9034a2ad2777cebd14821fac54e4ebd8fc61fc45214cab948228b46558a169cc716bc3fe86f69cb301a446287849c871c4478c4e299e661912450c53711422132465c9710032006c00b88ca9c4f0cb45c94e1f865a0de41ae4dbb833a03a26c4ca5d1d7e287a686c48b1c8500460088f1499bf00447774cdb8022398a60ec0111c4d25a60088e1e924b0044714409b8022026a04cc0110131010e0088042813b004404e40458022011248ec0111b11011e0088046923300444b4407d802201f248ac0b701663072488c6870f9124363108148920b15a42a648fd832605d247cc37f187d23c61e18209049123a634884150f9d238e0088045008e1cec39e873311810d9657e84c9044314e424e40a58df201c403a80a482bf178c2c185e0814b37bc55a827705a22b3a03ac23d1c461c92038c22104362b2201ac3a108523322019c011008a010c196832f126232044594031843a0cc41a44025886a00561d08372802703d409840118026004400a8025125a00c447e87f1123900c60088013002a24b40128f75124a1f8c48e402f822a0dba012c8f1004a00bc4828031006623f2018c03102be005400980111212181c47483a31d7900be0088015002600942fd8cdf1ed2235449680310cc2057c01a802f00ea242401989351dce232c30788d31eae3d1c2d787510a423bfc26c88b31fae153472c8f710ee500ce0088015002600942fd8f728063057c00a8013002224344848d550c1a23a447c810d07463f22012c911002a004c008891900220054009891102be00c401288e911a20e9445d8223074623f44848be1116600cc48a807106ca3f5c039cd0d0e7101c60088015002624440af8031004a23a446883a51176088c1d188fd12122f84459807300e2238c6a08f51014a05c47de48e380220054009891102be00c401288e911a20e9445d8223074623f44848be1116601c403a88e3079a05dc050854d0ed9238e0af8031004a23a41d1807300e2100a012c8f11e7e047c4718024992b070408c48e388aa00cc48a803102be0ebc46dc753170d00960088015002624440af8033122a00c466d88e311b6009449a83a1121222ec3a58223192a0d341a280db0f621ecc38b856317b63f6c7ee88d30ea238343988905046a36ec0918278992b336c00a8013002200c40af8935121224441d088bb0e96088c4718025192a0d2406d8f530f5e1c5c2b1848f1db32b3c411886f111e12bc0258ed91b313d4e00a8013002224d44968cdb002a004c008803102be24441d088bb12a222cc2148011002a004c488895111660f543dd877711aa0f341e5815305761db42958637115e05c47a94c9587aa005400980110062057c49a890912220e8445d874b044600cc48a88e3004a1ec43d9832f0e2e22cc2b184291ef21eec3bb83f111aa0f341e58bdb02a60aec7ed8fdd091a234c31b8d8b115e136c0b880a496b30f94112834c920313140fdc5b3192900ce0088015002600cc45781fb11fa3e84486890911a23e4c00a80130022193c49640339f42243400a80130022057c0188f99121223441d288cb03f623f449683e91a9e10144808b59120a00cc00a8011002600c40af8f99074a232c0fd88fd03ba24444848035005e0dd411a8289196a12ec29185990da619c433e87df12492d6647e801300220054468890d125a0fa46a7840502be2d6430981150d5617ca480c1fb11fa004c008801502be00c47cc88d11f4224341d288cb121224b41f48d4f080a1c644808b59014204543558fa389d217e2480c90103f623f40098011002a057c0188f9911a23e8448683a511962444484892d07d2353c2028905006613145bc8cb49f43244400a80130022057c0188f9912121cf446883a5119609ac0fd88fd0df2336c1a788e311b600947d18fa119be241430e8901098a32d439182f9125a0fa47058c55048e217c43188050b6a39e457e8bc7036a02427d1c015002600447e54f99802200540098f99121a22ec0fd88fd19b624444718025125a3e8c08f88d104460fa43c08783069a0d146908fb3866637327d1c3af00613e660fd88fd00620054009801111a20ebc30f8f73925a3f0c66f4f658d323ea27a5c311044209da361c3ed04e319543de41fb8e3200c466d815f00e20054009801107460e8446586c300463dd413888af03f622cc2148e5902ee0f3449683d50f7a192c7d08d529cb3057c009809f022a334a0fdc9251dae005400980111176234402c81fb174b1a343e642719ef2004400a80130d86008c66d803102be23441d088bb12221c644a88777116623542148e591e960aec5d2827107a53d2e0af8011002a004c01888d1074222ec4888cdb12a222cc21486c300461c641318f4b022a0dd25d2c15f08520e8415d832106121e943d48369174a) (ReplayFast.packedGroup 6 0x26543f480b7130a24a405980b1014e23841a9898d186230b44be832d18960e9c4ba822311f20d2406b8189029203ac4d48ec106be1e0c3dd84231be12ee604b809501263a444d280b7130a01bc4ca80b3016217ec2ff8609177226344c48c31185a25f41968c4b074e25d4111834901ae17442538e7d1c1a2672625c0b5016602c40a7815101d62dc4625835e9777269405b898500da1cec3a58975074e2eec60a4c4d934a02dc4c280b501621cec3a5873d18993f863c08ad09a770cb469d4fcd803e03a278ec4050f95323e0868c8e9dab0b4416b84629cbf15942af86d4991f02cc05880a7012a024c47080970292053c06b83a51d222d644ba82231cfa0d342b183e707d2381a643c2d517b531ce3408e5e97772eec1184c718df21c9205bc06f08aa1efc05b80b517971ffc3d44bbb816a02c414d820f0531245614d8299041e08c2456c7ed0cee2ca240fc4a309d1069630a85f280df26940d289890c3a321c05980b70dde22b404b8093135a3b5435f89990ce230dc48a87fd130a01bc25d85ef09ba267465a823516521f34585897c80df06944c4861d190e02dc4568097135a3b544cc89a9016201bc6ab854d1775069640f8981034a0cbc4bc41a5935226945e58c71103e26041ec8915168e22b44d6840b034a2f5e0c3845e96e3035c1a38978903f207c4d688ad8fee30da40fc9a5103e245464380b7016622b44c6861116e21bba474c3e9065a0d1a456cc37179626a440f8915190e1b0449480a7012a024c04b83530c06187c36c897107361f2457388e90d1e1a1c20284131fc220ac4c8887f10da190c56c88ad0f7a159432d80631e3a062c0c38ba9062522b605388e107aa0fb41f583cb159e1df445689a0903f2f5c61b8c73135230dc4d28c830fee26b44cc875b1796115448a80b7016a029c04a809311c2025c3d3876d1f9a17ec30f861112e22634647899d0ea63a444ba87831d86088c3c08e231a56207a7e6c915190e02dc059809300da01ac04b806f0dde3b54338854d0f9a007c201840502ee0f32647cc37134a180c3fb89ad06a61b6464380950126025c6a289910c862b647e64c43831639d25e5cc8f186d245664389a9016e02cc04a8093012e1f8462185fb0c3e18444d28971131a1f8c3f889ad130a245437989910ce216cc60f8bcb12f93fd63e681b30bc13fce1c2836298c7318c3184ff188422b9a7f7c0f30d2217827f6c3a1199138f62c38e3c9fc324a40538413082a2ad20d2c929014e23841ec840b03493f4e3ca8ae69f9b1dbc456c54b11593f0e1f5845c9f7b104456a4ee58a96190a76ac0b701661bbc34a8353131922b615e88ac9d6b074c3674d7b85a21172635c37505120dba5fcc17307a12ee66358bb90bfe2fe2677c8e1014e208c4948cef04722022695c3f11a560d32677c929014e23844118bdb101221741988c6f8552083262bc6310eba1f22629ced50b3d30a6453859e97b3180c5e345db82e6191a25ec3e9068d0d4e7e9835286af0cc475a435399de03ac62b8fbd016602c404a8093012e26646378fcd0f9a0d5c3d984bd06a603d45948971130a053c0a483a701ae314c74844bd99de0d5c2ed85b50b6e1ecc3d78fbd18ae26745ec873b133231bc7e68fe113121f343e482fb0366025404980971d2212f42be84f9094e1d4c2e8897501ae3fa225ec929014e238455a882f100a210c10e8ea70e2e0e54253803101ae17421abcfbd18ae26744cc8c6f1f9a3f844c48cef0f9a1f2417d81b31252029c04a809311c2025c7d385df156a20bc25d84bd06ae25f439c8e9104ae3c4c4ba88090726088c05d833306910d5e49488e101f20d5c7724bd99fc23ef462b899d19de03ac7e187bf0ba602cc0588095012601ac04b899918de3f3439784bb09ce128c2ef801f093e1ecc2d985d11322035c07486431d2226a40a78d7b069230a41118bd89f8702cc0588fc29fd705440a780cf023933be6778c6c9fcf12ec3974cef8e76315c4ce8c6f1f9a17942f084bb0f5e1ecc7f38975012a024c04b87391d2208d412b8cef12f93f9e62b899918de025404980971fce174406b8e911fd30e4c6124fe79332129c38b822312f13f8662b8c6d0ea226727e6c0b7016619c433e86ef13293f0e1bb814f179e25c262bcfd31f7a266462b8fc30c9626547e689a89fa717fc4ca8fc3133131de33086ee98af26647e189950cfa3ef44cc8fc3132a17fc39e8fd312e230dc37c8c570e2e25e44ca86f90e32174c10e822312ea3f8426289890eae31da7f0c929014e23842ef85e50e4e201c2db85b505f21e4c5c188091fb706cc4174c578f7e02cc05880a711c2129c6868c570bca1c9c40380eb0f261ffc0a78ae1074625f27e1cfc318853f4e08f8fbd13321efc2e980950126025c4ca86bd1fa63f6c2538c570bbe16cc6db864513213f6e39e86f91252029c470871705aa26a449c8cc10f0238ec5c1879500d22b3c4548ab503663e746618fd78b3e1b4a7e9c9990e7a1be405b80b5012a024c04b85d1094e3a444d487170eee088c3d389a112ea1db43ab8ec89f9b19f449480a711c2330449c8e3b17061e0c3c087951c7e2b427e5c7170f620d227e1cfbd1f8625e2793c5271e4e14a27e4cd0509d93f0e3fe85d3135230a64c287bf016e02cc049806d00d6025c5ea87770806192c4d086ef0ce21afc3e6857b1851)) (q (ReplayFast.packedGroup 6 0x1cfc3914e5b92922792718c06b0032006c00b892c9c5f0c0414c4e018d3e1f526f8c053053537be02982989bbb04542f9496980d625a26ccc06b0d66369c00c80171e7e0114021837499df1f9472d49658e822592647c3e9191d325e1c18fbc992b01ac0c8807c991f0fc47ab405984d60162038c02b00e1320e01f8f2882031efc0804c7b807a37ba636c7f31d2931360558ec69897244c70048918716224261fc5fd1d4530de3a78d9898271c046094c2d807e3c0a60ac7e717a9303e1d08f5a981712346ee4bfb860638ba40fc591103d2fd60698f0697d314942c68528977701ac00c8017003623025bbc06b0032005c00d8934967b2cf44d449ad81a632524d4c06b002e006c00c8918934b278c12b8a8c9343038c06a499d80d62dda4b4c01912d1266678e836c932b106c5b3498d87d226261bc8c3e930b07545fa49819f3a3d4a4bec67712eb193c366497186660372470c0d9069102c642b8642814f10fc1b64097803a03a2035c06b133102563408b988127104470f406f86fe0d841a380bb01b901ae4d480950126025c7488c6d016226b461b87f9130a26941c783e90eee25c44be822312ea1d5c4c4871519061f843c0878300d601bc4ca80a711c21ef46908827159e21cc40b8ba1009a38c24becc370fc21e043c1806b014e238469583451f660d324bcc83d01b925c605889ad186e1fe44c289a5071e01ac4b8806f132a17ec2ff8609131a26243ab8e0d12ea267411188f9191e25f2059c24f06d901b62038c0e80d702c44d689a9177630dc3f087f9134a1ddc4d0876d12f226141cd806f132a26a404a809300da01ac04b840307d223e44be8bc515da02cc32789810fbe264432083cc979f132c7924bbb935202c44d6806f132a029c04a809311c2025c4d28e910fde0e5411182251a421e0461b8acf0ff221bc4c28bb583ba0fa45d0c45f08c60bb4189492988be118c56782ed10de0c4a478c7f906a710bc3eb40cd865a0d8205bc83d01bd02d621a8bb0816701bc4ca8405087e38b44c040b1816a02c404a8093012e269474880b30e761d2c39e8749189a2eec4ba899d131225f44b88bcf065a02dc1a283d5019a0d7c1b08405083608d44c0829511ba0f2a066c0eb01ea2bfc4c640b781662eec4b88c4d12fa26943a489890e7a26743a589750e7602d40588217182a0a5411a8bfb01ea2cc44c640b3812e02540498e91134a02dc05388e1019a25c41ca80b312ea088c1a987af0f661c5c1a2834905ae158c24780db1db10d4e1a9899d012e02540498e91016625d411189a500de26543f48929014e23844d48d210f061e04789882311e20ccc4048fdd192e2622478c8e1014e269404b809501263a440378995019a25c41ca87e913521e0c69080b312ea1e044118f13044624a41a487b501b23e6a1a9c9a906a6025c04a80931d2202cc4ba8223134a39f42b186f9019a25c403789950c1a1fa449480a711c234843c18f130f6a2f6c0348333159a22a42458fdd0e461e4c704859f03a61a0c3694353812e02540498e91016625d411189a51cfa158c0668971072a1be403a806f132a1fa43df8e730f66123c1a2834905ae036c06c8be919dd02ce04b809501263a444d2806f132a1fa405b89851252029c47080b31ec22ed41a989a917422dc44154353816e26140378995134a1fa40598bb5019a25c404b809501263a441ca8be71ec20cbc1358929014e26741a9897d083635d4560835f16ce19dc68e8ab5105e21244308e8511e10d4e05b8985016a02c41a94bb580de265405a80b10d022e646ba899d12fa0d4e3a98bb48167269403789950fd226040598681173226743a98c6c8167269404b809501263a440378995019a25c430683950fd226a43c18d2104d602dc4c28929014e23843c08069104e2b3c454886306a625f41d08429016633241ea899d1c862dc455a81d30d061b4c3e6859f17733a0427b84f50e2e1c9c10e824696e31e5457382f718e10d4e1ca8929014e0cb47c48ab51a3a3fc2059c0b501660e84214847c819b2ee404b809501263a444d2806f132a1fa405a80b100da0d4c30a8621131a262433e8e7118962dc41bb837f072625f44ba80cd185a080437f823118160a444ce8235181903362db8e651ca22f1c066899d189303ac59d4c2d80de26541a98615131a19f45dc8621131239c449488e1159a26a40378995134a1fa405388e10f0608aa5b8c06f132a26943f48097012a024c7488bb906a618544c6867d0c4226247388c4b023e30b45b88c4912f9312e03789950cfa24a405388e10f660ccc1988b830f922d3c2f0880905f63f6a624c06f132a19f404b809501263a444d287e9016e26143df80b5016631ec62589751ce6088c4c083450852312263dc097012a024c748892900da238410b8231068a0d2410081891cd5312e4d280b50162302c14d8291133a08d47d04b71985a025c04a80931d22269405b8985016a02cc058832d1896085c1118975052208d41ae8361080a03ac23e814707aa2dc2625c32d016a02cc05888f906920f5406b847d18f6051a616c06f132a0d4c30a898d0cfa26945dc8621131239c408f8097012a024c74887e9016e261449480a711c20e9c1d1897512fa088c19688f90692062473280dd106e20e4566823706ba10842118e6086a72ee408f8097012a024c74889a500de) (ReplayFast.packedGroup 6 0x43ee4ef8c35150143e64f38c35151143de3f28a7aa1eb0cac5e550f3950e2a3c878c9e5187a27fa877ca9d14c619f453e50e9a1d2296a876ca770cfa297264ecc9d15061c0454050eb94c219f453d4aa195422a12745ca7f1d162a6a874c67d14e9439e37d8716a1cb0cb41ae50e3871e3c3e1968ad29c1f3c3c3da84211c1d438655c835ca1bf01f486ec5430ed9436e0e080d302394366111838b04f1435e39e8c70a1ab105c20c8ab4a1a7074c36781b50269434611e90cf8f1a1c9284bc019212d38963fe8e24a19b0c74865c4310909432619487530531431e71488570c8d3b26764876ca18b3af451f87e71535430e1598772969316bc5a450c18b6619cc2ff85de9f73076c0ee8fb89b9f05546e750bf860e098285ec76f1b3542ee3bb8a16a16f1acc85b50b99b36285a85bc6b112d141be8378a5ea16b04141d750b3838a0f4c69982dd058142c602584ae9f17097c1ba8f8b0bde3652857c36b0e7142b6423815aa15704341d18372a153184c73950a790e62e82852c25306e9369e00d84df1b4d428e223810f06e9428608483729f170dd47c5909b0085427e1d28d690291427608a843306e9424e27284330862424a84dc4e30e712cee1d08b3aa13310a41e646d98db21b5c3d45097802e006c46c42cf859e0c4413e5095822617e2849c0192115424618587a8a11f216c411508d8eee2a02845c4e309ca005c02350898036005c00c8022a10f28cc3fa8a58a10b292c52990838eee293a840c39d009604ca633c39d18cd41fe6b4814e9b4f369c2fc502b8d3640aa83ec31f0f4d41ee1d381f702953e363c88f8ca0f30e8c5c4507788721f5a83ac7e902013eb63cf82e49dff1914321816b0a8601f275cc3e90fce3eb422f8bd505a23bfc0c38eb8a0e70f642058b4708be1174329865505a62b3c77f507187be0cbc7468bd0a0df1ddc52d506d8caa2b42835c0550a410ae615c8018a0d31e74378506787f20fdc03e40a7887e029c3ef8375074a35c2832c77714bd418e214836c9af71f2c5ad889c85a70b5c6bd42cf85a60b3a830c381066e08dc7a7505fa0be27743a28a80a0bf1cf43a589de80d72a1c3a589e4802301ac0084cdf80d6337a60ec06b183924960358924803301ac00c401780d6005a00dc06b0035369e0358da680ab01ac02a405780d6015a03ec06b00f9417616b83f2a0b701ac1e583cd056a05ac03e5059868a0d2438b81890ac6208a82bc22505ae0d1282ac06b12d2005c00d8019008e1cca829caf50e5e136c4ce4c2b874a30aa828c06b0cd2199c03e4c5b8c06316a827c36d027e0dd2826c2e30461412e1d28de496af1fdc5ab4e4d80d6006c7264ca180d61ab43578ca0a093201456783311121411e79587b106c14116506823f14ed410e41c88509cef01ac00d8e76a08319245888643207f06547944d33839634ca81ec4c30b36140281dc06b0cd619b403e50398bfa2f1a81bc6670c8d40d60358019002e006c4595033880e0e1462e4eef9dde2a62818ca1b0fd628aa795c23f1e5540be2c884a30a9940b60108547058140ae035854300fa19940b286449f17044c1ba4f2983823ca27bcc4e50b4e3de269ccff11402101469c87cd0ce23fe47c589fb0eda15242c889f3169a19dc4f889f5205318442f85019839640627fcc9f713fe1ddc4fd8ff91fe228042028d390f9a19c40e381c3205227d433e867713e227cc47285f2a053070c0e38ff11402101469c87cd0ce22c844f98b4d164a27c2813c16b07a1409615a876ea0471cf44fc502186021e9a5dbc10d176d407e3c489fa9bdf1d5c6f7501d81c6041c0a5501b871227a280cc1c30c89404e3fe8cd8a0133e2c4fd4ff193ee3fc44fd877713fd3fc60398d8d00e6072c74883051fe23e2e4ff877713ed01ce4ff84050faa1fdc3fc89f513da01cc22184471f1501ce4ff87d50fee1fe480480731d2140264f689f5080a11142208f8b93d227ac19a83d91a722d1c1de864b0c9e054c804407380e627da7b9c6370c6206c47c540738faa1fe44f687f713ea27fc69c807313d210fc4f58b470eee27ec325864f158a27ca039c0a30faa1fe43fb89f5080a27f41a78aa30892404c3bb89fb1ee60d7411a80729ee71ecc7b9501393fa1f543fc8aa3080a404c3d9835f01d63ef4035876f0eda0f2415a82bd0a7a151c03e88d1202f039406a501393f21be43ea87f713ea1ddc4fd87b51ee701ac1d8897711de0ce43c087830ede1db415a852b0a9214f403e89f302f2193c31b88110c6206c47b94d3993fa1f848098a0113fe1fc43f789ed13ea34e421c84371d22405635187d49a73404c69c8a00a02727f4808c7e313fd403e0888098a01b27ac6ba89e8851f01ac1478054a01710745be50098c8a27ca803c7a3200b162c74b500382060262800c1ef0de13ffe16c832a9ffb1b7c3d44ffb84a62ec2064c0c902b53fe67638e909fef1a443e681b30bcd3fc63b789fa9fb71f343e4863105f6160444e4e618df239827dec77713f53ece4f5833513d13e862b5854e9f37289411189d09abf357c4e74f5b838e11227abc6490c8606540ba4f2981a605d2792c9ed13d226c44f58f1d8706101c6364cdb80d6005c66d4f0784a60db20cbc1fd03fe065c029814c9e070ad476cc19d08053b1e182876e9d4711143eb4e958d6239ce26c85f09cd70cb456a4e61898a))))) (q (q (q (ReplayFast.packedGroup 6 0x4556253873b0ea21d4c76584b91ad21f5c5a087df00f201ec81b87e10f3e1fdc3fc86af1e5e1ab40a98175003a005c161830904be0ea42e28feb22aa454c5438a95234b27944ff91a38446439a8a9cf25194a454c5098cb11b41454e8a991a18eee366c8cfc407147145f68be87bd0eee32c28aad15522c728b453e8a4122c627fa8aacf2516be4552792cf2513e901ce2e480728b2f1a5c2cb519d860a0c04172519b88821ab400d5199941e0dfc4fb5197934201028cac757097106560e58194a3272a2c4f08f0f1425456e00c915aa3231aa43ea518fa31e29f454c87f51481463e8c68a3f0fe629ea8c6c7ef0fe228da8c5c6a90be1462649c8a1ea30f28ac5e889fca30b0e1c56940b1803e152c05851838cca01f28c0ca1f01ea26d2747ca491d1e29da8bfc3df07b227b26b3cdb11ace28fa75fca2d142e2a3c75f89e4a2fb28945a38a38a2f73b1c2295177a2ee29f43f68a40a2ef1f9c3f28a36a26f445489b51759c6245c600d916f8032406600b8d9e889f29f42ff8a62832b02840e188570c9102c63248195038605d2039d1772032113c8bd9175227a02c4039840522de12cc8b8516f9d9645ba8bbd019089e45ec8ba913d016201cc25386a90d5a2acc3b6914d133a3b2c39c8bbb117e1be48bb88bea2f702c42279179a04a3bfa8b7c7730792191a233cd49002d113e8ba80b1203245e42e28d39089e45bc6c68016889f114c22786430a92267481a801719b638c484b8e4d06e21f8c1d08467020145be338917500e602c480c9179080a3b24259916f11b145e68ba8073016240642028ac5206a006c00b8e311a7200cc1ef8eb2a2ef006c00b873b0e2e1d5c45d82231d2145d676380b0a2e70cbc1a3517191b219c48b7c4690f9944ee56c913b0c8544f600b85930bb511a688a8697212e006c00b913d1c61119e23484669b1328246c489d6a2d728ac4fe832f0779458e71689c89a5f34bc4734eb7865e3ada1b3c14906ce05428b0c067145d457e51e8fe5147544be0518448816301cc20290190162431c0b9913b0c8644bc215842f22be4572897c0b100e6431c0b9913b0c864064202912f08822b0c8ab515f8d2e455e00d8190a277215c250809ca2673e6c4f5501f8c224542653d01f13f102c680c8ca72276114c05183070162455c18086d90d2a44cc3fe87a90a2615b48b084b9003e35ac36f8671080a1d648b180d722be45ac24383d521fe442c3f18a2d142e27fc19a916d86fe0d1a8b5c3a721fe45248b4ca1713fe459e5318d3b1391459650c837f1401458e80c84530602101483d8d39218e32940ba8193090e0ddc13390ff2292285c4e48ad514c545868a68738a277455c899901900e610c48b086972275458689991570ffa3dc47658642a2bf10141335157994e10148ab915d8ce2444a8adc6a70036456600b891ca2af445487f8d390c86448c3ab8ecaa2a728948a989eaa2ab28a451291539f36439a8a8c5f30be2336c08984df008d4536282914ca2674064653844f226602c28a7d08d151502c605180b0a29b127c273514b81a604628a4c7e31b25451e54a91438f122a3a653c073218e070c8a186ad0fa61a648a28ca722754516289856d0b61450e86380730c86215c2b484a1014612e404e82c502d201f43ea91418f3e1d5c3fc822f07fa0b9289fc22f05c943e65448a970df643e289ec7e312112aae5558a1506f228fa555caa3155544ee00d9139802e06466cf8e3081a303440c85137a1fe019c89189ea9cb727fc72d8a40a25315b43d4407380e6406400c8ec7225144d651c83e913ed44a6894807310ae190c80c8019088210ac899c405225d44c611682e4a25f3bbc338912f0f9a2a72897ceef0ce21f346bc512d9dde099a894c07320320064763809f060e0c148948215003a431c0ba80770eae08ca894c09f0042007425c8079225144ae3bb8a8aa25305d48635127856e0852892c4410886006261ac7fd0f51099e3e690fe80e7099c0398c350a2e14142898d410142028c229844f003a38a40ba8191031e34e489386a70d2e4492893c01d0be21bbc892d0ff21ee448c12783a11a6e04641b8512382024486516911f944a44763bb8a28832306440ba511b9552294453085fd14f5445687b8a9b222a2a7288bc067145930d605082670042007425c807902ea38a2606ca651522303452a407384ce129c3568ac50c8638a429d8153222e01cc3a88c9d080a1cec3ab9119150e30d44f25119a22228945afc32f16bd445e01084b8a08b41144ed51158fde29fa889d0ff21ee1f32888cc9d2209443e5418a5b1502292c886c4c51825441638b877713f6088c4f04267a20a164c57482670d2e43fc87b91078ce2311287bd10721ee2a62883c7e30fd229f2882ce29078a099c0b583c900421cec321853b0a9212e43a8875700fa101425390ff220a0c9c87982e5042e441c8855105a1fe1014880d1011ddf43147775101a21636c48808a951fca2a3a880d101220a440c0158777133e257c51e8eb913f5442e5499109950a1ddc54c5107993a1c5c8818ae6a20b32743e587172205399e7338a92a2072a0c3c48a8084cf38a405180210e7610fc3568ac3158a14ec25c87510eae3274133843f079210142538073042a085c87d8717150a27745078daf1e1d43e687c8a00a20343143e550ff9af22a7287ec717150d) (q (ReplayFast.packedGroup 6 0x176c56186a9229a24648d852558b2a1ce2893d12704b60062929c2b10429494646888bf1176468c46a524f85020c22926c71711f2283a8a0d14113c9492e51d84111421492615e83d2a25b44b49238a8721ce2a52923cd9b0822491651c87771479490e92289e514c6294c50b9243139149166cd92450eee270452589dd2486296a922ca4f14be27144f0924381ea4202886ca9d151e298c54a910d14a5490688187c8a47f006412c9126a47b2dc45685127a24e006235cc0a30d7148ee12f836ca47346dc86388570142034291bca8113be28ec4a489f89cb7396c5435235929227fa919c7bd22fe28bc4f58c15143548c63de917f144627ac6578a1aa41b45fc90689eaa45f1a5432151d198f61c9a09ec36d027a0dd2774d1d11dd2181c522522d830e118a8a9c7cd22a61e24914522b81a6010a715ce2b145d48a6513840b1475477e2088a1aa1d743ac54d5189a3be318451691891445489e34d91e10c89479e19a838723cd489615c8214a447010c0228014a443288c33e8a1ea43f28041c78a42a43b0b84200521b8a921a5c32152198c8a191c3568856a42f06bc0ae521580ae0eac148521387820ef417982a6a423059403e520f802e05a48fa520d87d2286a905c3a9028d48262628f2a9b13287c5048a33080e3622903c25906e948163f78e30a3ef1dbc8fb82bf80ee05a404d82bea40737144c9520188fe120c1d38c9aa3ff423c11351fd935224666ca8918819f033c02151fb86061ce24d9c37f072a26ca8fcca251582283a8fbd1a923eb478c03e51f3944e35d450851f1845a0a428f7ca0f22da27da8f6c90d029a0e9c0fe51e3855e1dba8d7c16f0131452e8d7825306da0dd41d2914aa3af286c2088a0297c717245f1504f83de398a7b5d1eb23c52f8e8278be31ed6129c3b685431d9646542e285130ea2478c8eb91eba22a019a8f4c3df0781479e20d8ad2a3cb0ae43b7504f8b923dac82791950ad21db2827cbe31ed601cc76485130ea2413c2e791ab82f6150c04f91e10c8a072434d80d5235643d28f0c16502de46ac03e504f8eda1dbc2a485430572173c77a83fd216a3afc827809b05fa0abc3d4807d0ffe05a432286e1034142d61ba836d216a010a8efca431466304451b51dda09e38c28dbc643236e191a5f1c5c917c5413e00b8e77206a393474888bf22fe384a5f1c07319c2413c0398f6b237a477428b85052316144c8aa87570a32129c8c78ebf0eda1f7c35786410b9e0ff41d48be31fd606846c390df01aa386446891df12692f8e1d481cf03fe053407591e11456285451f8be313f947866528daf23c2478e51289d1226639f451351e19abe0d7c2038a3913a625444f651ab9c320262827c0731ed646f48ee85170a2645543ab8ac519961f7c357876d0ede19042e783fd209e437c70c82af1dea46aa827c07703422fec82781fea3bf22ec45f88b307b2384c48451dd9d923daa8ecca63151e2f1c52951cb84863ece566822a994b32947d951bd8ea23b228dbc1c501a13dae7b5873b236e46f48e585170a261d443ab91d8a3b7256439351d98d2a198433884a721fe47643f08eef0dee073c0fb91db22922a628edcc9d0fc628b4543891f12ce269c5478a9513ca298c4e48789073a181c79a871718e21f4426484cb04de107c63d8e65026d476633090ff0ce212dc8e791d78ffa398c8eac1f523a70ed403e51cf84ce454c8dc87772287450c3e451cb9ed646dc8de866100e612e403c856d2396473a8e8c9bb0c0626e28e7c6970d3619c487f91c51dde473400c8468a39b0c8461a51cb8d2e215c34d91cb0eb2191c79490a52351472e3238f292352472612f8374a37b46dc7b58073237a1d5c89b51bda22a19c4253873b1d9612e487f80790aa640dc79481c5226e1d4c8e486a7235242948de51c18eee2a3a8ded1bd23821f328e4d11b193a140c3e687c922061c5c01582d5228e1ddc4af8a2914be2a2c53c8e3b198237528e3ca1d0c12288a8e2c2672382470e516841b142d47066cd841b223d46de7b591b70ae21d5c89b87fd0cc246fa2ecc5d90f6946fe28b85130dd946f65168a8f152a285c3c48ac0a36f46dc33086430c8a15c442b85690b16145c3ab80a101463dc4377818f07fa01f40ba801d045e0b147d651bb8c222dba8dcca25081628e28dbc5710eae3dac89b45719d9612e42b88642a36b28b42058a40a2a728a42058a3ca283088c4ff4f6b9ed6145c2899155228214148c587570a3201cc8a987f90fbe46c48d9c3210f5146c635686af22e946a600b8174a2ab1a643fb86610dd9454e8aa873b0fbe1abc75f85c9094e431c0a980d121b60ea40a6915323513afe5168a9913ca285c5208387080e3afa8a0cccb228146be4b491ab99b60dd28a0c07322aa3dac3ab8c9d094e1cec8a08a8722e327944ff822321f9450603987df0d5a1abc8b8807322aa1cec7b58757094e17248638153096e1f5c3cf91ab0136034c0b4837500fa0c0c8a051ab84b20c2414e9111144a27dc197917f07813dae03991551d9612e43ac807900f615b42b8903715863dac321815301a205d479486990d52007400b82c3063e0c243d4823505120a2c12987f91e5e46860a391ad23523c9465291ab22fe46846d08a12a35728ac5128a1d143e46ac51351ad950e294c5478a9914c646ae2628cb4a3533c948d3cb5f223d) (ReplayFast.packedGroup 6 0x1be144806f07f2128400f80730c8e05ec6be88fd04ce063c88a8be31ddd0a262b686990d5a45141fc84a102f6006c35480210eda01bc00f86471afa01dc161818f236e127c03991a50966054c18b8753063e0c2411a82890516094c86d91a0862f1d6439c823504be436c6b485c5062d2fc68cf8a24862f1cec25381491ace0c5c6528cab1962468a2b6c4a700e60fe403784a102f61db4323801f11fa35f40c7856d00ee127c5f8875321fe3dac3ff90f9014645148964f6b8ce21a5c00d8af923892fc633891cf21fd15b63388be30ada1d443ab8f6a8adb15b43a9913697c71ff434b84830642006a2b6c759065211f41d091c521fd140e8a987c888d31f243e68789249501be1fc84a102f60084039806f0fc2099c88a8eef08d20c848e6856d0dbe419c24142678d5a1a6400d918f228a4692037c3f90942191c0b5876d04ce1aa434c817b0d5a006c8a2849f00e6189c8d28f2f00de1ce411a830304be1d443a98d69094e1cec1e583d523460ea42e785c502a2359c18bd0e7248501be64e91a50912129c39d84b3096a446c3ac807d062e0b1c156921906120f5411a8253221640249268aa5005646b46cd8503065a0d1c06680bb065a1ef43da85650316208c41d882901ea01ba289c2ff05c9099e1fc84a10eda05ec32380730a262f8c5f8879f096a128432383c702f619c483387ff0d2e006c184825f04cd2fc65f187530ea21e7c0b5873b17e1455650a8411147d44a651c8b29141d2fc638c84b5004208bc33884a700fa0b1c17282ad003615d4353869722ba43fc3ff911b08aa442c28187c905f62fc48738917152a293c53c91018f32231c1154bf18f920bec48789dd15062a1c5258a5b14ea27dc5f883931bd2330411581a9036632fc567883f0da6179443784f51bbd2f8e0b59155078e1cec253879f00e62f8c25a906697c743fc33887ff22022f8c34b9129003545563cf879d00e646cc3ab9155003646fc90cc2ad249e0b928aacc9d0ce2129c39d86a70d2e43fc8858bcb22aa443c3e48717043a329a8d9c4b30eb1462e11189e2a25b1ea417f873884cf43fc133924714822ca450b50f980360cac8ca4513a1f21d4c1fc84a10c8e05ec0b580730a26462c00d912d00f615b48d98402a25b43e41fc84a102f61cec323816b0eda1d4c03985132316006c1e38671094e01f483382e10612097c13390ff248e44b48a08a86a317465417091be8a27008411791bf23160c6c28982e4a317006c8ca82d9079543e61fc84a10eda129c39d918b0eae43e43389100a317462c1fc84a10c8e05ec0b587592432006c8a2831f0f5148668ca84b5064a01f28dfc4b500f946ae15683caa32b163c3d4518b87f212840bd876d0ce2129c39d86970036462c3ab910121f1462e1fc84a10eda191c0b580730eb20c7c28983cb22e22f8c61a856d20cd45c618f912984a60c225f1d0ff04ce1f2492587890ae328f45948a128a270ab489445059f7a27da238c7270f5e40e21fccbe30a0a45c41fc91950ad244ea1fcd17100e62f8c28285710a2e11c43ac851307f1145e574864124910fe6253913b0ad20fe479d851687f344ec32083d3056a0aec03e83f9033a145c8d5913ca2e314145f180730eda15a482d513b8c8e1dce1e387729e771abc0b98faf227915c63218569232a14145f18471094e2b646c7851791a23cec45f450597c615c4708864702d605ec28b87e10a0a44ec03991151dde1a5c00c82b706420f2c1fb9129a25201f22b8c5170fc214142b891bf222945364ad8a7714760e3c20a882b189621b4889c1db1741145e5f185171c2205ec33884710a0a44ec1008073094e1cec889875722e20f2c15b80190d4e1a5c87f911b221a45346c95171a22646542b6807b0eae14145f185171c22191c0b5817b0ce211c489d820100e6129c39d83c708060ca488591550d4e00641268308a2ab43fc61a911b221a4536281910f0eee1e0c4af8a8b122e297c5278a79198639c45e3822b018e2b32889c5050a2e11c439d90ff0ce2129c880451788e214145f1913b00e6129c39d857122261d5c15883cb05c60fdc87f91010a2e08d49295101993a49048829170a1f72a3c8888a808a2f327487f91010f8e1c9487d89f88a0b44ec5f18073243205c428287571d962b0c00c82b7049a0c7c184450597c644ec23880730eb2145c28c85050a26462c8a69155243205ac0b884a723620adc1e583d5234a07f4201831b061208d412c90db21e6468c2e781490eee359c921c9f7141e296c4e091bd81ea03328d2c7f92365453603987dea27711c45f1913b0ce238442ed817b0136230446a914d11b21e2423487c8a29b2f8c89d8e110bb6026c8d851138c8619142b4816b00f92466021804506ee0dfc1b9893088e346f45f187510ae23b2c0bd873b0ea6176c0398919229a12e403d8233224e1a5c05186710ada43fc88a90f508e2444a780cab50b6e3c02873d0e70eee45025f8c791121e255c4fb8a7510422a1a238c6970d4e16542ba86711d9605ec2ed8d69094e495460c823519e217142e7811d07aa468c5f8814d08e205228d1ca93150627ec4f08a13044623e25f8cbf1141e27a48d189ce97e3446c211842117e2490c8d28a8697e329844fe89e3138e0cb41bd8bf0a487490c01487770efe140c4ab8a4b14ea20ac115514d894e494248cc7511d96))) (q (q (ReplayFast.packedGroup 6 0x4aae4b9893311d6274c8c4c7810f062dc49654e098df21d6418b8671028613bc39d862716264b0c963918908aa07e470487c71d9a1c8c57184bb25da1e0c3c092ab132619f4954898aa557160c0db8091105e221c44c8425256e4b6c3da8693067a320a704c6f925862c4c3e58067222e4b044f58a230f0634843418e0883f3419c33881f91dfe0c9c15a8e19227d07e683381f8a3131cec96386f925862c4c3ac83170ce2050c8c48a41146e260c3c187810d021a0c55a8acf1a4227b28c4c6f90eb20c5c33881430e764ab497987c725564622979c3990df24b0c58992f100ce445c75c89eaa5e302ac0568460a55b1cec96092aca5df101482d52ad87321cec96386f925862c4c3ac83170ce2050c27792eb0f8e1c8c25d92ed0f061e0495692cb1cfa088c4fa52ed8ce24aa487752eb862e19c49708ee515b23bfc70c88d125d33ae449652e1a04a41420fcd051056a4b843b841438c3a19845908f7104ce486c77287fd031e06e4037814303f247942e880e3008d4b9e00b8e76a5cb0e641a288911cfa0f9c2b18e06a5c715e439152e18c7e0f4296fc7a90ede0bf4170832aa5bb1e043c186c5173237543e652db8d8a375296cc8a50b3d4b5e8338cf8a5ab0c842158ffd09054b4e0ee860d1cbd4b4644f8786a59f388c57382ed05ee09da7cbcf970de5198e03786629e9b22947a65177822a45da966c59f0da945de2f885f309b2135408991e522ed4b2e3408683156a2b3c964c65907da1ef2963c23d0f2a31c2331c5430cc615ca962c3ed17ae1ef2961c03f007a1c9a960c977257f0e4c77552bd99ce35047a883d10386006295dc5430ae53f0e1888fc2a57301a456788a9156a167c7ce86d29c372b3c2cf865903b61b4229ace1b0926133429a8875112d4ade2c185d7092a133295ac7fd169307dc5a452b18372063c0fc515f8b5e185c3765143865a1ed289ec77b05e12b96178876a862f1cec18b845515ca259c4d38a8f150e2a544f2914713fe1f2486b823d047e457c6094ae5862e115464e875909de1cec572899f122e2a0c54589fb13c20e4c3c1878100de44144a88a292286297c958913d14f234842ff80691a1a4ace44984aea27b1ff42d7861d0cc2413c7318c351ee217440fa81f7064244f407452b18ce219f453c87fd255f19847b852ad8f921c8c5738c2d09162234257514384460e4c03a87810f06245c4af899f08aa13bc9558793228629e46908e09104e01a44118f9d0d0621cc4548819062a167c13e86d30c1a013a955c7c9255a1c8a572d08d15ca0d3c64e877725554ab625d867125514aae3c4899712ae27744fb87c9182643448afcfe50b0606dc02c8884a2871ff42d786170d2a0ed48c186ec9c131e4c7044ae5a11a32743c4877713ba2b8c5074317993a1cec313915f062e269c5478a87152a46d45209143228e302460991410762104c3bd8583185a1c5c3bc886710ea122c178853515c90c5e39d915f1b6232743ac8317133e257c48b8a83151628f44fd89e1236644145b884150f061e041f482230c96129c1a680d7031617445678613156a38ec52f43178e761d64846878918261f2425d8671255219c40a18316a553184c2f84143964216bc30e866104ce06e40c7806f03f214840a185d0a54f03ac09a52a58d361912951c10500854a863818722a53f17e428685f29a4f1a5494f4c5f8c06131462f8d26a53f17ec2f88df50be6207c6b786430c921994794529d93de0dfc5035293902622a494941ab836a06aa94dc60f0c06272453186950cc2497294cc3df065e0eea94bc82f1e5b1c14796529587260e744d84e4f847a393a0d5c1ab02694a4e27f85010ab61682948c15322d54a3e8339098a2ab455454d528da0a21912726c443087e110400b8e4ca51705ac20152898c824986252809a9e1f44f456c4e4d880a11042218e4c958749845614e4d9e7e2eec7268e771e1e3a42943c6ad0fa94a1652984c514c54a0e1e9830902e20062940d19313f549fe76381cb24e949f626a84a4a4f71914321816b0a7e01f28a2c173228a2b6293cc17100233c7c00883cca4ef2f5451f5275802e3932939cee5125949c600c801b002e422430188d2a4df0ad48c18efea4db0dd449851838cc6460a935c81f0bf13e8e00d8cdb1f452f8e2158be2a4d30fbc3de49818f9a1f2417d864b20a21ef436782c71301499e3ca882aa4cb20ac4368314a4c708641988239041949862a2809ca4bf151400d515f9b62457a92ec61924b707dc1335259969e312a92bc77f15a1457e8af87cb194e494c7f2899b12b6244c75c8a8ea4a7267c4af89171d722a52871ca8f13ca2a645208a1721c627fa926c2e30805490e6208a62a433234449888c1121222ec787c3871e1d482e00d81710c9131fe2f8861918fd473e51f83e913f9144e28982629aff35fc71551c59ad2482a8dfc18917b546ce54b89fb182a28f28d6c2e10611468637c8b62a33f43e453a4571949e182453c446988d215c28bbc047008617da8aec32720ce0b92289c3030a2501be2e4806ea2a718f48a2cf1f20a144de15883d2a25b43a487cc77714f141a635386ab00353dae8418a4a99630f2c17e847e97c70c8424148fd8eee28922b6d177153a29fc3f98a4287f3267c73a406f87f212840378642862f1ddc874428986520e8423e4267a0d21bba039c3af06dd) (ReplayFast.packedGroup 6 0x2a1c6048c131fca0bdc2c18c2d097e06dc417886710ea21845f68209048e106c3bf82f081d3050c64e813b0eae09ac39d862701d2259c4d38a8f152a294c8a38c0918263f9417b8583185a12fc0db882f10ce21d44308bed0412091c20d913c81d3050c074813a979727ec1ef8a2881d301bc3ab873b0c4e03a43bb87570e76267c4af89171516293c4fd87831e920ca451e918917953d2639d899f12be245c5458a4f145227ec3c08b71244e2f4419783df0f02245c4af899f0e761b049178bcb1cea1e7451e8ebb03020ddc1ca83bd138a10147a440e98ce2189c3bb899f12be245c5458a4f0f022dc40749051251a2b64321927b02d605c446a807d0ace14ec00c831f13f61e0c913922f922e257c4cf86c1179630d451e40e98eee0b1c4cf895f122e2a2c52789fb0f022dc40749227a1f21a0434192b681d327ec48b895f133e0c9403b82c70ce209ac31386c10cc22f2c56c8a3d07ee1ff460d80e9138a17441ca861114be1a3c34891a1098a20bc41587c7171a21845ed8d3b07e23154123515da45e207c2f84287813a153a0a1c287028619c415fcc4720a24a34321854300fa059454f82bf0edd2a7e6a091e48bd3479449a428782861d6c33882c7050e243c4cb8a87144a119c53a86c513ee2f4432b8e58850f0b1c03781430ce204ec3ab873b08ce0a1c5478a5314fa43bc33e86810d06311c4ff8e19125a02e48ae81130be617e440f85e90b862a7c06a515d945a0cbc30489a712ce247c50b91c315820dfc1ae8dbf0f2a2f9c3908ab9156a12a4567859d09f10a1e338814322ba0a1a8bbc6451dca01dc03d91e102e94576338814308ce0b1c39d864b0f7a1e0487a86810d06334c5e883e313f225dc47789372479334e47b8cd2a1eb288c5e889f499a727ac49f897f19a6289a233c07700f619845908ee5244e119c0ba42879dca01dc70c82870c8a05bc233d1e308cd0a1e04c82869c1308b415982e498370e9c0fb8486862f28745a38a30828719c409d8517062e2a1c70d89f71836192c56c86450c86050c45f4d3d8a862ba260dc07b056a2f543de8a3907aa45745fc822d117d0c5e338851702761d5c39d8c1b1c360ad418b8a8f13f234f43258ad90c8a190c460814382e215240a14d3d80f62f543de8a3b07aa45745fc822d11810c5e3388e1b1c3219c470d8325056a01ec16385171a7a05cc5fc864907ee0c5a69ec92b11a200dc44488ab125a1a04341878119a7348491e4c1b8ce219848bc4bcb8df20e3c5ea87811cea4b143e381b708261c8c5b185830d25146e20283d28a2f152c6a08f5124150c5e2a485b11795050e7a88018827704ec5428a991b2204ec4f18a850eb227f411183170286145c5158d3d23d5145e0a187590276278c54289fd04460c5c96041438eb204ec4f18a8513fa088c54c8a3f239e252460d8a2b0286146c56f86b91c121af40e581c90a2e334a704c7ff0a9216948ca877105b243d256fcadf228a37fe6c78c4712112b7e21e843b24ea152456f87708a37184c70486ab0d4e146a0a1c6610286486c34d851b9ea249d218bd2ab153201bc338814300ce43ac5158613062e38248bb90670a36339c6ff517793fa473c60d4e09a2ee4a7a6ffcdff12122d160b99145168a0f4c35582bb002d34f63e68d3d00b228aa69ec5af0cc6419c97787cc983728fc4c48a1492e301a456788a912e1132e3c984cb0e4525c655a859f1835146e215842d24e90c5e2d284d91a7907e621e843b24e904ee28d89dd1502255c4cb83170eb61d64543813b14ea27dc0338393144a34840fc87c925822e643e687951472105455a83e9182a20e444f86570f0a087c1888891069a25044b841f98a360c5c09d8067144a1d6495581f91c11386e8288efe9c13146c4ee89f707260c5c09d8067144a29d45438957132e243c51c92eb182a104c36386571daa4b2a6ffc54b24f9146e7048759062e4aac037813b1bfe277c547806713f2289c11183930f9a4b042028a3b0ffe3f241f4834d20b6035c2e8851b25bd37fe39d8759062e4aac704813b1c3637fc03389d125831f3420292f29bff1cec3ac83171c1204ec03392ab1c36115427792c10f9a101497692f3226627ac88b8393258e1be49618b130f021e0c96e8d21023e209c6ff8822a5e74aac97252ed94464b96833905aa5bb1e0c3c08b9925ba26d43068cc12571386e70d88eb126625cc4f289db13a636c43e489cd0f261e5475c8781082a1e0c95bcd2115a1386e37c84ef00ce36c43e487930f2a2c4c96092c31c3628dc4f68a41044634843c087832572209c411860d1bff21cc40c804f1bfd386e3e684050eb6105455a882b1072227c4528e1b14fa28b44ff91411cfa4b942b1833320b61e1c1ea806306222d644a080dc9c371e043c18acf1c360fb44fa87bd255b088c8cbc18b06993f2632590510f7a0ad467b413b80de1d642d7861d0cc2050c90d85d10d2a1a6c7e491e50eda14842a5864100aa04ec8cb4e098eb20c5c9558e090ce2050c95692b723d6289a95bd2ab03f14ab63ac8317255638245478671028629dc4ef8a3b07324ab4513922907b23cca956c759062e4aac7048a8f13be28ec3c183990ce2050c53b891312b6266c97584130f024b2a955c5430b5612dc33385729c131d6418b867102861cec70489e513b64aac0fc91eb13a10d5695b83550f69)) (q (ReplayFast.packedGroup 6 0x105450986d3147a0e846ad8599176202cc11a8253008a2e344b4925f20d22b5a1add1470f9104be09786b914560d6c0748a99150a29ec5468b991346258c48d87cd0f02242235cc35b025e03a409d87570f9a10146ff8173228a2d1478f86b920a23c3c03785db0392150c4d086251e050d6e09d812f01d20d6c51587cd1bce35d42028a3f245e28521adc13b025e2a3433180e9150a01bc4fe86611732268c4b187c90f9a1e542028f030dd228fc8aa8415104a22dc3608a990c4e1e045ea865b02f22b7c693807c825f03a409d87570e76189c097890f132e255c5408a4b150e0d6c53a860919821f345cc8de9080a1c7451291b91aea3ab46ea8a0f10920b54166883f14b640e466189f70f663a148f4483f874228946f289c113ee0e54576471d825e2a1c074873b02761d5c525835b14ea18243e6840515021f243ca8957132e243c4c08de9173209ac313806f13ee1c7452d9037207228e495c87b307d20e3c692471d9b1e2d147d888be86b7292c5408957132e243c360915d14b6180c2628cc3100e1f345cc8bc71ce21e540d992930f5e1ecc2db8825105e1c9c404884515c2080c7368123024e0d244fb412f9f9226e43ad80e902761d5c39d87c90f9a0bec1ad812f2236480c38e895b12262a3c5138a5d14ee379c7b086c50f0637a46258cef0b0a30fc5ba81250bc91c7688d92030f9a101439d883f0e3a46d241fcb990df24b0c58987cd0f0239044848a1f0f06330c0d98cd28e3b470c53184c519862e340758235002904be1ad8fc901d21f243e682fb080a26e409d87570e762a9c9018d6f08aa0ca438e895b12262a3c51391f314ee3d843628783074237a46258cef16ea3a640e7812f025a11f41ea917313f11c766b792030f9a10143ad873b0df22c4c9618b99107e27fc5168a7d23860cbc1d08de513920e545f390571baa167438e483f97321be49618b1324061f243e682fb080a09ac3c08e41121227ac3c1822b19a620fc2118f9d14061b4c1d08de5136a0e545dc4e419446489c4fa4d6fa4061f343ad826b0e76189c91491b50df22c4c9618b990f0239046c292270f06286c20a8cd2954f18248e38d6f1bce35d451b8a0d074e48f21adcfc901d21f3420289b902761d5c3308aa722ba40341ad91b5245e470a806c40523e648bc914435b8d821f34202875b04d61cec31386f916264b0c93d8b991c8248bc8069227143e280c2628cc306b62e32720c78117321f243e682fb1b0a489c3c190a71435361672089ea9a4f0c9436c4aa78f9a10143ab86030c1e349c50f8de71aea28cc9178aa69a4f349c34a8d8524ba33127e4d26701d204ec7e4806f188e1f342028d8f125a05cc8a28b451e3e0f3435c90511e1e40dc0e4901708053f2693389b901d204ec3ab826b0e761f243e6840505f649f49018fc900de480481b92b7122627e452e8a77249628ec3c18de9198208ac1a783e9071e10545678833229a21bc2c28bb51d4d4ade3e487cd080a3f249018d8f05f6189c37c8b1325862e643c092b70f064ae695c822b105610540d98cc314654ae651b90a7871e429a95bc405256e27c40b985db19863c7c2a180eb202e01f2900c7cd080a3f246c78b45240223047d8c54b1dca3ec483452018f9a10145a287c91f92480c6c782fb0e761be458992c317321e0495b878325824ae481bc32925ca150c81b85730ee20f1c3ce9200a5832d146c78c4712394ae6202826b0c4e185495c822b1056108c20a8a05126a31ac2f58ee4a57326fc51b8395214d4ade62388d0a4fb363c304911b168a311c4955267937203a409d806f0cc61cec933927d151d457633086950c22457293ec9ff134e259c48f86610d821f243e68b990f2a101478185fb0c22187c3748a63139229042628cc3072a10542ef9293018e20bc738812300622022933c66100de198c360826b0c4e1f243e6840505f63c0c2fd86110c3e1ba4933899b12b6244c4fc8a5d138628ec3c18395178a159473a90a71a2e1ecc5a752678f9a1cec3c08b1324f61e0c933527b815e02a44c584c50a01499e20286630d82189c82d83d50f7a39d40bc902500f926e6074813b0eae294c4dc89ef143a29344c3894711fe1d6c5cc9226937304ec3ab8a53149a03a44f789b914921e043c18d2111fe261c5ed8a49128e2e643e487cd0f2a10144158423082a281c51883a1257248f688d8de51add26e63ab8a53149a198c3c0806f0f0626e28eac42925c926e633086c113de294c4c3894711fe09ac3138b990f921f343ca84051e06187c4dc8395214e28c4374c3290ffa419c24186e923a9429e1f490a69e07174482d876f20ce3c0a917c3a106521d5c33187fd090a11fc0fa81ef03ee01f48e9805705c6169c148825312d1489e19783df0f022f443c187cd1d5a3754433818b03020d2c10e9212a14f2f1420a8e751e9302440c390a692131e0c96d46638b5a198a074c0e9150a2a646c880e9153219c409d92271e9241449468ee50c86150c03e816502d22a7c4844f49951a19c4163846714f628ac4d189631236461c32b8f48a44f27f454c89a312c6246c3388e1b064a2b7c28b814307ee28fc8aa8aab1d7106960d29214a31331c489ec2f70f953d2634086830d8a4b6c5ed92670f95050e15a8bf91c122422074c13b0eae09ac39d862702863274074899712ae2a048818a4b1506) (ReplayFast.packedGroup 6 0x28ec1c789f895bf101467b48d994ee17fc52e46db94fa18344e4463f857a085215fc38f136105be4da89b7168e2722074c16f0ce203a45448a910df22a6c4b5892313561cec3138a9d057e1d5c52a863f222a29fc30486db11b228bc6608a01065e1e0c3bb87b50456211c42e8adf14ca30346618e710b6e3a14566820923d12b7e50086270d4e1aac84b82e715ae0ddc8b28395086237944e54ad7865e0f7c5768347043a3bec0609213242e4a6246cca9b15122a4437c8a9d14aa445453f86090ce225ac49189ab11b229946069039198639c42db823501d61e0c1158acd048628641d0842906e5236654e86a70d56425c2158d79188e2d146c788d88db703a415f875714aa2a2454e8a910df22a6c31f911514fe18243c0826b02de19c449189ab14861b6c5178cc107b21e0c4118acf107621bc500921f065e2ed4553c7b5068e237e06080dc8db71cec0748a8902de19c415f875714aa18fc54d911514fe182454e8a910df2290c3ff896b124626ac500921f07d21e0c36d8a65181a40e47388c550b6e3eca36dc777152e1a9c3559097063e0aec3d48e970ee118fe07482bf153a05bc5448a9b0db628bc46f86970d36425c3ab8a5515221a5453284c50c0619c45e385e50f6603ac6078a0122ca0f7c31f83471396035c30f907a91bf03a436d8a2f153a2a4454d8a8902de19c415f875714aa1a5453286030d82248c4d5862714863bbc1ec87bd0f021e0c73a8bc703161ecc500921f068d21163c58ae08db703a40b786970d36425c54e8f511af10afe074816f0eb21b6c51782bf108a47aa36dc75909de03a44f38a9d02de19c45448a910df22a6c49189ab0e760afc46f9115140243fc111839325561e043c190670e2e311c36d8a651d1634344dccd2b19f91b6e35386ab0db5237e15f80e90eb205bc422c6970d3616bc8e69096857f1d6427780e913ce2a740b7867115122a4437c8a9b124626ac39d8a431dde0e640378783057e29fc23389cb0c4228041f48223069a035c28bcbc50c961742233c60d1872077432b86590da62b3c453859f0afa4b8a15fca9b1512279c5218399153a0afc30e85d101ae308c50042bf8d2e1a6c84b863b230636ac87f416f81d22a7428b8a2f08ce44545008bd11af2192c15f91770c8619142a4816f23c6425a233c0e90a2e28bc54e846715122a6c3308a010c7e2a9c4e5463f865e0f7c3308a910df225ac49189ab072a1ed4037878120ae382c5f38aed068e2f6c10e80d7159a17442da861114c9145e0748a9d08ce145c6bc8ad911be3b948338d3d11b1145e0748a9d08ce41446bc83f7056a145c31f83d088cf03a4544846707fa2a741ea8777152e145c4228eef1f1e2a7231fc63f02e6430c46c484595b223647c88a9e88cf03a454e8eef14862a2454d8923135621144dc8a2f07b21ddc6bc87810f0619140a9846714fe1b145ed8823159e217441d886f1402487c709832f068e2ed4734921288cf119c15f433b80120cec10283bb078210240ae49b981d2211454e8d7911bf2b6477288d9057a4af2422ca9d1dde290c32590ff168e28bc28b8845153e1b6c46c854911bd21160b8928d056a0f4236dca9f212e236415d8bf8860b0bf43d442dda04e05ac0a1c305079903a636d80e9222a3bbc0a1884522161a6c34b92750642198403786d90ba206743b782dd21bd211636d8a99150a21146c8498187ee419c8c18d30908b03a488a8eef1372050e0748eef222a1b6c3f08143108a1d6434d869724ea0c8460d89c70d2a298433189fd090e120c1d084051a762852422c69b0d2e49d433085af0c3a1bdc331c3211ff9050e07491150db62a647778a850fc24abc3ac8d910652198433181430c8a21140fa846700f92116194848709060e840e1917a8287211477281431dfd21168c1851702851b6e07487e30fc21cec88a8eef151e1b6c3ac8a53108a1a545318981152a451c62049818d361a5c718869514c619c4529929b06523ff44ff898113920e9c7638484930313144c08485219a101469d8a16908b21140748eef0fc644543f086db14a62a3c39d89b9152a451c8ae9242954f187c92d49b98cc62c84833819308ce1002422c0e91dde1f8c88a87e10db6294c94d875906522a3c60d89c9108a19c434a8a63098a26047fe848693030e846ce8a16908b03a43f18eef0fc2445454386db0eb2294c54786f90e7621148a38b6322ba298a422c7e30fc20ca460d89c9150e1b6c529929b151e1be433089a712ce247c39d915d14c613144228a2d13fe0e5419787b50b6a1c8c2658b8d0f861f0411a8c5d0bca285c07583a106e121161948ad9108a3bfa36dca8f0cc2269c4b3891f0e761d5c95785af0c3a279433886950dee298c0fb89c90c0e3cd403784bb0db607dc83548459c1249ca41fc01b0ec11c76833842b09051ba66758a8285e3219c43a82f117d90d6e1d080b31ab6488a09dc3d7071e1172097c7170ac61e1a074c12f22161cec09d875701d204bc1ad910d221e44ac13590831732419430184c5198603ac01d8781100e2c4c3c1927b16e2304c5c687cd1ce22b8411a84050366284c1b9801501222ad41bb8a3d10e62b3c65391b307d21ae60c38ba086b704bc074813b0eae49041ad912b0e7645741ad87c90f9a2e643c48795080a267c4af8917149e29e42b88783045620ac0d184231f3a)))) (q (q (ReplayFast.packedGroup 6 0x257c48b8a79149e284c52f84c50f0639c45e387270b6e472a053d14b18d63c7c1e683d319b6414420183030c8e01e4053801f0a9d14be297875701d2200c011873b1e8239346d88c9d19f625944b0ca8113ba296c4fb8a0f065a25824b2cdb10eee2a3c4ff8a63142e279419689649c9b2a544fd8da7947a0fa48d14cfb968242a472645718e4e0d643da452f81d21cec4018f411b4e2b643fb8023193a19143218171103e33ec2978e41121e265c4ab8a8114962a1c51c8a7514b627dc5078b631f5632bc690878d0f1620ac32b877f17b514be3ac826b0fee32743df873b15062a2c54a89fb133e245c51e8a790ae2293c1f4838f0f021e0c2978a5f0cb246842628bdb159e1c9c463886f05f22e843cd8fb9207933ee67d85f11e823d8a6d3c64b0f3e03a43fb8803004641441638da70a5d39a65208a7d142e298c6b789c89af335e452f4e418eee247c4d38a8f1482294c50b89ff14c64684262832d1f561e2c3938c5d8f6a16d42db8ab88a5f1fdc64e8f410fbe2a942028441088639042978a871472206e5ea89f68a5f1ddc48f8967134e2a3c5208a7d14a638c450b89ff14c6131440d8575065a3eac70f824518ba20ac25485b5093a14bc5ed4e41952a27ec5ea8a3c9b4f414432580e915b62d047a0840508823e8c2ba82c70eb22a947208da70eee28e453a8caf13ed369e0748a41142e27fc196835f1c3e03ac11a8cfb0be617e46d386490c2a05cc90a822d008d39065418a8b152a27ec4cf895f122e28f453c8a13172e1e0470f82451309305e1118be0926b46a400d8c16900703a440189351a7b1a643ea4935926a2a1c5208a2d1a7a1d5c91a89e49a7b008c64e89350e7629f407488032322298c54a8a2d14822a3c4d38967123e294c2628b630e4e1e2c3c689ff16cb0cbc1c783d71bae1ed462a8f00926b24d433880e9100646440118b64926b03a4011917d0c9634f2401c0e9126a1aa433880230fee32747208a9514fa298c2ff8a2d14822a1c4d38967123e27fc197838f07ae2f843bd87b5068e08742da85b71cde200a720c0e9126a1aa433880230fee2d968be8c9d0e762d943ab8db11c82243c4cb895713ba28e45128a7514b62a844fb8e0507ae2f846908657065e0d1c10c8bdb0f6a39946014e41a20a44748bf87770e2a32444fd4b65a2fa446c2b29203210a2d944878957150228e45128a7514b627dc541838f1bae3484490877f159e1e2c3c68ab496cb1ddc3c18a8b13f6257c48b8a3d145229e452f8bc717c208ac7388b649af328f453c89c5142635be0ee80129a8706ac0258312926b03a43cf8023126a19140a98d3d148228b44ff8fb51d6d34f632281530fbe10148d38ff099f74a7c935493587fa192c8be8a41145a27fc1eb8be1065e085c82882e5053a3ed41dd492b83ea1bca2f4c3a709090ee66c7809a8047008c6b780e900461fe46988a9f21ba0ee46238ac50faa1a642f48757118222ee45d8e3091831fe47a348bb802e40d47488e77117e1d861ef8e128bd303a43fc87591af2350a1dcc0e90ff243746988a9f0cc219a48e98d790eae16944a68d31117a1f6c2028437016234f2011c0e9077246443b088bb0eae23046238ac50faa19c435786991e762a7c88d88d30bd222ac468892b006e22fc4448023125a0e3c1f48033068a0d1c82b87811ce208747378e651591230633090510cce35e419287a88ec303a41dc88c1129a311c3578a9f0d321ab433890dd232201bc3b0875723ba2a7c11783fd188e026c49a8eff21bd24d61fe919d0fad1d863ac911b0b621ea418f8e3124061d82460c0e90faa0ee603780e90fee1e7446083fd1c821d641dc86710d5a1abc35487d3153e446c9018935188e4aec0a087611c61050604d8cfb00fa05a407285d1034218940a080d499f71e7c74c82af249d1d863b08017206a2ddc7488bbb2112234c01b88bf11120e3c5768e71178e1e0c1158b65843a16dc56649358d5e1ab432590510c7636ac78743b991821e7403780e907723b945628645257639a21dcc8c11c8203a43fb875904d60ff4313864b20a20b1c70c8f031f223ec45208a2d13fe29f41eb838f065e2f846238217126a3eb405c829d0fbe068c202844708ba117c1dc8a1719f6076c0ae8b6506253ec607487f71182192c9184f919a823c3e00b801b12693c0e828864b118203a43fb83fd1d32085c3ef8445154a48c45208a2d17be27fa720c0e911820ff43fb806f0eae390435686af153e08bc4a68c4723ba4aac04d8e9900fa3bfe0b480e50ba2068431081fe9d330abc7d64e41a55623040748e411dca2b143228e69a3c22a7c8fb4e4181d21f7c82880e911820ff43ab8e19045e3eb4157864b0fee02c449a8d41002e111c9188ebe918303a43fb873b11761d5c61986710d5a1abc3548a9f2236480c9708f3b188e234c2f488d11256230401b88bf1112008c49684c520720e3c1f480330f061be473887270b6e0d141018fb29867409470d48bb81d236c481290511dfe3cec6238ac50d5e17a454f88d1117e22ec49683e9186535e63ea86ad0b6135be47880e8986700cc6194d3d802e486249ac935125934c621c86af0fb524d64598b4712690c5e18b8a529a4f041c0214cfd834e078267bc9f50c1a26c2669c9eb072a26d2611c303042609a2606c8dd0ee12ee617182e105212d165708c8a9627) (q (ReplayFast.packedGroup 6 0x20328d8c3250f49468642588691d0a484a69fc6230b5e34fa755c7e51d552ed63f98bb490431e444104c5f8e86317a8cec7f525a545ee029917a9f1711147c550818c1e4202633c74f18cd41d63609074a167072c859519b8fae2dfc3ea86b31d8e26a2870c35f01f603e487040a58e8202925b2c03d16c93aae6e28eaa92e337144b850738fce41ca7a9cdc51ea524263f28908a2ff1fb49654bb5871a2ed2410c7e510413b0e3078ec2a14f104485344098fea10224aec74512b945ee31091ec9e671fbc79940598f7e01624c0c7fd130145de056926498ff138c63f4cb1885632c2859c09f21653ff63708ffc9b331ac46cc5047847e411a5b8c73d16e1198e3708662a2e71d04963515d8b9648e2868c70121a1427e84f814a92fb1f944be50418d5241028a6c43f16ad414e3a89052924b097c4924e998d4a3a62897c70524c5433619791e89a03184468040b181623b92816c1cb233540761d090cc9bf718646fd49018bfa24025dbc61b176d37c630a901c86af0e4c1ab4c1d84be30726bfc3b11afd2416051902c894312844824dc7874e37c2204c4091b8d44ae05580ad08c5075633f81d50d9d19ee264849d0bbe19ec29c47cf88261e543e7511d8f1a09145a551138cfa33aa886c5b717c20f5c19787f5071e384c82b821d180620dc436911301b9441605e9212a1fb286c5e289eaa1cf16442934c038b6e300a86ecf030fbd2bae50b89e522822baa861c407066a0e0c56a50a786f23ae2716ca411c5a27fa846c74713b942162028d3aa107005c45f4e5b9cb628b24a4c949148141ae1838268a0d347e4544452f802e14ba832d237144d40fe1078044a07b17cc2f8881f1f2140de6538a00a067440c5445027a3822a2a80bc7f51475403653187ef14b13fc650b87ef14193f260748c9900453ee651687ef14453ece53b87ef151d3ec61bd89fc9f23190c81f86489ecb1c0c4044f63886e10e493a4f3b94be2b544e24d6f9446286c5018a1f1ade26d2781c0a1225d3c067488b7717c240d277fc9f70df227e2759cb77080e3cfa74cc7fb164d39de0f986ee990b034c64286490ad61912720d1e5241e026a6ffc335206534f60de81c7029d34c60e187de99f72ec450b4b45886e10e47184ad78a864782550c4450fbd26e622191450131200e2b58648814f3a441ef90348047008c07480a7100632847a8910a92cb32842208dff22a63cea401c0e90fbe03a401180a70882110c93a8a99150a35046c840a7814e200c67080e89007008c05380e9087210dc93a87f9250d05062db867f1571029e0748f6500462a645428777004603a454980a70faa05043eb435387b23aca0a0c02301d21ab493f40a781d2008c5498a8514562a6451f83d9168e192c62380a706a61abc3e98ca1153e05044f1894913f905063ce806f25761d5c1fe814086a719140a98fb522d5029e3548b410c8a1014948402381d2029c3fc9191004632744b28353150234f452d8997121e1fe439d8a75154226e4512842f15ae292c3ab89dd0fb619c4401826d141d200e8688387047e200a56bc997121e1fe462084c50f161c9c3ed8ccb0ce22d1450749b98e762b5c525875713ba26e44aec387047e0cd44ae4ae1880a1f6a56bc997121e3104262878b0e4e119c4dccccb141d119e19a87b50b6a16dc5708ab90cfe330a1a9c0e9014e0d4c34c8f6d01d10d4e05380e906a610bc4b287f90eee1f6c35686af08cd0d4e01180e9014e1fe41a9875909de25948c88c9d0e7626e45168a630ef627944d3891f21ce27fc8a08393065e41643bc87b5111e16d4257435381d2029c3fc835315ad2d166618e7115c12b5e01180e9014e1fe439d91910eae446c4b08965193a26e448f8a8f145a294c4ff8a6318821314197878b0e4e1ed469885b515ae19c43568cc31c6203ac5708c0f142d2b5e48f88bd0fb6285c2028b4493731ddc4b2c0e9014e1fe469e802301d2029c3fc8a952322297c5418c9d0f7e1cec53c85ff12ca1d642778a8b13c21e0c48b899f13f644141c982231a5601d43c08acf00d2232444984af091e122c57e879b0e45259607480a70ff2008c64e8a830e76464452f8a79152a2a2c3ab8a4f098a46843c0872713f60d4c54a891712be267c5148d2105f213143df8627065e1e0c3da8acf1022209c5ed85b50b6e1f5442088c9109a21ac56686710f362b5c121808d072a3a9a4b0c99b24f6261a401c72712b22bdc2f08337067203ec641452f8032006c45f4467995238c2053c02301d2029c2338803195246c2233c0e90faa029e074852f0fa61aa435786ad0ce201bc3fb88030046327439d80a709de1d5c6d889b908ce25844b289b888cf36c427786a90ce233ec487899712ae2a044ee8a87147229d452d8aa113ee0fa46578cc10efe1df4325882308ce270431085d101ae04f41ab8347046a0ccc39384c9101133ee6d886a90ce21ddc48f89a7148229f44ff8a6322821dec2ff90fd0ef23434257889300d20f9c737834c937336c464e8a83152a27ec4cf891714f2278452f91050f06088c2ff8d0d0f0226e2053cc9d01d21cec3ac911b2406029c67d8e77211a39044878a4b14b6283c5b184c51ce2330c3c58ae10e4d390639d8e409cef247c5478a4114fa294c4ff8a63142e476449084c51f5639c42db878b1c9b2ae43934cfba40632745418a8b152a) (ReplayFast.packedGroup 6 0xab43cf82c50cce46443fc82e50d52028c27290dd212a0a1a172cb41133a1aa439c84e31f223232162c79f055a46443fc87e11682101416286a90c86191476581530386034417285d10ea634e430a88bb1d6e1eec5af8a231436353c4da479f855a1aa47cc8f4115b626a427285f90be2185424fcbf511c90b1635491bb1642340406984e509c6011c7c8912516810ab616282ad093e1f7c0588d4109ce1ce4397899d060e1d4c0e184470ede4a341598260893f0b143568da70eda152c2738ccd0e710b163cf864b093e0ab43ea87e10ff222ec24f82c50b860ab46558d948b8702842e14cab8fbe32ac222825720aa16443994d95893e1f7c16282ad0c92070c5c38cab978611223cfc2c5093e1f7c172c643257a1e7a13fc32308fa09fc172479f8c8a070c96e476794c629048618a16858b127c15687df0ea61f543fc879f1956192c33490510cce0b1c3b3849b126a1124143801d07fa0b1224dc0a10386111c7d086490042128c24d47678faa1fdc3fc87e10fbe10143a98aa10ece442c8be8a63152a2a1c51689e51482285c37d8399066a17641af4cab880a19140a9872d9a72469c75b449f8d321abc356872d20aa4c3c35786ad0e5a4154460869917860ab497f8d69003e4bf43978731236e191c24f825f0ba205d486d83a90c4a063c0a3472d8d321ab43578d950ce20ab4396864b20a20b1c9848767a2360b9c7d688c1062e45f4901891f12ce29f45318a410d9e1b340ea81db0b3a1d9a45dd17d1cb51cb63a986ad0d5e3654156872d19424c1445d472d8d5a1abc39684e70d323eb4156910b0ea62be439c8ca51b5e08d44ce83030fae1fe4655472d8d323eb4037872d22153eb63f08f47231d1cb634c801f0ea61ab43578d95055a1cb47a38ea30fae35ac1838739094646dc32385d102ea18940c791c48e5b1d4c35787f90f3e1f4c6d8872d15f21ce46528235060632ae655917d217a1eec1ae91a30eee2fc2396c01f09461cb4323830902ea01dc1614eb7945a3adc52042ad855a0ee46d38d410fbe110c4d44da78d5a1abc4d4479da26a13866d38fbc885f1ef450b8a8713fe450447c42ad855a3e6427087df08861f543fb842f0f3a19a40fe84051e821d4c6b485c11a720ea47f592e11b4e459c50b4abb9576006a3cec6430c8a2b640b583c50792497c4d485910a761ce403e903f1f590ab627086ad0d5e36543ce90510c760ab489c8d358882454a156d02d260a0ab418d830900de1cb4252479d8d5e1ab46ca879d227232a404d87f902e6176c0a18d4d0a9d1e76270902d260a1f5c3cf879d1a6a190425191fb07a534d603784a50c8e15cc396816b1a6a01f2969cc03045548de660923689c34c1c7cc8f410faa1f7c3fb87f90886415427092d320aa1014334905103fa4c4c00e811d0e62173469c823504a247149708da7142e387c5204da78eee369a989c09d02e619242c585910e660984985c3250f4d4c1e35686af0d324c1c82a87f90fa64bac17f83cb1a9a4c2a8f7ca87226a47ba988c7490e962752987d0510cce4c3618d930b8b621e9a984d3052271357e6af8a029f233e442a78fa100f23ca297fc6ad25fd4c1e6549054937307744e045c38fbe070c7d092fd0c9113de2ad84f7095d046e00f81731372046c56c85c301a90b16162913e850f3d5c92f8c59050d48d64f28a87246a28b2982c6ad0d5e006a981caf71a4248de6018bda9687005c00d804091a30ee491b88d11d2205cc5a1530197b608746014eb39d6640d2717cf03089226747174191803206425a1c6ad16854bfe273872ea5fb128c3974d95804200642738d94a5f7026c97cc4d70e5d1386270872ea5ef0cac3d352f5813e48ba979cbb300314bbe5208411142d4bb62ca872ea45f48bc1e942ff85fe1cc2975c3030e614b8e4fb92e194b6283c69d89c0a5bf05c47d0480382e6200c56c4d4d80f2353262cc5911831200e4018c58a5bb26743984abb89c22aea96dc01b003249ca969d2bd0c854b2e05180a124be190a963c9f7065a283a960c04723f94af62c8872ea57705c40e38010a517419c240516fa2de38c2941c5910a3d423694183cb07a60b849454ba7974e423452552b9853a0c22904ca5b14962a04507920913b942368468a80a56f0bfc3d252a786560b6417083caa35746ac03e52a185fa1dba18cc3190e394a6e7ce845ea52310bc3ec527f922e257c4cf8ad0a4fb243c4ab899715a149ce02380430bf149ae71b9298a4cf0c7c932c2530531050e0a183d0a4c728dc5948a0ca4bb045466d525b846247a2927c9c50eee2702920c5f10be6490426c924ea3bf0d7c38591dea49f2fd47d0c6491f421912925d2a70bf1456e35386ab22b53c1e21d8f06a4870de41c089cca48317c42f984a317ea192291ec5f1103e190a8abc01922ad48e619c8808a4170ee400c9125241548de35789b8990325a466d8c811e7d48be78f82c0a45313249505227881a320a90ac1d90d9d420e221920a9f5f420c905852f07730ee40b98faea41705c4924920aa107110489284430036420a905c09f0d5e26e42a5920a87730aec56583b8a41f2a2c7a88bbaa4031e0c41151f983fa066416e51f78a960af404c51f38ff24a1c8f6cf630fad47a614d829705fe09a28f0c3210f4947762d787a2a3973d1c81a48d3802e006c00c88d2a3670de44c48347043a))) (q (q (ReplayFast.packedGroup 6 0x37c44694c41a236008c6208d9512c213ac4a2875b0c4e317454f8df1107e40d400b90891d2214bc78086c51bd2222401b8bc70f064c026f8c76d0ede3a5c17e87a698bb247c4b38a7d1482298c8ec8a2d150e27fc6618e710f6616dc5f0838f07ae089410e8347101239bc8d04c4193f2289c1628bbb1502384c4ef876d1d2e41f2101c3b9241620fc00b88d3177642245bb8e911c6200cc4558889006e1d0c262838f07d20d145e387af0e4e0b5410192d285cb1d0c2628cc31ce22f1c27c8807018e03ec3d7857d1c9906961728c99034920d630f8834834b0b947d481a4896b103c55c41a5834a442a1e2c4bb09ea492a0d2c4b505ca0a1c0d287dd0ff21f6494384391f4506961e284b505ca0a1c0d285c1207906961e2864b18ba0692414c7771be228e20d2c2e5078a414425a8f41152a2a1c52089ff071e294c1438a8f0e861c044d3891f0ba60b1c3138a17065a069410b83491fba41643da80c11051069650b828713fe29045a0840521c6387c6458325046a03ac0d24b658b321e9a25ac3c5096a0a1c1728fc920a2192c5b28bf98ff22e9e19387a496cb48c4547891f134e29f45318a53152a29044ff8a2d0e021d0c2628c410e4e1e345d344b585ca0f2425a4a4f82e6200c324858b0f4e0b641708bf8896b0f143258b65087e0a1c25a8a4f18bb37c49224a4f993a2a3c48f89a714c6294c54a8a41142e27fc543878b1f5613141968c5d196912d625a914f149e1ef43bb9134949f297c5278e61150537c63de8bc51f7a44d225aca8f14c6294c54a8d9518810f1617282870c86191440f84b500460f1491e85f90c2a070466d8bf50b16332c5a08f41080a19140a98d390f4e0c2c75b917d16be334c6d343c5878a1fe417287d49b4f2d7c3dd845d143532ae75b89fe8e5b290450b89ff145a101c75b43c5878a0b94322815316ca10143964ac3994a3afc45d87bb1b3d0f1617283c507931fe494843c585ca190c25a864502e2497c0b58ad9050e3d045b28405078a0f240c8853b158601f465583252261365639e8743149532ae5528c9d2412438c3bb928096cb0b943ef44b5850e008c172864301463a5c81087de85cb1ab4357869905ca199c2d884b5231e469468044b58d321ab417286670b62414414386af004612d46559274896b0a1c01186990d5a0b9433385b120a212d43fc87ac896b0a1c01186990d5a0b9433385b120a20b1c32586a9223632ac34c86af0d5a1aa433893051776422400b88d3003220fc7188b770e86131446a8889006e22ac403822b0f161e340ea882a85cb1a6435786ad05ca340434c8fad05c9119e3f08f4685cb442c143802305ca1aa434c911b0d5e1ab433884b5108a4c145dd9089002e234c00c9035107e13143a188d5111222ac38088070e4e1e2c2338ccb1e7d12d617286a90d321abc3568671050e2d9417384b496cb446c6d384a7218e054c64e8d951be200a47168a8b133e297c5278a2914f22a0c4fd8a3d0e7a131465a880716ca15f427c4e2d8eee2a0452d8a4b13ee28942628743100e1d7c8664da7993a446c6ca8da7069e37c401480d70ba2189408f8e2d12be297c5148a79150627ec51e910d1b8538b601487771502265c52d8a4b14ea28e44fb8a25226a330c1c780bb081203f43bf8833045537c67168777145227ec6f88a3c9c5b28e44fb8a251be30cbc1c784bc9b4f327488d8ca5154a1ed49188b19240615943dd8d9f01ae062c06085d10c4a047c06e883d10221e0c3bf8a829b3f2a948f783471f79365664e8a8f123e269c53e8a6314a62a545438a2d13fe29043a184c5196a201c5d3c78b16c90b9634c86af0d5a0b945d38d0191ca32825d3c2e50fc232a2472d205107d0b96172910a908b1fe48f044b5a60a45ba172c8f105ca384486385db02d60a1c01186a90d321abc3568845069e10fc8a58c81174e12d42d88cab00f912d625384b51a9a1e7c9284845850e008c354869922361abc35686712406211447285b100fa12e4655930491cb12d46a6879f1b3d0b9634c86a9050e008c35684eb0d5e0b941a78c8111ca16c46668cab86361e9a472c07b1a9a2392172c6990d520a1c011911b0d5a13ac35786712406211417285d10c4a32ac2d88ccd00ee1e9c797831b064a336c8e24ccd8d5a01f40b587a70f46191c3e9854f07a60bf49824cab8d5e1ab403d8d4d0f3e2394982901891cb1ab4357879f0882050c0b98caa85cb0a1c35486ad0d5e1a6401188e50b62333403e82e50f4e0c941d44ccd8d5a05ac0ce864702864c142a742e58b6219c488d9203108a01f4172930b1ad1239614386710d521a6488d9203108a008c35684eb0d5e01e403d8d4d0f3e239417283ab01c632ac8168d9e99570f341e5864124c20b02472c0571686038c9448142908b3274547891f14c6294c54a8a87142e13143a18cc316c639c44228b8c85cb239403e88e50b624c2c17248e580f635343cf925b05c91e7e00c82b7224a0f2a172cc9d09c24822162c9f907be2a3a156c481243a1212143c2ad050e466c3fc8d410fee1aa43ef82c5016210143f082e50c96414433385b10ede386476382d924e626a43d38447037a1d4c1d48df10b8705bc918849b94fa38b451642e59a821f7c05886430c8a150c0e18e4113510b163548f991a822b6c4d44287855a1aa45a08287013e170c3a9849a850f) (ReplayFast.packedGroup 6 0x442c6ff831b0c9622ec19d850b1ae22e3a19dc64b11760b9c33884ef09fa33cc1d58383046a0cec287d17d080a458a285c3a500a6499a27ec6211e5e35ac2e6825ba2f60ea40a5422f9a6a069646080b104b606941178265221508be1fe86a9016211141178d71093f2e3c039422f8c4217448db80e7027a09640228253045e14fc289807c84cb008c35482e70ce202c42778627194a2a941328cf307560a1c00980d70ba20e0c11a849f1d7e417c45d91111e4a1c5427e449f863e0a6419d851d0fa62ef21c1cc9d194a1ed400980c124060a1c5528b19180a45f48a78f250e7a4b0c65a87250aca161482b818b1cea20444b8897886770a4c46e830884cb18842e880d7236e127c29280531585096e57a875104b64bea0d2d10b01621ab4357850b0ba20cec01186a90c4235c42fd84410ce206940a18f1f07a60f546a682b711ba0c0c66683750b3214741d591e923460e0c53a89c117ca28e20d2c6a90162142c2e886211ae2110435786ad034a452c03941a582d602c435686af0a16174419d8c9d0d52188422082e7034a026c3cf82b707aa100c84682c7046a0934602905f1b3e453c21791a30e4a062c3c587770efa366c93e89f714b63eac51c41a5816218841d586410046110401084a50a12143c6dd82650ae605ac0d24dbba616496a19dc33b1b16128c6ff450b8a1636dc6dd81428a171104073850b1e42050a285c0e70b8e035c35786ad0d5202c43208dff0046442c285809b1b021e7c29283d5249a014c91f8d9fa34639341c1c77722820e0a285d10b0c82008425284bb193a1aa422086af0d5a142c8a5813d20be08d4286450b89761aa432080e70b8e1abc8fc84410162367c13283a91fd6142c2b981a5834a01f41e391ac9c9b4b1c8f74e2d92ee3bac4b94d9f993a008c35480e70b8e035c22086af0d5a02c418f80531e4e16ac0d283d5249a0a5411a850d1c5a2a1c9638d9e9c5b1cf4813450d8e4e14326ffc2dd15ea096c04d4df180a63c9a6afcca506c2357c50b4dd780de4bac3b74d6f950e39f44f24d51a4224a326a5cc91050e362411189cf135e430c4e94287850e27da3b3c767145932665438b91151d31066a09083002d301653189c913fe285c1ca91bc97e32aac55289fc971f11148524ad79366406c4d84013994a2a940098d6f1e1639a24a2c5c7067603546c38af904be0b92009c9f5136227a44f8801313d924a66db85d0908b16442518fa08d970e9c6a5411b8162184c310801d02350e0e4ff88f9142d004e0ee8383002515766a88a168a1b2a048e0920e893f128c6c04467952a1bec54344098d9a29f219dc09b23fa096c172c50d0e610b7626b84a4850f283c5f892e0834b0b748d5412381c618842e840b18246069464c80b0834b048c7d440b1816206940918a9905ca0a1c162864b230d0a1e05881a502460a1c7e4833b20a2199c6a0930d24e90cee05881a502460a1c7e48ac51be249d2058c1231932048c7d480b0862f294c5318b8f150d02c61728287004606940918317168202c420484e90676071c5884409958a152482890410b1a317219dc1a502462d040588287207a18542748fa31622111424f431782460c5c3ef42c59dca0b1218bc1a5050e008c17283170142048c20280b1087206f40e18447038e1914946833b0c9638646b492190752170c0718146862f06946a081a502460c5c17287df0faa10140588d390ff23b1c00b8019206a2ddc0198352862f446c1438a8f14a6298c262831702460a1c5478a530e86008c5438b8d1a6208d405081a502460a1c5478649251a0cec2a58e1913ca026411f90a3142d0cee324928d1d2e4c2a18bc1a502460a1c54782e5145a29f40118a8714a613143a18b8d046a0c5c6a08e30862f294c3a18967134e247c4ff87dd14822f8410b9141063e0a54149804900ae0e946028c3f1bfe285a172c1a5024630ca162c64315ae1912091c6ad0d5e1a641628d01058a119c09142c582460a1c1628ca100462112162c1230d520a1c35786ad00461fe466588450f4a3cfc4698bbb21120ca43a184c525ce08fc5c6852e8407485c1e041238d32463c0d286ad0d320a1c0918ca1004637c2091c945094e06943568699050e008c354911b0d5e19c41018c47058a048c172883f206a005c469801921122ddc74880a71156222401b8743098a330c1c7832f068e02ec6608f0f17c213e47388de905aa1b2c72a892885cb1d6c31382e705ca23fc4c38a31148a29244f78a1d071e0f5c197840919820c5c5f083470cae0b547328827102221ac4268efb02ba4332172c6270e86258419d88fb146613146618bc705ca03ac3d78a050e4e11145bc433b8e862584173833b1bd21574481894b143e27c43628be1071e0b546eb8acf156a166c26184f88abb1d0c26284f90b3248c43d3907d0f761b2c1858db108c50cee4b0890b14b2288c4fa90f51d1e2f841c7855d1d760b5473a4123923e269c4b38a7d14a629045318e31145a27fc1728743098a330c173838f07ae0cbc1a38409017613e427f859b0246324a162c6271226256c4cd8a3b149a297453b89f9151e289c1628bbb19822a7c04d8be11ce237a405c82d517b6211c19d8acc84071a6435786ad0d5219c41dc9305040525160d286ad0d320a1c354911b09d61abc33889450406310262ec77105b21e9a620c0231882)) (q (ReplayFast.packedGroup 6 0x6481a8b7700661f5c2028352832b05d435786ad019e1f4c00993051d2225a400b8cdb1c62006481a8b7700660d4c1ba8eb2802702c406792ab23ea1abc067819503fe05d41fe86a902d2046419d8ca5055633cc1fe801301ae15ec0d0416982d23aba0cac0b10c4217440738191a3c6437a0bac6af0d5a1aa433880b10046033c4b283b924163104982883f16ee2d0c6aa80470a4614942cc862117ca232a0b7c6af0d5a3402069ca750fde2a1a068c13512dd033e06787e10faa033c35786ad231e1f848f987d7086e2392067c0cf0162008c06880d302de1724321416f8ff2215c08dc5a50f45045e029890c81a7034c06781170c96046c28787de8237034408b85bf0cd2192c069915d016212cc06787df032a07f408d826506cd046e7818f9102e9045e06880d3016212cc06780230c86191442b859102a6028c2d290a9022e26b40b787df080a32ac08d819100ee05a43d3809d06160cac127837106ee369c2824191896e01f42e2831b0a4d05be05880cf01a2190c42b90a90c8a054c0698214822f02c406780d10c86215c2d280a3014219140a9859101a6129c01186210a4e014c59e87df2216417c2028d39223232aa069c0b101a2129c06780231e82034c325866920a2172c161816f02ea096c67987df080a11040c88117040227f20c8cb3d016105be7a080b102de110466d90a9149e04720b7cf41228a2d0408e40d3819e3d0405880d1094e008c321864510ae164495e817102d6169485490db01a633cc3ef8405022e27f453089c7142a2aac7354117993a2a949719169229e1cf46cd87770e2e27ec6bc83411e75034e31081750a4e035c02990f32216417c8888e4c81a3033c7b680cf0fbe045c068864b01a6143a08dc16f22fa126a069c0b10c42034433386690c96045c06980cf0046046c0c88935088e1f7a0c8c5a504ca14a208dc0b101a2192c08b80d3019e008c08d88bb034a06440e1828f908a19220c8c0cf0fbd046e22487de81a3046c06786450162008c08b864301a236dc2e88613135a034c3ef844724be06441c191a8832301e403b854f0b4a16443d38523051e0cac1428370823702c40678645022e03446db85d10c26054c10a40d18c42174469880d0822f033c1e480b10046033c1d48f41022e064406982c30755045e058811b022d0eae828864b0046455c2d2930b00aa148c26d84d3008e0ac4885842f07aa1e741e5840521c50ea60588023019e034c322816b02e22b64321819122ae0e0e2d2853b0b2201f4291831ba6160152100d2771531064606780b10046188408b82c30321045e4018173022e19220c8c0cf0162008c069862103223d0433482008587110c3ef42018c4207f48ab85a50a52014c10090a90752035c08e814a8403442c72684e115d627fa0c8c6430c8a2b640b8925f022e00642a78047168616ac6b641178b4a4a0a069c0cf0162028c04f87dd01a6192c33481911542045c00f8c851f4203440ba820104b702c4309924082eb07f4310825a822f02c401180d3013e033c0c88f570cd205d44228aa10c961f7445d81a5022e2c44100c16f22fa1d9a0d2c621076506460678f9881a7033c3ee809f0162008c32287df080a0c0469c84450882414c06885d10c42184c8b183ab01a638bc28e87a681a72aac45d91930f761ddc6a58a24819f034c2e480ce8247014c14a40d38d5a1abc0c8801711821ab43578191002e02c406790c702d2080406981531c2246dc3548f2f02460cec10a40238ea2008a091c4b700fa0c6c48685190a2a1e9a067c6ad0d5e064400b88c10d5a1abc0c88017019e007c69a863d0c961aa433880b10b82173406a812319e6361c16180231b02147c2cc81a48587097c57a41238322033c2e0801d0d5a1abc00b801f1a6a414432586a90162048c0118d810a4a099602988ba82470ff418d875125d63da489f40cf8d5a1abc0c8801711821ab40c886af002e08040588123003e00743548265088a0cec4d680cf0c8e17442a7894500f616ac0118d810586148c8b880548677111424f42658d5a06443578017040202c409186a9194a0994155c9fd1456298451f8a15138e2aac60042658d521ab40c886af002e0804058812319e609943a88d8b05fe004c06b85d10a121e9a100c01f016205cc2ed8441079a153c2d591a51a9906968be840883231abc35691750162064425986a901360694325866920a218f42e5831b055608041c188c11e5e0cec1d588bb06361d5c126822d05250e0e22091368403111412c8308834b23040c890c702a602c4259809b0d5206946b88201042a0a1e2229206842b3294396917d050e1ddc6cd87bb1b41080686386a90402129c35786ad08821e7c0b582b707aa4934201908d224e0b1c11a8259049a43cc6c990f31ace327482f8d9f234614340148777007e43ec4148e2d14ea27dc52d92c70aca4c0a0d2c191218e054c05884b30136129c35481a522ba01bc6be8bb300ee063c19d850b04b208cc10a829d2216417c87d8383222227dc8668a24870743c4543433b8c4235ac117c14b121a014c1d441a58162188435786ad0d5211043cf816b056e100c797908d00de0c6c12c824d0f4e0ea428a8fea83231abc35681a5260a06420d2c0b1034a414431d831b1bfe008c11787f90f4908be05881a50c7637fc01186a920a219a43578627045e) (ReplayFast.packedGroup 6 0xbec9118f3f065a3e0c204892d0cee193c690847b9c4231343674409a4ea006400d801708122112012c0251776051619487f91a5900960a288e311a6336c4b480251e7e004c4c88737107e49d400c801b002e011c5508cdb0c421b2a0a2c8e311a6336c4b480251e7e1cdc93a801b0032005c0208a4f11960e9c748803306fe26b406b81450692247410b850f052211ac23d87da935b238c4d688d2949f3cfc0098991107e49d400c801b002e011c66d8a4e9543232c527c40915e242224d6ccdb0e6e07c48bd49a19aa624b2471c01313221cdc41f890121120cec338832911c525e60e98f5291c71fe40098991107e49d44688e3111ca193c6f686cc8e6f1cdc84486110e6e238c84449658b5e1d5c29347379d221cdc3a98bbb0036006400b88bf0df2259484b8013132216cc01987b48e6f0ca44b29097002626442d98cdb12d2009479f87fb24ea006400d8017008e010414c83a7119603d466788d318b61cdc5dd4965a4ea234400d8019002e01044b4894d11a625945dd8743098a0ca44bc829907420e9c7488f3f119603d46458cd10f8e17924bcc94d11a625945dd88d109fa35144c849658032006c00b804712d225124a6c3291eb925163a98732926b0d841b18339066e489a486c43506e5238e00d801922b1235607381f3029116a62d48d6c91a349d42fd80190036005c0238cdb11aa17d446848d591aa49d42fd801b0032005c471891d1aa9238e2fd80190036005c023804111c6148448e92708a4316bc29048e38bf6006400d801711c6232c303891d2111238e5dd84a70036006400b8e9111c649c43ab88bf187a4b9a471c0190036005c0238cdb1671235693a80190036005c0238cdb11aa234c938860f11c32ce446548d5a4ea17ec00c801b002e011c0208cdb0a4e16bc5788d5491a3006400d8017008e01049388d550b5e1d4429348bb8036006400b87cd170619c4422d273211120a66f48cc1045633bc761882a8c7715b431d46ad8f4a1ab43d141078216041c9798042900717bc397479f8f660e541a3479d97b63c6c206832d066e0d8c11d91fe8ecf0cb43da8c8b06ba16ec2dc8f0c8e5b163c96546bd8026282c6658a348d6f263c00989aa8d5f19dc3e446ad8b6201ec19546a9a1fe004c2e5469980ee19ba33fc2a1077519ee397902f0ed9190651b8a0d137e430c511463b948218ec50b463d94b2298c3278a568c772a748778b288bd32ca450445db9c5635fc8eb45cb94d229c43bb8a6c8b93282c2088a348b870bfc3d545bf8d3e1bb205ac253016915ee78f8ed9079914fe97582aa8a4703d43008fd08a3b12fc2618ab68a33194490a45159bea0dc41b786a10d3a2672289cacd07ce2f6a284cdcb105d138650f8a0313d6341c4da42e38392143a13fc053074e138419490c91b8e25a40f5851305b60b8c13f8d3d1b161424985451380a60ca41d390c91b8e09441184265874e014c13282988a1f1adc00986bc8a1b07c469b44fd802603a227dc31d24c9138612a831d053112d600f811c893f0e5419988e0893717cc085833a885f1fcc1f48455161e48cc0098a20881316cc75443b9880a07dc2f441a98352069c1af43b39ab21e921d5c15d24250ea63be877f10450e0e00d8017003223521b3c3291b8d0d6625184e686a7042c7af433b802e4b6a18dc15d040a0f02161c4391ecd0aae109826084cb371c107826884b728241bf89f082bf208c5ed880902be03e476041bd947a1c040de415f90562b3407c815e845f178c1ac8726842b19fc7b742018ede2a4a0ffc03b192506f650d8dc313d905d66ca8a4d02df1d2454041698b6e1ecc1c284b521c1033e18592b881631d5427d40138162004c34c87f7255d004e00987e1019e05bc3ea40cf9f5a004e058802302ea41445fc817520a2033c70c8c470c9605a400980b1186607fc04c87df080a06f42238f5b0b861884071822e8207040c4d041ff819e02c4011801302d205d4619905103fe38643258f0e83ff16942a48c5c82eb033c562816900260b147488e310c8a054c0ba90351f6a2d7a0bac0cf002630ca0b4c0b1019e4aac0b4866923e905a6067809f0026191477280a301624aac72040138162008c35486ad0d5e004c4608ca1260a41548448d8111823a446658f3f0162008c82a8bbb0ff205a4253852f0df21cf438b822319b24b9a0b4c019168602c42928621119642143eb4013819e004c0b490510c7636aa009c0b1002612cc25386af0d5a1aa4338802319423a4482a8017107e38c400c9089177614bc01988e31aaa222401b88ab0df21c5c3c08783043a48dc3da416982ea0ff4058801309661abc35680cf2556173c8fa820103fe05a40d0809b0c820ae43ba4201819e02c4955801302ea12cc35786ad040227f45158a3f065e2a7c720809b134203ac0828aab17fe2852100c0cf01624aac8fa80772542004c2e7817507fa12cc35786ad0d5219c40118a9f0f4e39043b78dd7013608c42cc8515034226846b081cf01d6041414a8aa51abe41146c481958bfe1b4a0bac0b1002612cc25386af0d5a1aa43388023019e1d6c31389650772482c6208faf11a235546409055107e38c48448bbb16ee222401b88ab0df200cc55183e9068e23e43c087831cde399410e8bdb07fe2b34601867a8027033c4a681750d5e1ab4067819500264c1474880171c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22ac444803719b608fc208906106c63d3c3d88339165210643e587270ce217740da879521122ad42fb8805097e184c4694041802e006c00c892d014e01041968e90808349d401292e70e8a00cc84b87e3014e08fc20c83870082006c00c80171156222401b87b5230a3e0c382870308420e0c4178417101110665cc87930b061ca220bd089004a4b9c93a801b002e006411f838706c2011c66d80ed11c10e0e7c18f2d1c7620ba19dc7b106620ccc4048c7b105e1e5439240a78036005c00c8931008249d401292e70066425c3f188ab1112336c4b48e9107260cec3d882191166029c83a805920e22d7c6f18bd1068e05f4724433b9b8622cc10cc42906e903a63d987af0e8a2b8c3e3918480831ebc93a802525ce1d1401990970fc6006c00c80171156222419d90891c7616dc2da80410d22175c8e840418e3200cc00b801900360cec84485b3115e03a42da85b724ea425c3f1802525ce38ec10c83830f5e011c455804111121f3420b88d32556106441f852f1ec2346c45991d5126114be00d8019002e0104023871900660cec84485b3115e03a493a9097111222ac01292e70fc61d143d78e3b0b6e16d43e6841711a610643e4879508aa00dc048882f18f6221c404852f0c42232c1ce91db23d61092297c0470082149425388bf043639f220cc61d1781105e3a284c519861c9c0d98c7a867749d401990970fc6234401292e708aa006400d8017008e22ac444803719b624745788b3924e6184446988cb0ce220fc025839d0f921f343ca8e8110521e0c29742198066425c01292e724ea1d1438c80190036005c0238cdb19d6304c33885d721122bc47d14033a4ea336c0098991006616cc8448b2f067638c447288f104310cee66d8013132249d400d8019002e00cc2d99089165e20fc0238af10e323e8c3388b3911962ddc4d08c388067006c00c8017117e1be43da80331d21086600989910036006400b8cdb082e24c420c8b2f211216cc43386530676006c00b801911662ddc1ec9275004a4b9c1cc8013132222ac44480371d223c0401988451bc6086457b87b510ba1c0c6e792128677004c4c888670caa194c00d8017003222cc93a802525ce22ac444803719b625a419d890d1d22029c1d180331bc62bb41a388cb0f6a208c10c80d91ec9219e00d8017003222cc5e88e908833004c4c8883f014e2c3a20bc01b002e0064459927511a2004c4c88719004a4b9c02388ab111200dc66d8387047e2d9c20c841710ce42245978af11f4620fc6a988d30ce22c3c1f08f5290cf0e1c11f8b67082e106419a8685252e2572204c23f070e1d1439287b106c20d740d987030e523b3462f80f501f2320c5668ee11c9d0cee1bb8387121a24c2012c52f0676102484b8013132200945bb92750036006400b8e311d221fc44558889006e0e3c019856117aa0fa49628653068a390c4118801843a372c3da433ba4ea38c4204909710024224009802516ee006400d8017008e336c5978b39107e354c19d88cb0ce230e2400ce310812425c00989910b6610140128b7704d649d400d8019002e00dc66d896910ce22cc75983d906e63a441bb83a51e0200cc46582d50f6a382c4d488011775219e0128b770812425c640840d081e00945bb92750812425c640838511a2004c4c880190036005c02388ab006e25a439c8bbb0d0a20ac43348bb8ab218da433c0170032006c93a802516ee102484b801313223a44422c8ab11122f1401983e90caa194c6438344881300945bb801b0032005c66d896908122112424c5b30d0e36d42ef84930a6d211600d8019002e00dc44488ab24ea00945bb8e311d221cde1c78eb88d97009445d927516ee1fac00d8019002e336c4b48b290f9a2c2c4984409880a10449364025a4ea006c00c80171d2200941bf8845126100967488737107e49d401290970fd2006c00c80171156222401b8409115e211479f832d0d963e2442488b310ce0fdc83383d51c62154c1a28d2105aa2f6c471838310421f2c3e484210d0220aa471d0510a8644ea433ce910d96219c39b883f24ea009484b87e90f92009484b8737107e22ee338867d06764222433c025212e006400d8017008e25a443383830f1225145dd48678e6e20fc93a8025212e1fa44228f3f065a347400d80170032102442488b3115e3e2402388ab0082222401b896910ce10141948945177603a47188793052a34844158217068a0fbc5ed855320b5219e56a90890f9a19c419d4849a4ea1fa41968f890036006400b88ab006e2b04385841b17ce2d9c68e8b5b156a26a4424886717763a147f282430786331c16582a68d973a444228f3f065a005c00c801b0082336c4b488cb0d960e9c1ea8345068e085c06b829108ea051a422c737107e49d401290970fd2006c00c8017108a488a365c0190036005c4968737107e49d401290970fd21b2c422c40511751b2e01290970e6e20fc93a87e91d22006c00c8017115600dc9118f3f065a3e0c36588b3014e2114560841b173a0d1c05e8fbe8d97232c1d3801b0032005c020896907961b2c160832305b60a42365c3cb1d22006400d80170e6e102445782b50d96386a422c01b0032005c45980a7198d1b2e46580190036005c0238cdb1672143a204c737107e49d401290970fd2234422a801b0032005c01b86270cee2cd435d87c9080a) (q (ReplayFast.packedGroup 6 0x2ad41738417206a19c433e8a1f058a04546464c3d8d063ad20cbc3a50c36065a01bc0371d4630ae35287d8980b06c40db916a8cff0cd44048805105e435433f41618086058406a4ac980522b223b3c37f0ecd05a62da816898031ec4796401b8fda006a5ffc16d25e905de34d8cdc82cf072495d409982ce02620b0c161013105b60b680988227044c04c40e381c602620b9c173013102e605c8098803f007c0bb401d803a05da08cc01d0231047600e811c97f327946338a5297cb111c4ce4bd18ff60ac2557c053155d2f065388a7d0ce6298a0ccc199031e200a5ddd2ef15392ece55089e896ef29f452081dd13912d0e0b19248806f3a8c223803696832f0c59e4b3f9ab602cc04c491da306247259cc3870812411c79580fb0f5e1ec47968e3d1a3a20ba58ac185031a011a429c4170bfe3994429818b0306011a429c0dd106e20ec415885303be2dd2588c37f065a2c2e1f78d2487c3193c33985b30bfe33043de82151bd6011c1f08dbc8a2b043428a4af78b66389a575c15715a10e061c08eb8959318cc318817d091a2b2256cc08b011a1e6256ac36f029e053469e80e703f92b163dc8f189577072c96e4aa59d96215c2c5805321cd2a864f68411140127862218016923319dc67542a384720a8a45eca650b6629ca396ca350816288206ac0d50131121e21c8482821f28bc1978a008087043c021440192fe24fc04843c783ee1ff424342b19d4622f2082c439006d01be2008aa10802273403789d9020a27444ed8e8313c9041620089db1b5e36c42148377139a0e544d78de513ae17fc03789d920f203ac7e8406f880227341ca89af1b6236bc1bb801300ce274421481050802276c00989e71b5e36c44e6806713a210a41bb8395135e37944eb867d158a0f1c84c83cb02e22a944f08ad924762b5419382b1002e246455d806f0e5a1e9a56cc01313ce33ac4ef4ad5a4760db412e82c0878f2b1420080131b62019c4e89067078e279223bc7a708ee1e8a1e3c3c70a862b0a1e3c647078e1dc45614ac58cce36c46d784010026019c4e8842913ca4b94561c9e10eee2772552cce7188e2462082c10506dd10064e68db106ee36bc1ca87fd135e07dc4d484010c3e40ec19384850866005c2d391950de910060fb89a9154a005c2198109090212141708ac30c4635a40a3819d20f21002561c1f71cc641fa552c1f70b4e2a8e30f86f693530c8486548bd917a3a644d44aa193b61fbc4f24a4f8e0a1ed410587268a2700c45ac8513069926b60aa83bc93531a8c00b49a193e236e433e896580262802352c6a30d49257620287d68d4b1a9400b49318b2a072400b492d874a4282495c86d1741037e09a81370176037a48ed02b02f512ae40284ab159d22862ef85e30ce635722bbc3a11711114621d8fba87a3101466441c387a20f2c0e1845083ab0754366815b0aee2282486c4430882005a472c6b3002d0396072809891c3419c1e648af8f021ef45b8878320d9200e15e83d08f431ff449546eba05e1dc2372c7031be5010621c843700811b8626b851f8966147a36ec4e30bea200c2f8467b9dd229844e3860514a104460dd86ee820710b400b409d8396327a04dc7531629026604c809d0136005a022c67b11b628643a988d3153633643d187a514860c2c1c28a9d020604440224103948628646d18a2e808b1d4c33d87a5064a01f454e88db14322a6c66c8a43070a0c7c18587a3008a29fc469876f0eda162c802801702c61b741e683d5033a067c23181dd1396188408185d123ee128236ec40508ba0fa4500467b808a1ffc3a9832903d2011446d8a1915361e9c7e082350e5e12ec2c685b104fe38344e58cf314ca0e2407a8d0f0bc507a63d381118ace1db2022c7531536238402281110b5a1e9a088ca9b11c201143a98f69022105960b2864682231e9c37286dd0b4e005c162867a808b236c50c87530f420c9418f80450dc21bac088807d03d207cc00b89cb175e35045328a730b66181c07a8fe70bc5044618f87530e621cbc142876d0ad2150495e8529002e139c0dd85f2808b0c7c19288af00fa01146948016808b1d4c39880a1064a22bc86f8a7300fa0c7c46d8a190ea60944142876d0ad615a42a0872f008a17ec377852919be139a022c0450142239466f81111649239625d8a6509ce16cc29486231e46178a457c3250ea601e447288af0ed9239618f80171a8201e43a9867a91c31d4c696831f11c23f1400b48e38b5a1e8a470cd2d064a1d4c3b687a30ace22be457872e91a71f8477788cb8ea6336245fc8dd052922ce833842d090522be815902e915727a44e6823f196922263fc8d8d0fa9219e26d8d8a908b448c8b0483f8ea60982305c6b10d66137405880168bef181c62745e78f5e00fc01d85e68bbb188c02989648baf1d443d14583843a0024018834503123732297ca43002628d20cbc0531bea043461581bf032d106601d803d019a24ea20bc7c905f61f321c1c3a7167d011e2ff86ce806f405400b4033888e005a012c1dd0c161b5200dc6771bcd00661a4834503120b5c7be40178032006c00b802525822eea012c01b0032005c66d8969008e24c45858033212e49d401292e700822ddc1cc801b0032005c01b88ab11124ba474840a780964a4a023d275004a4b9c0208b7707321d1401990970fd6006400d8017008e) (ReplayFast.packedGroup 6 0x323c4da80551972148444b84d90346473481a46a38b661a1c5a687b506661db42958db488af100451583930e76280c6528ad3047e03340d9826b127e289489986f920ae435c65a834500ea09dc2c2845722ed13863f08401145628b47dc87f10fc61d4450d8a2f0d46289a200ca2b09c2289c20087e10f5a28bc5168fb90fe2286c351cce10faa1a8c02047ad88021eb4515440193d6100451646f58f2a44f486b440189c2289c5158a250dea23443608c81145e287c47b897f127e38ec5b88c9f143648341c788450f7a22bc2008813116221cc45c87810cb61e0c35c4c9f993e2342640ca250dea287c0098a210b6623442708a270df227ac8a184cf8fee133a468c6f5143e13845138259069e32045178013144216cc51286f9194a1ed237ac4e1144e234451786f5190328945158a230fd2096447b897f127e28b43c08b711a36025455a8c81159e34844f54c818f0628b237ac4e1144e2344517861719020d3c37a8c9f2062331433885f301d632948ef4ca183ee1ff41c14afb83de2bea640ca031902327e2d787fd0f45323e1d185149903138451388d1145e40c450d8a2b11ee25fc49f8c810ce21a545cc87cd144210545128a2d241a22ba640c61709c2289c4688a2f145639cc2f885f30976135408a811319021cf45124c819826479451448d191a22f3634f8fa891a3184c74a80131442288c4298a2d0c9e1ef490687f90082328c8e548539f7228aa270cb311456323c51784e10f5b1f8c51646f594560dfc4f545c38f5a40ea270c4e111a232043fe85c30b5e07bc516861d1cc61bd4325903b03961ef41938bcc89c323446408a23143e28ac6478a2f0fd2115468d867d069e25fc49f89eb194a1cc4433837f046a341c270885304fe44cc1a44c8f91a23204460c7f9118241dc59e4c81869e28b44f58a250eee28a4398872f0eda1dbc11a8bfb191e01ec009902e91a3287c5018259194232f446889eb1456286c1c78a2d193e1fdc6408a2e997b28b4512877714521ff42e183b32076413a655c1b30f99170e2d787fd0b862cf2650c61d04b1327e51587e10fc600dc5174c9383ea3ca2647ca031436176c70f4c8d8f0619f4115884510551c7e3d8871f06c1321e0fb83a3090932162c382ef1055317e21a83a108fd234662f8a27140628ac50d84cf145e40c44688c8191b627ac5128a1b13a244cc640920d14593206422874b11ee25fc49f8345069a3c643d980d70e2e129c2b18a2d0e6e30543c184130c96062c5ed85d1105617ec5a74c5f9456286c2678a2f2062234412c86c118be1d1451286f909962114458c74504d627ac4bf893f144a44cc37c91730e2e20ac2b188b111ee25fc49f8a2d07d23054457834d0316196a62fca2b1436133c517903111a227ac47b897f127e28b451283e90df21cf43de878316e2132c4228c599e92225a495c187125531063ca84f691a30e3c4f548978f022dc45684845882a32f227bc4130f95133e12c8037140510be35287d484b328ac5168a23140623dc4bf893f1f7227ac512842f0c96193c32b86591442004c51788d10c1a0e543c18acf17b6208c40b8897111e211412c8a1f0cfa2e0c20b8c41011a074c0798e811fde1b4c2f285b5180613d427b821d00a239f42674c419102183455a8425172b07745ba4845802628bc47b897f127e101475c8ae70f9a286c3388683086210cc3218821206a15245144259823e096442291c904be2e5461786430c8a3b2c6db85d10bda1ce25cac5ef0e71211642286a70d5640d2422c6430c8a211492f903509ca316408985f8908b04542fc844d09c646ba12cc97f11ee3ee451289eb0026288c3068783159e21bc1ca8a2f127e289c5b88b950c86096442290350346025455a4845802628bc4bf893f0aea152455a8a290d0633aa12cca251f7227ac0098a230f06028c04f825906da0dd4422826b07422ed450d48458c8a3ca403b8013108a08cc7729225022509664f58fb904b2094c77a8844972b25fc47b8acf002628bc49f86710d4e1aac3e68b9912e2005c55a84151d02286c0258ffb13a123465168a23085e193c5108013144a27ac7dc8a03136a23442fd85ff238e287c0868b951bee30ec51384fd22b612ec2858845196a08d4763837491a3280c5118a2d085e193c5108013145e26d462f86590cae28944f58fb911ee25fc49f88d10f061cdc56784170f92101420a8841156a2e642c28a271cda287c0868df70c2a47248ad48d19406288c516842f0c9e28840098a2f136a317c32c8657144a27ac7dc88f712fe24fc50d83a30f061f3420b8bdb080a33bc1b681b3046a23446f28a1e91a3217420b87830bc21ebc3d98c03043a08343bb82a8885f28944f58a2d1f72288c50188f712fe10bc4da8c41145e23445ea87bd07de0fc43c08acf10a231743678c5f8ce219f46fb8a1e98bb3e740ef4c4f8d063e7436748d198823ee451185ff143e37dc61d84bb11a232cc5dbd20d0f7923468e38a230bfe287c5ca8a27144a2edc4f58fb90d762344011850b108a32d43de8235241a3b1c8554c4193d63ee45ea8ccb143510be51289eb145a3ee45118a0311ee25fc217878114361ef46208c4f199628ba627c60d166a19dc61e8417191d31065168a231f7227ac3068a250eee10bc4bf87830f0223dc6908acf1452280c49f8a210d7a35045178e21187a))) (q (q (ReplayFast.packedGroup 6 0xac485c483395061dfc4cb890f0c9e17f47e885b3008e069c11587bd0c66211c4198e511b8203f41ec83e08af32a0c3be877f132e243c660806917b622a4680859f0af22c0486086a89a03265c4ab8a830d9a1b4c32781d30b96004c87f8f8d127119b6193903a8bdb17b48378cdd221616bc7b586030b5a16643fe8a830efa265c4878cd90f4a2b0c6b483270e9e01f40bc83a9111e348c336804b249e187c46a81c9106933763fe8fc5199917b63fe8cdd09ca33340f78ccf164a17b43788ba720753376667902899a32eb40894ccf8ffa1a743508ccda3c2005a65ec4e309ca04549798112820f138c272810699470e3c2824c3f8c061f8c64f919f0f9a105c7108de91c7e33043d044f38c061f8c64f919f240633046f48c3f1c4213ca61fcc9f0c061f8c2b292030f921964279808d16021e3c5a78b750982245c54185b70bca1e0c3a48823102230fc27c884310aa049438a8c5d01fa263428244f38fc6180c3e484170f9a1e847b08f9d108a108c0d986d32172179466184f509e6328c541890f14722a04512877f07522b3c01a886110de377c5614ca38eee1e0c48b91008f43165c541878324fd165e3bf877724f914ee3fe85a70b2e1a5c1da853b0f41327e2e9867d22591e8603e91830f41323e0698c818fde43e262cc6231cc5301e3bb8783133e225c5454b6b8d223fd2569cb6b15862b4c2824b6b93ca27fc569c393221526d62188433002d26163fc87a30b1e3db249fc69d11ed046e3a8811a838324fc0e0801c927f48ac0e0801e91ef184427285f0890f07bc24348d1864a2daa458c6cd0d9e157c4c2470f81823a1a200cb990f263eda1a1cb7118b10b1676b88ae85731d5427e41e39f3a078a159c9eb1456280c652916c84b328ac51689eb144a096415c8a2f0fc61ddc51482b302f20fc43de864b0caa28846a0876f21be0abc81a869b05890ace5158401143a28943a482b3144e1be415c8a2f145a1f8c26789eb0f061e0412c88f712fe24fc41188971f3a1a8c5018343097612fc2628a1f0c2230ec2fa89b519a603ac3078131026a036427888090a2b087438b4343945627ac15c8a2f145a1f8c49f897f11ee0acc5138a250f06100450e87490df2133c44b86a30f02208c4308b71171a14541a183310666091c4048223095239f228aca2b13d60ae45178a2d0fc624fc4bf88f70566289c5128783080228743a486f9099e225c3518a030f020964360806911523744411881906ee0e4c1ca8cd3009a187c28a85010c06287a1a1ca250566289c37c8a2b145a0ae451787e30f6a100450e8749171a08d44f5893f12fe23dc3c184cf112e1a8c50182590d821ddc514878100d222a46e8882710e6208c430883b16e21c3c06080dd0c1e13e428084a9009620241898c55241a0d0c444c8dd0edd1c3e1a480310446091a1a1ca1d14560d0c06080dd023e30dc02b89d10652301a351c37f065a3e0a267c79316190ae612c84cf0026288412c8a250566289c37c8a2b13d60cb43da85b3143e2cbc34f80eb1f6a322a12cca250566289c51589eb145a23dc4bf893f144609647dc837f065a1e0482b8d2117b61a8c51780131442193c3bb82b908ae28a2351c6f51f06025441544578ff21f5c3ea876d0b260102159ca25145a115c1598a2f05721fe43bb9077145222248e542b9a1fa28aa159c457144a28b42008a1d14561efc3f187bd0eee48cc1ea8a290ede1db427089d122660acc50182590d461ce42c884a31162139c1ba909d0572044a351ca2b046a2fec6338327136a0e8c1e344e18ea60ca466c87a70ffa4012159ca2b145a1f8c4f5832d06fe3e0c4bf8a250f0623dc22b87810f7a0fc45ed893f1eaa20ac5808575104e21cc5e28315108e208c41d877714521db4295876f080228743a489d1226630dc1a4827701ba08d406087390f6a3dcc25d84a30e1e288405c84f90a860ae415991c70d36354222bca2b0802287451289eb145a23dc4bf893f0c9613845108013145e1f8c3c184570d821824690865704b22f6c1bf832d1f06176c7aa882b0d461a044e888290f911a8e49f897f11ee28ac51689eb002628bc3f186c104b2176c196837f1f0628943c18d2117b6100450e8609105633bc2ba86810f9216143c78f691b3a28a481a8a1f0d560b122edc4110e6d115e5158a2d09c228840098a2f13d623dc4bf893f0d4611541c7873708ae236c2ed46a38c9613845108a23145a28944f5897f11ee1ddc514921b0f06286c351845711a232942b28e7507e23442468c8b11fd9115e5168a2513d61e0c47b897f2266115c3c08bdb07e2465a458c431086640d2351c9eb14560ddc1c98cd306fe27445018cc9196610c481a44e1945627ac270839306fe274446d8a0289c325fc516865511ee194c51289eb0f062f6c4118a2b127e115c3a988db0e62280c652823504a20d84270821d1b961ed479e80b901f22eb450f44e18f7623e222bca2b08022874512874913d628b447b893f22663f743dd834d068a02fc7ec44018802115c3a88a2688af27ac20084570eae274222bc4010e3213f451084e114560e4c22b834f04b21b042678a2f1dae1a8c45887ad8d1a10543e646a3943628b451584010e7613841c98a250df209ac8998717094e1c6427e8a2108ae0d3c12c84cf145e3b5c03a85af11ee25fc49f87830eee28a430e86a3143e) (ReplayFast.packedGroup 6 0x9cc2798cbf239a16b403987a10d1e1ff43f183211aea1f24761878f249e28a40fb871c80e71f8c038cd150a090186038813320de01cc87f806111b62b4c88586030fc613cc04381a30d221f345b581b30b6617942e584bb0a76023e57c8016810f021c038813300c2236c5698ac308aa41bc03990ff069e09cc30187e30e9e13cc2828e2d1dda111c24b87a107e2023c3de86711d7622143e6449789821a3c5ad8ea700b210944218882888f1d3c3f1860304e6012c22387a109822c04280444787e2036c3de81871755021e038813300c2236c5698ac320de01cc87f910b0c061f8c04384f3082e19c4282808f8ffa0fc43de864b030e062c41a8bab249d021e047808701021154837834f04e61f8c3a784f30ffa141420b86710d0e172c967802b05aa088c5ed8a831f1a2b9c2028dd505da0bdc512827b0096493c24b81f713010186099906f00e643fc038924511b62b0c569910b00c21412139c7810efa2a0a030c7e7108a13cc360874f0c062f147758565088e104c2fe80611f4e2bbc3d984bd1122310a030cbc50aca1d3c7758eed07d21f9c41587a1111622940308d2b030e3744111846304e6348a2fec5650b6619545a787a0888f2f142b287e7258a494c5ad8ae70f221e821b6c5950b22190a1abc5fd1a1101ce099906f00e2004c2e58357080a10d42238445087e005c2ba910b00e615e425d85950faa1fdc860919e80e749143f886030b662b0c56980730d1217848be81a70f76117a1abc0130b96332c3eb92450fc21fdc8cf81bb8c9e2f542824133837604cc87f87df069e3e2c6cc4133a29204cc27181bb06da04541ba8257158611341ab850500b22ffc890436d86ae06ec09984e5097601c460e801706ea0db417380eb197a04341bb873b0ea6493c8858ac30c1e012c3f190810a0204d4740855f160218021abc1bb0266139425d807106ae307400b837506da0b9c0758cbd021a0ddc39d8753249e442c561860f00961f8c840850116b61f3409a855f035618060c187a086af452409984e309ca1f34338835725be172c33b8601233d0d5e88581bb022a0dd412b8ac300e20dbc1bb87cd0ce22d6c11a81a30f7e01cc659924f0a0a319c7cd8b2523d501ce922917d258a1eec2b28072837704cc2728405212649141ab8017088e10f487f87e70d5a1d4c5618ad303760c3c8be87bb08b91ab6099909309ca0d5c00b8447039601c4277873104ae18043ff86ac8c03045459243578266424c20282e704be111421d90ff0e6206ee3a98ad3248a1f9c962917d16b61eec2b2929b0f4104ce09990af0376467c2fc809d080a1ce457c8925216e0d5a0ddc09d0bf217d434e86d90602005a099c133233e06ec2fc8af903a71a743508016837704cc8cf8c19022a1ce457c8cdf203d04ce8858133248a15e45698ac300e20d3c30481d321fe06ec2fc8af91b3115e63a98aac83a701c43048133248a1fcc5618ad3037617e457c86711a0e330420b8de90f9a172c20a864f1c421e820ddc0eb021a37e49274133983201c40dd80eb022a0434089924f175a236c39c8af90e762b0c569823506d20dac00b910b009615d4307827b026604d418581cf0306121423e87e10ffa1fe41ea919f21fe1ef40e985650d8e0b8620b87a0837717e42fa81bb233e0b8420289b5086a1a9c1abd0ff0b962cd488542e18bf217d40dd919f0bf619c457c8d070b960d5c00b86b321fe1f940d1850500e22cec659909d1586493c11a910b18ce1f241118cc11d862a0c20b82e086af17e42fa81bb233e2be468385cb0c9e14142fd867100e215d435890ff0fca2cec1b7837515862b4c1d182352216493c0258c6704463304541841721a60b866f5859683771a8434e86d7239a005a038cf6b10ce3dac3a892f900e103f63f18c1080e33dac0388d8a80e7117418787a080e33dac0dd88db15a62b0c3a884bb00e201cc2d7910b01fa0e8c2828357089a0dd412f80170f461e9c3fb832b21fe0b64170857902da0f3a2bcd24507d215e43bb8e13145115e69228957121e265c8dc8eb886af442c31185af0ea215e421e83568af3408400b4357a48a1fc40f681cb088e1bbc325923281fb12ec039910b0c4616bc0dd875106de0dc44da899d17ca3af455d81ed087a1bbc3258bb680e71cd483788db1586467c08f834f2216323c2ff90c10b96004c87f8c9f170633042f285df0076031c40581b301fa16d44208839100a141406e835680e312ec7b5873520de236c5698ac3249e01cc8cf86012216323c8608d2f0b96004c87f8c9f198217942ef8579240600ec06387af0b6a1e0c3c0874b00e201a4959871680e7493c039910b0ce216bc25d81bb0e6a41bc3a886070f461f843fb90ff0f9a177c20285b306ea172c12f869b002d01ce2d788db03761cd48378ad30ea21e8c3d387e10ffa1fdc185924521fe187457f840500e52bfe5a684610b96073c63b41bb8e6a41bc3a88d8b0976136c26b8aff249e442c07586070bc616cc2e585e5002619c487f81bb193d2bfe08492f3254506ee2d787510b66172c30e86610dde06ec979922b16411cd63a884dd0e6a334457f4d2588da1e9a484c7770f02257c4cf8917121228a2688c7e31a4a1ddc4af899f151634445144d2592ae265c5408a251a23402c349416f9b2a05ba687c7f90f51341e35586a7002d340664787bc8563)) (q (ReplayFast.packedGroup 6 0x18485c8071248a1b043f8838522fa04cc32786a880e7018485c807107c201cc8378087249e042c05092450fe22b6c87f83ad1652172c3388b2b09c64b7a043c061217201c41f0807320de068c92287f1070a09cc78e81dd223e2b6c87f924716ea4b142308ae705de1e82039d2450fe22dcc87f80130b96193c33985b322fa1ef4319844307aa3dfa038c073034601c403090b90e32021c8cf87fd19b21e8c3d28ad30bda16b4193877700fa257c4cf8e9921fe1f8c1038d7b080a106c88f906715b9021e03980710fde0f8404390ff00261fe416185cb0f4619c43278dda810f1b0403980610f7e111c2e584810c9603dc88f808720de1aac617817709c205ea07bc09f08aa05c432285051a0e03dc8374481888e172c3f786c100e612043de813307aa10b4416448180e60284038806121722b4c1c48329249e1e9c13f90050b6215bc0bd444787c2018485c83ad8cee193c3f78cc11c420b82039c07108aa018466e83ad00e641bc07b850480e701cc00b8071175d01ce0388cdd233e0f841d690ff00e6172c19087a70b3225f21f0c5ff0c1241bc7068f6a875b1fe44c28ccc80e701c466e8061002601cc88f808720de004c87f81770e5e13947b480168267018485c911f066a106c647919f0e3204ca0bbc0612172447c19a841b191e467c38c8ad302673d540994087a1fe323c8cf8b9d217101ce009807119ba018485c80730856005c2ba8baf20de021c7b585a51a4a046a039c01300e2337422a80610a0a03dc8378073079a419c23b85ab200a15bc32340f7a1720dfc87f8c8f233e09cc64f85ff01fa2efc68d8cc1082e10646e287a1104216145418d9d0f0633ba043d0ff193e323c8cf8c3f0cb20b82039cbad02e62ebc979407180c242e4139875315a6021c1f0801321fe1f8c1038071092e01cc4cf80710ce2018485c875315a60f8400990ff040e1f8c07b87190346111c20d9279223d01ce038867100c242e43a98ad307c2004c87f82070fc603dc13987770932068c03987a10d021a3c3c7919f20de41a43fe81ef02ee2604240810b075901ce009807321fd1266038806121721d4c569808707c2004c87f82070fc609cc24bc0170aea125c2fe407180c242e43a98ad307c2004c87f82070fc609cc3e487cd084612643bf87770f1e01c493e449980c242e41f0801321fe1f8c3a98ad3010e1f3421187c9040e1c644af899f0932005c2ba889c89330f8400990ff00c242e43f187531aea447c07b817116d2468a1f0c0f70ea23dac043845500c242e42e584f3002e14ec24c90ff0ff23d9c4788c2b0d66447c8cf8c8f20de446c6e283e0893314ec04384f3002e068c2e5875315862b4c3a88f6b00c242e438c82730fc6105c3e484990f42020c0448ec30f1e245c5418783104614148d1832d0b061eec6e58fda8933016c32a87bd02fe18d431984990b021d7429b895f1c6914ee04384f3002e068c2e580f70ea62b4c03090b904e619c47b390ff0fc61a2c10385fc89e7172c07b84f3233e14ec33886771ece43fa29dc4f3233e323c3a88f6b0c12172c3278b530aea03dc22a80612172330417090ff1ece23c4358911f20de0f862fb883307c21ddc48b42e184e6346c17044f38aea172c07b808700c242e413987fd185643fc3f184f3082e1f3421187a10caa1ef40bf86350c6614ac2d98f7920dd13ce2d380a10b960184338868720de31fc7bc85510ad6184437640f7810e03dc4788061217243fc3f1842d002e15d427984050f9a125c1398ae70f2201c42cb44f38ea62b4c04380f711e243fc21680170fc610143e6849700c242e438c899f040e111a24bc061217232fc3468d1b20de172c8cf84e50a75081e3f18f55065a141207bc4050ea62b0c569808700c242e438c911f066a081c4af899f01ee2d9c11d849721fe1f8c6bd449795061e0c2028273002610e42e580170aea49fc1f189ac81ef2a0c3c18917223e101485c82730346114c00985cb02ae023419a83bd07862d9c1af87bb07c6082407b81b50c6a18cc24c8926840f42e488f8335080a09cc10390ff002610e42e580170aea125c0ab835f077a0f0c0da87bb0eca18d224bc777132e243c4ab877f066a1c1c5b3823b046e165c6e783e30779081e19a84050f7e1f8c22981a31dee2d6c7aa83e30b2d021e3a98ad300c242e438c827305ce021c202842b086e43fc3f18b5b223e0cd47c187a100b60f8c77b844682671f8c5ad87cd04e61a0c3d0805b0d8a23f4223408785ce1d447b5875315861cec22a8061217209cc10390ff0fc6021c83784f30ce2179c2e58497233e1a0c09985fd80e21e8224bc09f014647342d6849718fe3e442a785f30dc6190a2f3c4f3040e43fc3f182e70ea60184139868b0cee1a343d0919f0caa125c3de83e304b113ce3a9873b040e43fc3f182e70ea23dac561845500c242e413987cd1aea108c12c8497233e182466081330f41125e19087fd239a16b438e906703ee0eb4658420786421d447b5875315a61cec03090b900261fe47b388f1234a172c3388599092e2d5c36f906f0906180c2d983d50a0a32943da85e71c863c641038b19068e38b473885df0bc22a0c51280bb098203ec33f4497a33e323c3048974888f257c6bd41338c121f8c04180890d022bbc3e488290f1e1e0c54140878ea62b4c3f182e70ea23dac56180612172) (ReplayFast.packedGroup 6 0xbc6541807307c208f46ca8071233e3dac30482b121fe004c2e5864f0f7a1dfc0308c9d25862e2c17889790d9d0bc60398071233e08f47b583e11b2a0ac487f82730026172c3fc86710cf24a443d086c5223d0ac6541877f132e0f840308c9d171609cc26791031812304c6758fe519d20bdc25f8f11185a1b14178423d80e2467c03983e100c23274277823d21fe0ac41aa873d1506255c4cb9033012a33ac7f286770d0612049278d65090e0bdc179872b0a6a1daa243c2730f4220ac32c8f4c890301c48cf823d21fe0f841aa873d150601cc6758683012a018482f873b056241bc13983b50a0a466496390b91a423d542cb444781c605321dbc4d5096606921dac61b00a6142c61881eb1bea369400b4355847a43fc2778071233e01cc22a83e100c232745c58273258602541da8a83132e1dfc6758c091fca304c34182f71e22204c362889b06aa22121dac071233e08f487f807307c202542778b8b04e61ddc3c1899f076e0ed47ce88970cb206143de43b780e2467c11e90ff00e60f8404a82b120de01845c5860d249e14146908c071ec2346c88f8f7721710ed65b88095076a1a0c44b882b0cb2229496643b599820ed2158c23d21fe13bc038919f00e60f840308c9d171609cc2ff8c9f056233042658417127237143d091031f3a1e0c1dacc530da50ac6038823d21fe327c03983e10e7a1ba211ec071233e01cc0308c9d171609cc00985cb047a41bc043c6730c9e021a11ec7f9047a2dfc3fc844707c108f6038919f0026172c32787f900e60f8433882070b32163c020823d20de069c1908d0107aa3a4c241423d8ce217fc36642078ce201c48cf80130b96193c0398061193a2e2c13991a5034e41bc043c7bd05ae021a0d3c6b111c9021e2ff85b30bc22c540238b530f6a18cc0d380c517b60edc85640718ffa081c2d7894d010e01540388c35076a0c8481d861d0dee413c0fa801700fa16546b6420780e2021c9278f6b0c1e05dc11e832900e219c40398f6b010e493c307817721fe1f34202823d0ffa30d436f8483090a14141bb83a1040e42e20bbc67107c2004c34f85cb18ca41ba038c7fd07c205dc1588071088f01043ed42b187c2111c6ca8087249e3dac0bb87fd06160ca45618ad300960ac413d444782ee1ff403985af088e0c9c16144478fba1ff4038801703de3e5c24341778ffa05dc11e8f6b0b5e0ed40bb823d1ed61ff416144378efe33ac7f28f1118250eb60308c9d07c24b0c5c582730f42301c8688a82847b018482f807315a6327487f83e108022b0c043924f0ffa09cc277860f00961d64162830b064e0c8461b827b047a1e8c16a85990b5a169c70a807d002e1c540bc81a324f90b163fe87a482ef1ff41f0832902ee07bc1d68b6d1b2a101419490ff0ffa01cc1f08061193a2e2c96187cb0f9a3f94881899f19b230d427e85a70b96005c346842b17960b121d6c17703ea07bc19490ff010e1ff4360807307c2018464e8b8b04e60eb42d685af0b4e01f47b58057002e0b1c282816f05ce4b0c2008437133e2a0c22383d507e211fc60383a10d4642e2223c07300c2327487f83e108024b0c5c5848109fa172c45784471749120619492b7052a0a6410b83a111f242e2223d0ff00e60f845c588af0846107c85c911f07423c1a21bc77719d61e247f28c13132e2d8c0db8f110d260fe632a8d1e87c301848a743ad865230d20bbc3290ffa01cc0bb8483090a0f541bb83a10a0a42e41038f8f0de5081e03983d5065a43fc3608b8b04e616b4833911f083641c43de88f9068e3bdc16a818b07f105de202832921fe021c92787fd00e6018464e8b8b0f962d6c8818cd9186a1ddc27e85a7133e2a2c2e589b521721d9c28240878ffa01cc0bb8b49075a20d4193864b010e2f4c60d408780c2021a0bbc1f70ffa018410386a5064210dc1c18176840f01843fe81f70c3e081c1f086f708730ed481d43e18c3e1ff42d685af0b4e1d646b487a5064e0c8403e801703922352103d0ff0ffa07dc3388073188a0e0a039c7e122161f8c64790ff040e0c9c19086a500e6493c1d6d03b106901ce1d68f6b22161f8c87f8c8f040e0c2c030807320be2b4c56185050fc2012c61b827b04462a04158c23f05610eb688587e321fe323c10383210d4a0c9c3f082c38b5e187481d86ec840f1f848858c8f00c21f8c87f807302ee01c400b8439185505de8d285af010f1d643d24073a2161f8c87f80130b96323c3f08073086e46943ee85af0ce21a7c36f8f6b20de40741c186030b6642e460f924e80e7442c64787e321fe0ca403885050026172c3f08061193a005c0f78439090a0e8485c832d0f6a16cc784906e80e3169c6874061a216018485c8071248a01cc8cf808721fe06ec88f840700e201cc04390ff00c242e4922919f02ee06ec88f87f1070a2e2c13992f105a62b3c428917d0f7601b422f80eb19fa03d4597906e83771fdc654842e82ef1fc41c292c4810f01c492287f100c242e41c29247258a021a099c31308c1021e0388061248e491485c87f116522d6c1c28273010e1e840da8bef0a09021e0388061248e2b9c92290b905f2387c282407380e249143f8806121720e14139808700e604cc87f924716e6346c59492c515ce2d6c83786710f420b9c17c80171fe6139464441338026172c038810ba48a03de3f881ba810f)))) (q (q (ReplayFast.packedGroup 6 0x945c582730736077461c86750f42020436a8ed518a50b0e0128f6b0eae042c87f85af0fee2ef446886a5058508f608590ff0026172c03892450fe21b0a085c071248a1fc40128f6b07c2018464e810b0e7613f43ab84010b962b0c3d686c30759042e0128f6b05c2467c2d78071248a1fc41f08061193a042c5618ad320be08f420083ad082a3e747ef8460847b042c56980251ed60b848cf85af00e249143f883ed0f7a061c7ef8462821708f408542e187c201c492287f1188209cc04a820725921e82103c4151a31042e1f08071248a1fc46208061193a2e2c13982070e7a2a0c4cb91030efe3f946758c61082a042c5ed87a11e2221742bf8ae50e55042e0128f6b00e249141398b8b07c2081c39e8a830efe255c4cb87f1188233ac8bf919f0b5e19c41f687bd0c96195430e86ef0b962c8408592b0840f09ac2828071248a1fc40308c9d07c210049618c41171609cc1f48bd522561cdc20a87a11056018c49541d9a54605320ebc4d50a3d05de34e90a882df1a846ee410b804a3dac2d780530a5212cc25b816f074a042c07380e300fa093c1928dee82df01c4282899712ae49145c590a72171042e0128f6b0b5e34dc0f9930b00f9009608590ff09de0184885816f00e249141f08c9d17164b0c012807f082a1cdc282402587c201c4922910b0fe2042c87f8c4109de01840b78c9d099e4b0c01285d304e61e8402d83ed0f7a195432c85cb233e1a4c34a861108d237d417082f1249d009608590ff004a13bc030910b02de01c492287f107c232745c5827320de180c2628ee30f6a38ec93d8a4f0562443c609884518b6342c55a80c510ea201429c84a90939042e01284ef00c2442c0b78071248a1fc41f08c9d04e6004c2e5810b233e1fdc0ec906f0c0613143da927b15fa0ac462d8bc702ee15c406286890fb61e840ff840507da075c1cd845e83b31204085c0130b96442c038810a804b13bc030910b02de01c492287f107c2327413982f303b217ec10390ff0026172c3088615233e493c3278025187219d41cd81dd0f7a19c433c83ed078a1e84158c72705f21c8a103c061193a0f8488584ef02de01c492287f105e64b0c5c58273099e0e2462082b10f7a0b5c1f687a100fe105421b87cd040e19c48bf924f1da2467a158c071248a442c3f884ef00c205bc17981d906aa0ac432c87770f061854103924e86ab442c1f084ef00c205bc64e8071248a1fc417984cf06aa172c3dd8c4107124b0c2e9919f1e86493c1cd82f122561a4c1a1c41525350bce2778061221605bc03892450fe20f8464e8b8b20de180c26285b30b6a16dc2e5801324f64b0c5b1872721fe0be481984cf108a1e0c6468c7b112e20bc94983ed10321ef4026839b068507660ec82f3071243fc00985cb0c9e12065e6919e871301c4922910b0fe213bc030816f21720e143d983e1193a09cc92384cf17363e0c7aa92c505a649fa179c1d90f76174c3d982e105e6447c1c490ff0026172c327862d233e11e61de840516ad0e2688f8071248a442c3f884ef00c205bc8958c9d07c24b0c5c584cf20e6140c2058f3325363442179c4ef00c2442c0b7807105c2076432583e1193a0bcc87f84cf06aa172c27e923d0ce21a548ad82f10ffe4adc21d924f021a0dd21aac071248a1fc413986550c52105c3e684150f410bce009914d0b96193c8cf42f1a216183c03892450f761fc4277806102de44ac64e83e125862e2c26787c90f12440c3e68783082a081c1a181d703162ea2170d10b047b01c46519244840f0f842778061221605bc64e8071248a1fc41cd84cf2586183c5c58273133e2a0c56788970dea21bc20a81d10f9a350c23041d980e2491488580738fe21ef4038924507d21412038d10b00e60f840308c9d171609cc038919f040e19c40ec80130ff2172c3ed808700822dfc83741d9840e07642c3807307c201c48cf806104e643fc178903283b3081c33881d900c232741f0823d1b2a3dac5b1872320de12ec17042f196e21a0c3d08d210a090b8692786150be1081e17083e1047a36547b58061193a43fc267807307c208f46ca8071233e3dac3048cc121fe0ac40308c9d25862e2c1038c0685c301cc11e8071233e3dac304806100261fe42e5864f0d9a16643d187a906521d62103c1d9249e01cc1f0823d00e2467c7b587cd1a3610140d990b919860e8c6f2906e83b3018464e83e1047a36540398071233e3dac30492c317160bc43bb82f3040e43fc0ec8cc10f9a301c170840512123e7461e90b90da635dc2cc84fd08ee1e8c3d383cb064e0c8423c89550581076603983e1047a3654038919f1ed61824178820721fe1ddc1798061193a4b0c5c586770d06172c60384fd0cb207643de86d5031216643d3832915862b4c5d4420780e601c411e8f6b07c236548cf860905e21ddc179878304e6004c3fc85cb040e19c433c9291223e1b1493f87db080a10d485c8389048a2d9a103c07300e2467c009823d1ed618246bb87bd0ff21b342cc820725222f2a179d19f07c2018464e84cf0986166c87f87230026161c6bb86cc85e3018464e83e1047a36540398071233e3dac30492c317162a0c3bf82b121fe004c2e5864f0f7a0bcc178808d0cea3d4a179ca8300e60f8411e8d9500e2467c7b582b121fe004c2e5864f0f7a0f543fc90d1223a2b0c85c832918bd) (q (ReplayFast.packedGroup 6 0x10dc3fb832f1c02164c00986290fe228d451985b30f6a1bec51c4629802629bc53085b30f6a1bec542461b886e0f7c197860b0c52186a33fc037142a101c93546298fee1dbc14e895d0775186e54987f11479182e21b85fd8fee164a2dfc40519c110de21b85bf14e90a8648d8963032a4a645af82a102aa2baa21bc0130bfa18043f7891b12c6463c3f08195086e2a4c3be91ed0aea3384202929916be0a840aa815724ad10de2fe87ef231e1f8421b460194de1fbc53345fd8b7e004c1ef8d630f7917de38387630bed17b63168dcb040a43322dfc013032a0f7c19785ed14de241c53387610fde34843de87830eee15945678827104621bc435883b0b7e1fe4240838f068e2ed417945bf8b7e01c22f6c5ed0fc2463c2fe87ef00e210de3eb8f6316fe10da2fec5ed231e29ec3b089db0652242c4a987e1032a0f7c19780710f061e046658cd90f523fc43ab8753200a0dfc53b877115da1b9414e821d0bef373c1e045ed802606541ef832f0f7a1e0c58785651b5219544a9890b104617b42fb8a368bdb0f7c197838f0bda2f822fbc90b12a6332c506837f11f217b672188008bcf0b548478572886f10dc3ea45bf8fae1014935459da0ee363428744378fae10140e592990a1e0a7421b4597982a102c5af81810aca1f9c19781010f6a1b04316865a832b268c05680ab07be165c0ca8983071e118a0cac05f00b60204041805d00fe49f4197859707be1ef432580250ec225cc2ce89930c9e263c35b8d41032a1b2c763876f053a0c0c1dd8bb1083625ea0cac993015602bc1ef817b0a8616fc4c5867d032916fe04f83b11a0e3544322807702a63ca4663836d12f516763fe8083010201fc02f805b00ba33643b7853b0ea60a744c78c4b07821be431687b48b2f1f843f187f10fde26ac4c189930b273d1c217457f8fde2c3a21ac39306fe0e544b9897b12de0ca421a8c868ae71c4477c456b8026253a248c48f0921154638e80168a771d4c27e45398eaa2e1a29acd33039914be0bd850f0c8514b637f8f74833b2044411884d101212347b94165833e06740b2854b01a91416086837504be141400b451f8cc205c495245058c3205ba09bc185031204da1b6c3a1181e0dbc68389b506da17e2281c53d0ae513ce11d876e89a31e0490044c383de22ca24cc3cb087a10ec00b44978146027c35f40f381e603bc55b44878c1630ba0e8c41503a22e5a240ca350c9e2902234c0e70ba110de2c9877487c30fbc16a8f18878b30ec6fb8595136a37921d6c10d02de37dc607869d002d0e263d6882b1f1a3b7a1b1cdb70af50d56339867d0a5d0d4e0098a4285e70374004910485c313143028d9c859f1314518423ba5d63ffc3d341aba31a1ef2078d0811702319a05bc64f24d1008e4ff89cd13fa008c4fc89e9136227b492187f1127a27ac05b89f3002628041708ca7165219c461940b793da27f411f897711de02dc4f8860701ea16cc2f182f1126902de4f689fd0fe202dc33880f11652280205bc9fd016e03ac3a2823f03560d743d88b170e4d06ae20287df154102de4f6823f06c6101455080f10fbd008e4fe89b113d227b492189cd12ee23bc49b802313fe1fc405b89f1035628045d9906120e62ca445687ad16b64b147e1867113ea2c94075835f06c61ecc19c823b104a2ad44268acf100a056c329852d0c6d06ae4f489ed248626c44fe802313fe02dc4f881ab13d63c9403680eb165d06ae4f689b113fa008c4ff89e9248602dc4f880f1059e03ac0d542cf9f322b6c7678016835727b44fe89ff016e27c40788f990fbe2b6c202801706c608d46a340f18ce21a7c4fa864f187102de30380f50b66178c2fb85231f9e12ec33889f5140202dc2028f84816f03d41b182350e71008e4f489ed248627344f980b713d226c407a89fd0c0e004c50082e113da1fac5d9897711de24dc64b906106c61ecc19c823505f22d3c65f85e3156a12ec40287331cf2008c4f740b793fa27344f489ed248627cc0098a010fd62ecc4d88977126e27c469c81ab01e227d467b8e0d016e27ba078c69516de03ac5fa835f0022329205bc04b03ba3b4c09a813708be31cc18780ed01e2062441280b6835727344fe89ed13e6004c50087eb13e227a492182e117661c644d88977126e17ec0d5875b1c1a27bc02582cf03ba3b4c09a8c73061e03c444e42cf93e627c44fe89ed002628043f589e912ee24dc4fa86950ede49bc6528d851a3a3e242c38692835717ec4f889fd13e6004c50087eb0e3227a492189cd12ee23bc49b89fb0f221e3c70689ef00961d3c3e682cf03563e34409869311360774268813708be16748df42e18f7e2ecc58489ec84e71954411423d9d461a9207bc071150d01ce4f087d880e3442c012c0f7021643fc012860d0c0e467c5e6906e804b03dc11e810b21fe004c2e580251ed60f8413982e1233e16bc3fb861d00e2192c37685bf0d4a41bc173868505e21e82038c07100e64912178c5b30d1203cc2f040f7804a3dac927862100e249143f880f715a6042c87f80251ed60bc48cf85af0fee14141f48bd50c961bdc0e7909108c50bc60389245021643fc00985cb0c9e32bc28242c3834e42a41a9801681ef01c4922810b21fe004c2e582c301ee467a170c10b21fe004c2e5864f00e2491461c8679021643fc00985cb0c9e08f403892450fe2) (ReplayFast.packedGroup 6 0x179c2c980070f6905760a5802b07be1ef42b282d5032a054c0028085102221e441e811f08aa0cbc20d80590bce0e7c553408587be0cbc1d881790cb2060475d8a7b077a0ddc3fe81f7080a0ab2002c15308aa052c1ef832f0fc61ef4002865903023aec1a583bd219a0ddc0378405040a0ca4363867f12a6379452c82a114e900163f183df0f7a15940a582d50056065419788111046209c426885b10d60b34080826b0bce1ed40028273000e002410283bb0782107c0ae400782960b541ef87bd0aca0654015882710d6208c42d8811109a0cbc11487772426032c0ae808b035e17da002c005010a001c4a982290afe1ddc1d542cd8fc61b041a5841c85430b5401587770e22484c3da886b0b6e16d4407415387be0a8487b8153020209ac17982cd161e254c13942cd87be43dc3de810104d615940a582d50056065419789bd14ce0e5468b8e0b1022208c166884d10b61ddc1148f6106350bce15090f700e21d6c3138153020209ac1ef87bd0aca052c16a802b032a0cbc1b689b3068e3aec40888270bce20f443587b505e60304166436d854243dc1ef87bd0c9601c4623875b02a6040429d8627065215940a582d50056085c0ca832f07420a4c12780b9059a24bc4df89c11a420874388882310121ed42da89bb02260db2166c3df0f7a15940a582d50056065419783951a2e20444138e751cb22134435821d24263d840ae4153854243dc1ef87bd0aca052c16a802b042e11e40ca832f1b5229ec31382af1a42209c43582cd13c6179c19487b50d6628541d08293049e2a14885821d0eee311c90980b902a51ace0a5802b07be1ef42b282d5032a204442683b1198e032c0ae8c051ae90b3613591ea8543052c150865d05420b3480989e289a300ac40888230bce213440487b50b720572150c2cd05421b041ef87e30f7a0d2c26885099d761072268c7fd06ee26cc36c806e883b0cbc0ca814b00560f7c3de85650bce1ed416a882710d61b0473a82730c5a001c35992128697052c3f182d507be1ef42b2802b032a1d8402c839316be3aec72c86df0d950b36360814b005606541ef832f06961f8c3de856505aa0b343b0805907263aec77b8e58859b1f8c166892f135e09cc29d89bc84e7052c16a83df0f7a159401581950b2609ca166c14b0fc60b541ef87bd0aca00ac0ca832f072a345c1668e75104602242c9434b829600ac0ca83df065e258c1578a6f0696278c3a98a85151a089410e86e50df21ed43c08dcb1b9e21a43bb9212869719740a542af8a76462c54242a18ffa169c7f186c1069613444b185750f6e0abc537841d02aa0a843c08a84883b052c015819507be0cbc1de90cd0f8a107c20e82050a1218ca150c14b05aa258c0158195054113464b18575029600ac0ca83df0f7a159416a82af14de1954150cdd50542396411187a90652278a1a5c575029600ac0ca83df0fc61ef42b282d5055e0b3449789bd0752195472c88230446164a166c14b0fc60b541ef87bd0aca1cec0158195065e0e5468b8e751d1a107c02c8dd5083a179c96189330ea6312a157cd4100e1052e23c832f07be32441a580d7059a1b5c54d819502962854663837d02fa02f4542802901ba20ec268414b865e11e41ef8c910696035c16686d7150a445486287e106ee0abc4f18391138e07dc4d4814b0212005c2d384390dc5052e0a3814b0c4635a2371c1f715450abe23c832f07be32441a580d7059a1b5c88a90c50fc20ca415787a48dbf18b473a46d9865226d424281ef129a005c02b9266855f0ca439d853b0ea61ddc5378a8d15261be43da87170b66129c530861102de174481d8c350ede169c15780168daf445486287e107260e543f1806f22ca272c1948dfb0f4a14ec3a988bd15122e4c54846cb865e1ed402c876325311b1e1c9806f06fe28345028ca113651ab6194867f8ffa321a2f6c11301a90b3619783df06961ef40c585650052324423c819500e217b406082cd01ba0e541be838d07222a6c5428a15147e278c3c181531c6e43320a9c811109a192c0a9862d1cea057453786c10346311c3228e29153e143c3658113181d0b361ef87bd0aca11e40ca832f106e20f442388110f060b347588a890782107c316815c8bdb0cbc1ef834b0f7a062c2b28029192206543da85ed072a03644b18f39150917b619787b500e21d6c1ef834b0f7a062c2b28029192206542f68a8512ae39641c99199059a01bc46d83c1150202f43828703101917b61ef87bd031615940148195065e1e0c2f6460b8d8239d22f6c811104e20f443582f28b270f7c3de86550aca065419785ed0b2517de77d92988b27179c3da43a9832a0f7c3de8655075215940ca83df065e17dc2f687b488f3182c03884790d5a10dc3fb867e88f31ab423c83df0b261ef42b28195065e0e3c3da8b031d760f847218e590d671d6c03846ad88f20f7c2c987bd0aca10dc3fb8013032a0cbc47d8943146a1ed42fb8a3d0ede0a743568ae107751ab619784370fee11e43da86a50d5a1f5a2fbc7090efe17da356c40525323b1c3b18a3c88f30f7c2c987bd086e004c19786ad146a16cc316847914651ab62c984370fee380421b86c100261ab41ef87bd0aca0654197838f17c22c0c75d82d51cea208c2d9894b0bd91ab653785b314c11aa637c8a5a8c5329bc3f88a348c37187c4e045938c36))) (q (q (ReplayFast.packedGroup 6 0x2d610189730df23f044cd40ad815203444c987e313561f8470040a9840625cc05487530e6202a605a82f3015a261c054860f12de17ec164827513250c262d3801684eb080c4b983a703ee0ca41e382e120ce09d44d342e18cd6389205ac0ad130e02a4307896f0592264c002897b080a080c4b98ca11306104420389ab037625fa054c07f01020174041805b00be312c05689870e8602bc054829d0a0212ec170898b0592264c002897b040625cc055927d016a19c434f8611135617d40758b290f9a04d44c18405194225ba170c0ad130e180c2e9820312e602a4041808100fe017c02d80af00ba49f43a489610a0212ec4a242c9855a02b44c386091b8a19c44cb80b5931602b44c3829d015202ac05787490a0212ec2f88615016a17e2156c5ff05c2371207ad07d002d02b605680d11326080c4b9894d040902b607a89830592264c18d86b71356080c4b98757053a02b40558461080a0ab430685ff12de262c02982c3063e22fc18442ad93260ab44d3431b800a25ec20882cc8593260c4d3800512f60a7405680ab08c2368c202841112fe26ac3fb8ca9185509ce33889a71326193c36840f5840625cc157896f053a02a405580f501d609cc09a40f5840625cc157896f015602bc18d899305921b4c07a8671160a262a18dc203129a25ca157c329055d09ce164827285e7260c166c29d25e10b26101897306521824306898712de0abe1d38dee84e725344c94195813201f207ac00512f60a7405480ab01e900160ca8005040b08144c14195800a260c4bb829d04e6269a068c7ef134d02d607580d0800b02d44d58195132625dc0028429055d00161018973074225dc4d387fd040625cc002897f065211fc83385ad186902d60ca8993040625cc4bb87fb016a1a9494882af92fe001c4d34195934e080c4b983a112ee0a7405480ab055e25bc306819512fe378409a42af8fde02ac05782cd055e26ac16486d285c319cc33e86b6853b0a744c1838f12ed0a764d3897706fe25ec1ca896f053a264c3f782af13560b2414e899312ee0e544b7837f12f61fbc6e282cd840625cc30482cd0eae261a166c20312e617fc304898b076a261a164c6710cfa380a157c20312e60ca43df87f918be1adc1ea8b0e855b1fbc3278b52853b0a744bd837f12ed0a76156829d12dd0ab6156837712ee0e3c4c1820312e6020c040807f00be016c02e83290ffa32841e38435080a10a41ea89ab12fe1e9419787530a7649f4625898f0df2370c1de862f0f990ab64bb838f13061f8421a89ab05431f8c4d3429d872a25da145c323049e47c2101c9a304060e4c4bb420380fe020402e808300b6017c1018c4b13461d141358e2c84eb25dc003897e84e70fa48954239a4fe269c3bb8996840b1fc44d340f581ea04d2101c9770106020403f805f00b6017493e82030e6208d411180ad015209d41c989a2840725dc4d1873b257d057654e91471931056695180d482af3b3411c8b8d0b0a13320aac6e71869052e7a880168283050432a8653104d05063de83ed0f02209a080c4c501ea0df40668cbb1cf20b845e78140810b162c250400788f2021454d80071cf6279a003c47904d604040038155218a1072003c10104d611e40428a9b029600ac0ca83df065e29fc88a857f0f7a0b542b288110bce21343da8157000e0024102820282ab11e4042832902022a6c0a58195065e1ff40aa839522ca272c35684050f4a4a645af853b040a0b24539815902b9055623c8085151211e404283df02960cbc1a38155017a1ff41948101032a089410e815d0f4905561ef832f020211e4042814b032a0ef48668405040a0b240aa4181894e17420aec96b005614ec3a9815d14e5055665089cb1c1625ac015815514e6404c3a9815d95122a443728e3882ab14ec80941538c3a398a080c479010a0f7c19781010fc2431488a832902a60d1c5f3817d13960ee41de415388f2021408090c5065244543f08a9b072a45944e586ad080a2d7c3d281550a7629ca080c479010a2a6c1ef832f0f7a1b140c08ebb14fe0ef41ca921f22ca101435689ca810b05740a983df08f2021486287bd20ea36c4080834b0a1105760a983df08f2021486287bd02960cbc1d8826b02ba060475d83bd219a0ddc1ca8aab071e101410289b71286379451982a12371057623c8085218a0f7c3de856502960b540158195065e20442f3884d0f6a055c20f840b128609cc00380090635055e1ef87bd02964a645af82050c5a001a0a9c479010a43141ef87bd0aca052c16a802b032a0cbc51f840b25322d7c1028181104e204446188b702a61ed4316800704d6165a0a9c2d50e221d8c3c2408588f2054c00280850fc244540ae815715090806330883482af07dc4f18383080a2d7c194814b0402055c0aa8a6f055e1e92100c40525320a745af832f01961ed437d820082af052c0fb89e30706101494c82c9040a2d7c23c8963032a0cbc1d881570516068c156428b83ee278c1c18307074e0ca422987a506d60a2c30f814e82af278c1d3814b042e0ca44b18195065e0a4c1578a6f02ae0ab63c084d082bb052c002865c810b00144b18153029600ac0ca83df0f7a0b542b2808502ba4a6410282ad04d6088c72c814b00560f7c3de856505aa065423c83a90c1647aa156c3df0f7a15940a582d5005606544118963065e) (ReplayFast.packedGroup 6 0x25c91740618026147c0b3805f004205c43ff8079080a072c21e8645251a2c8c14785c10be2018427e80712362438a030c01300c101e60b8809f1e3e0f3491781650805017e28f8171002601e40a38645251a192c78f82b5038e10f4216805f0ada0f542e085f30f7a18ea0bdca9b1512435c548414780f2072c0e48097a2a61cac0bd407981424b7c0e5915302f605c41e98bff0422084c8638d330a3e02842a78d4d0ace01e4239846f0f5101e6050854f1a9a1aac2b38079028e025c2e8862508ee0b9439c41478142153c6a68567039206fc28885d1028e18846b4809b08ed1446050854f1a9a159c0e481bf0d56171c0a7851108ef13f423b45118e721cc428884e680c3018431d472b82e20f3478f85432492059403e471d8efe1df411c471194f629848758673002629ba384c6390c6a10d43288272881336a43de43c19b5e278c7d88a14870f1ec41c384090782347416445718ae2178a01fc7e5007d1bd617982c88dd329ac5e38a468dcf27c42d989f28d531aa452e4141859a08e2041c2ad047100e601c8082800b00140a04101800a0402371c0051cb11b7e0028dbc833b00e4002819c8bb700e400285da81e700e400280f28db300e40028f9e8daf00e400288b0871300e400283888d97001401c8c848d6f00e400288848d67001401c88968d5b00e40028ac88703001401c83808957001401c84aa8b0700142c14513800a00e42894693800a00e4729451d8072001428e467f807200147f0440980720014204433b800a00e419d466b800a00e439b465d800a00e4424462f807200143ce4019800a0062053c039000a029a316c00523fd05a6002816882bf00e4002815e8c17001487041ff800a07fa2fbc0391805179e01c91b28b7f00147034597800a00e485343f3800a0fca2c9c03922ed161e01c89708ad7001401c86928ab7001401c917e8a77001401c92928a73001401c8d7a8a6b001401c8eb88a1300e479e4501807200147c644ff8072001470744d1800a417223dc039000a3f6a23cc00500724122229c039000a36d221ac0391b95107600280391e69106601c8f52814b001401c80a4878300e460043bd800a30b2115c00504550ee60028c82876b00e471943ab8072001475643a9800a00e46ea4383800a39d21b6c039000a33ba1b5c03918990d5601c8eaa869700e40028dbe8647001401c8dd8863700e40028e7e801f00e4007430780722012179c03910110b3601c8acc859700e40028ab4859300e4002882e855b001401c882a854300e40028812853b00e40028824812300e4002809084f300144084275800a209a034c00500d109ce002882284d300145674239800a2f6a102c00518f5080e0028039104108060028ab883cf28dc1aa8a3283871d1c5b14163a62237f44ee4105800a00e430184c5167102d653b9017151902be3aa8b4081331fe45bf81e68113001401c8335158235d420d870b1eaa3e0c2c38dbf0122031c061886b0f6a331c1e182cb0ed100fe01c8417198211ea01ec3bb078605fc742403b83ee316201cc0390076258c04c895b126e0e4c1bf89330a7224ea01cc0390076252c04c8e0d12b500e601c895312c617fc0574039807e24cc4b1803d0072255c3a5827b061600ec08289430132256c3a88b1c807f00ec082894d128500ee4a38963007200fc4ab8749126e00ec4a986090a0216640e180b502c500ee4a389370076252c4ab8105128602644ad8089199e1d4c0b1c9330446058a044c947126e00ec4a580890b5a184408289430ffa02644ad85f10be6138c25c8201106a1bc42e881f507b5080604485ad040625ac4b389630cc240bc3b6810a81130814308810512861ff48e68afb002d00ee002896312ae1d244b381051286022401c803b11ae00fc301850109fe02bc2f185e50ab616844a987b30b6619c445387fd0f06253c5678201125e0e5468b4205813224fc4ad4203820a250c04c895b1d321a7c47b81e78fba005a0e1c1051286258c01e80390f4e0c2c194893304f60e4c49b416392c600f401c874f072609e2082c963020a24ec1c28419126d04164b1810512660e644b189570e963bb449b41058132236c4ad40d18c96305205ac0990ea6256a057c03b007e17947e8867d0ad625aa056c69d1da102ae2cc85008133258c04c873d12ad02a600287e50c9e1ef4318863305ae15640bf8e58813300f401f8b8d12ad020e19b9238810326844fa407f857a0ad40b681630a8201f202fc09f014212640e1405da00e1db2013c005004e3a24028405b800a009c01c8ad0800b268c0028205000a016c068899280b7016c4d580050fc202a402e83070209017600287e100b61f5c4d5405b85420016002805d00be01fc040808300b608e2002c29d015208d4002897b0156260c05680a9013200146c78f5104d102ae14e80a9046a02640028c2312f632b489582cd15be25fa04cc29d015208d4002897b015602bc04c8983195a0c6c166897f13561adc20281bb04e61f7a04cc0a9046a00144bd829d013202b64bf899516ce16fc4d54099840625cc3a9832903d21cbc054825104aa4094833807d015a264c156898b175a422c04c842d03ce403c29a40ad8ffa07d43d588b3061102a602e805f00fe0204041805b24fa02a4002897b01a2264c4d387e313561adc0dd897f066a02d417a80ad1315)) (q (ReplayFast.packedGroup 6 0x236430489c3032e293205aca8d04d6417c540845520ca02d454785650716088c325891307d21e0c1a28f19069a1ecc19883330e2e035c0c584a7095609cc2e8883b05e617ec06e84a909162934281861314ee29746a789410bbe0c3c18d40b588aa1fac05a81bb152111962328d0e8a071874540822309de0e5448987830f020a6465c849f04d201a411c8a3b0a12217c43788930e2e12bc0068491065a28447828bd1259e2a42272c1fd0a16005a25ec3291835115e4ca823701110ff62db820086cf1eb476b82ac86773f7419d4359a57a0d62192c0bb06bd0c7615d851a85cb1dbc7ff87a8829f07b4084814e85b7210433a8679059603fc760407399522dfc0d3807285733e2c0d340338fbe00cc27290af0bf10aae33b87cd082e025431981af0d6d0a5e05e817d02b50a2e0d286d0846305b41e6422d8f5a105c16541e5849e18fa0ecc5010471069658082ad25b1068625787168333072c4ce419185ea298a0c7c303055506060c981c0829b06cc35b413f89be3352091c0e31a4e053202fc0e700bd045e06b8180804b1ec419883330e2e003c9594011812e25b400885ff0bf62aa46798a7504461d2c1c9826b1216047c277844f004a045c14c87830f0234ac13a82690245045e8c791150ede332c08b845714ed048e43988171db9045e3a8853f15e9025e0108025089d02163ab812280430084227405f874e1432010c05f002217fc2fd8aa913b6025c679805312da02142e880e700fa045c0108a770eaa048e2d58528804300842d1850280431c6401084ed023b1d5c0d241178ba2039c03e8a750462038c2a084a505ba12ec53b873d022e08d45c6411781ae045c0298190822f0ddc1d383a5146e23a4506408580be00442ff85fb1552276c04b896d19e612dc259807d01ce021408b8053023a048c0a4411d823a048e0cc80071445047631d8d3721b604741d381a1038e2d0c1fe411781ce05e453a80531216047c11880b9022e02bc53b86f902462834196818f245604fc69b81a1074e0f5451b87b50b6a179a09fc053027e06463ab8296831f05240c780d482470e949518370810b33cc02f8aa9096e01f407384b3002217fc2fd89db14ea014c4b68085022e02bc29283a503b1045e07381e52006045a042c2350bfe09441278a77141a1cf4196837f06c217545c6405f802217fc4ed844f004a2aa43ab805f00f633cc55480530bf61db481781a5010a149a02fc07b012e33cc55480530bf60ae4091805f1b4a352202fc5fb155233cc04b807b0572048c0098e8b089e25b400885ff0a5e152c16d83250322038c1168e09153e371c02f83fc83230c9415c807700a6242c1458a0d032209942ed8a3685b702bc02f819b800e0962091c1230a5e153c42b84a30349048e0298be91b4a2a94321409799e6025c1d380110bfe28dc325896d178a113a04bccf31552014c2fd8097024601f425b856f0eae14a2091c19b19e62aa402985fb0eae048c26d827e824700442ff8aa919e61d5c53a805302460b6c10b85fb14ee1be439e844f05ca338c02981a517d213b4565919e833717ec5548cf3012e014c2e68f3682471d5c192829a812f039c0cd8d36802333cc55485fb002225b4531811f14120cb41bf812313ae296c18e84bd044623e40c4809707d20d9a25eca5b14ba1aa411f873286cf28cc3a589030ea21cc4460823514ca09dc9678781062a06e613a887282472824196837f0a2e048c06b8a63097a28cc1a482170eae0d9a091ca5b14c606e452e877714be1d5c0d284bb196a08d4444812283731d540d284d70371145e2e784a714b6145c52e86a90e7a1c5c10b86988e670dfc39e832d0e4e435c1ae80cd1a3a16140d98e5d0e57210c16446999412298c03881230a4b308c3b7412394c61d5c029837f201a240c157812314660c2c1f485db08c6117453281cf080a1f7c08b8da505c5145e3ab84b303731cc412a82510eaa014c26d8017200605240dc80d489b7136c27dc5a50a4d0c7661289d6802333cc55485fb002225b44eb839314b6298c3a58223000e287c3bb8a5f053228cc1d18cb320c63d446c7801710ce098a14cc3e9069a3c6406b8717094e145a008caa90eae0042145c3a5029a3cdc14592a2802300446798aa90bf613ec09e4011802233cc55485fb01ce18ec0f8896d1466421c531863d17a904f602983a503fa005c1298299063a0c0409e8f3689f733cc5548053074a17ec69e810917ba24b40a68a5d046a093c52d80e309663f54292401199e62aa402983a50bf61a6415c926703fa004400b82df82122aba0fec053074a07f403e8be909660b7c1278447a546111a16fc29705be0a620fec4b70b4614a2008caa9057217ec679869900a60e94008801709f607f2008ccf300262994481801103d6287c519840b12da19ac53146b19b4a0b8c28781bf029d1a6633480e70c76063c0f286451c52143a31dc3a51a6d18963148a7086f7088c196837b0689130e61a85a70b5a130c00b45c78cb2020a2e0c77714d115b6051809f0a1d147e1648861048d08be3d9822e8a231d448ee44778d6242a21b4c0a325ed0b9603d8698851f0da406a4211907609ca019c4450065059e6c28a0082cb039c0d0414794c6184453e4097843e0fbc47c40799382181c52d4061952627ec1bf8a128023017c0108171013e059c030842d0022) (ReplayFast.packedGroup 6 0x27cc1f48c150aca236c1c192ad13b1002e538842b146a29bc01a800b148e1d243c187eb0d82241c53586f90f02133c5b880cf07aa1ef40368383082a062c16582ad10fe21b41dd8c2113e5033e5388a6b14de00d40058a470e922dc437c84cf0f0210ac51a8783047a28843f5810b0d82241c09287bd00da0e0c202841502f2140c1e582cb055a0c2c15a887f10da01f41dd85ad04d61d643d340af94e210ac0678a3480db0b4c96285650705002e2158a3514de241c0058a7100da29cc2e4866b13e501b60368a710fee3dc4325842b0c5228d409287bc801729a40368a71006a29bc2158625069e02bc535861d09de28d436089070e7a1be40df87bd0f061e0432583831ee24b140c385030fee0bb45398401082a102c1648091111e21cc5d080f905321c5c257800b001a0cfc24841bf885629c451a812587d227ca057c0af11b629c43a885af085606fc53984f30217042c53740f9844627ca057c75101f210ac53881bf089602bc03840f994de10ac51a8a0b070a29a40368c2f14ae1c64360890701f227642728a710c5216bc0df8a730b9232fc3e58783258a2d6c3c087770f4e09e429c830b10aa388c74d846103c2049431741bf8b5e1fdc2eb40f98b5e29c407c8a730fee2ef461540f9885628d450580cf94de241c2ed89f280db10ac51a867101f2033c53981bf088229ac3a885af14de1fac24b806d1652282c30e86e11b1616544988017089a0dd41b78bdd038a0a3c07183ae888329a4537867114e210ac51a80cf14e61fac07c8b9914ae211420b84410e8a06fc01a861d13e6088c14c4441854222e4048887313e629c401a842b146a29bc0678a730d820fa453483bb8fd61ef43c087830cb60c4c28141bf94e200d4537842b146a033c53987eb01f2295c3388907148e180c5948845082e39c44f983e9037e29ac3748743098a2e643d785b70e4e081462a851e837f10ac51a80cf14e629bc3f58a470ce22ca450581bf0776101e46d89d8837f033c5398671085628d453787eb14e203e452b8b291416379c51087c9082e211424b806d137a187c2038575002e06fc0e281c90af6427a203c7190542233c3cc875b02150eee53780cf14e619c42158a350fd629c407c8a570e321f2420b88451d860a8446785c10f3108f62e789f2819f29c4215862914de28d411e8a0b070a1a9403680cf060306ec51040cf880e033a11ec7f7047903e6537869f14e610ac51a87eb0ce203e45948a0a819f0cd41ec8cad1b460eec11a80ce81f303e40e9806d060229bc852837513b2097c2e6430181f217bc3b28a6881f329c4537869f14e610ac51a87eb0d3a074c03686710f9a172439680f903020aec0384181893203ee0c083d281f31a7c5398a6f085628d43f5806d03a619c43e685c90e5a1a74852837506de0ebc11a825f0606186453584990bea30246a686eb14d901b635e830108da1f4c0368f31148d01b653786bd08da1f4c34f8a5714d21104510844514160cd42158a35070a0c042028671120e13bc3a48603195a430c73887a500da27643a98a6b0dd23984262860b048617dc2be8e9e80db10ac51a8a6f070a288403680f901f6430c65686c1120e08dc166884f14e218a41ec92c503c2117a3b2ca6f0e961cf44ec857914d51d8e2db87b48e8f3a840984733865a3d52215ca7100e227cc538842b000e288439981958796339c0ca876c8e6f01fc3b647359a5201f2399ca7113e61ccc2d690670c751cce1ea8a71006a1ff42158a6f13e61b0448387a906520c844ec8c2b14e61f8c3de80071442419c2a98a6904461e0c6958382832b0f3403fc2bb056a01fc00b853d120a0652235c2bb056a29bc0d186a3002e282c29e8905032a4a3a215c9f314e210ac2d381030c7510ae2358c34820710ac081446b88d60c044f985a7002e10b431d8a7088d711ac18086bd8d4a11b65398671080a29bc5a88a7088d70c9c235846d20761bca272ca6f0e9629a216fc78104d107ae64d8288829b1be420086b2806b0ddc53789f3071e0e4c1bf839513b226f435e8a0b146a27cc01a862100be05340f5413d8c42017c0a6813c83d718843ab84e4829b07ac16f4035941628d401a8a6714de291c3008a0b146a001c5108f4514ae1ccc5398dad17060254661841702991cce2148ce08d7b29bc1ca89bd06fe282c1c989d9071e28d40038a21085232821d6c61f07591a660e98ed0806b29ac01a863b800e28822ffc329078d103e20782ca8bab06041e545cf800e29c22e6c74514d516ae43683128b471cf4534456f94d23f7452386fd0e2e122c52b85b50bf618743108a67114234343388dad069e29bc35e8f4117c22882250c783120e3c641a683450f7a035c3d9832d0662192c2b28a0b070608e436082cd0ade1c5c250848b14ae177c3388f411b5915be537874b0e7a276446d8a6a89431c5c7ee84a71ef6291a142cb4d13e104460e48110815f16bc3a887a30ffa1e9c30e8f51204a1db41958731015e219c142891d094214a22a7cc4f1c421ada01fcc4f007d049e093853a8a7f1bec17a452f8c9e372404345258df22e34158851e8a37194c45d4117822e0d321aaccc10d9a1ef41aa855f09a1145e122840d06b9143620781a908bd140e1f6922c87170e7470e40bb870a0cb41a385611916353c13980bb15610c6e1c284111e2a2ca2187ca770c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x442c0dd8ccb1e8242cc0d3801725da219c39d8071150e119c4ff8a6314fa27948a08a4114a6436486084f10e2d007621f83750026007c109801c803f007c21f83750382098a00fc43f06de0dd400980a3013e09b41438b8f06063d041e583d308e6064c1d78d4d003e038c0e280131876185434f84e91f8e19bc28385d0849f272453e8c390ff229020e2c1bb0ad901de91780770ba9070621f836f06ea093c1418c6b03763d0485981a70382143a00ec01d07a607147a041c18b1e1e9a03bd22f058201dc0e0401d879600741e9446b8e6e1dba225c1bb11e2463a21dc2a1119d0a7e61c89c881df2a64531801121de177a028c2bb087645c201bca9904d62724520839b14c6181c48f8013001616cc01b918f14fa2ddc5e08c390ca2193417885e1196e430436980ef097615e45478bc7099200d42cf8bf3114a229c45482ad059a20e440e870504820a7c10680510662037a01bc34f0fee00dc50b4445886a08f2221ca4f0a491106009800a880f26e451c44038e12193431a4033857200ca0eac48d0aaa07521e7c18f217e0f3a1e4c19f080503ee10980fb19e10eee423823886cb3b5c116423d8ef209ca0dfc38f1eb103e62df878707f6076c4618415082631cc048403584d230a2005ca6f0016299c01a8a350fea27cc5388bd514de00d451a89f3071e29c40df8a6d14d208f451083e901f21efc00587ff14ce1fd448386590cae0c6c50585350f06081c20982390ab60ab43e4879314d60d2e46d8f51204a1db419582e50f4a1d44802433f871e1fd45ea86590cae1dfc29a8269040e104c092433587720ccc3b143258ac616fa161c0c7069508261238209001a2fb2147c0bf064902265ad8335011200241a5420388161fd478a8de6807b0a9c01e40f981f227ca007c00f106103e65388035146a29bc0058a670fea29cc0df820317aa196432b80f914de002c5338035146a1fd410183e917aa195c32c8a6d0b9e28841618f51051d0b0e537800b14ce00d451a87f517aa195c32c83e90b9e28844838f4114163ed405d428f94de1d0c38c800b14ce18242778035146a0e3c4838671034e295c3748e71098a1ebc3d985b70e4e0d1462a82d5028103e6537800b14ce00d451a87f5071e29b41f485cf144229cc4838a6b01f21db47a88a0b0a560cb44c680bb0a1a0b54202840d04ea09a43ef82cb119a19c40d3859b14ae13043cb8588840729b401a85cf1442291c1018a6b0ea2219c3b68f51167a1cbc22184d7205e35341dd42038016299c5378035146a1fd45368a471a42241c5ea865714d21e0c03488a304ea21cc139888f04720e3c1f485cf1442080c37c828f176a2e844de86c90c420a6410e8715067e295c7a882c2867f17dc1b287b5057b0ccc179428f94d2291c5378035146a0e3c1118e7d053212bc309856e8407168c53741bf8eb6172a01aca71006a1704536412584061a04165407f8d062b643e4403594e200d43c18a68806b27cc538800b0c0229bc01a833f14d60a3c092800714420f24539876d057a06fc3b7846b00fe3d443dd8a67080e34843ad8455120e09cc13a82690dc62184443844105960db429c857516ea382c20284251322073c25081cd044608740758249019911064f98a71001618045378035067e29ac147800714420f243b68a73082e36b47068a4709c21d244ec842b84464b3a15ec407067e29ac14789f314e2002c3008035024a001c51083c914ce34845398907189e1ef471082d707aa1db43b78269057a0b2c03f90990e66282a203ca710f0229a2101c2030f910a3e21581cb03460284338800b14e2180401a833f14d627cc22a8a6714de241c5348441000e28841478777044629b42038a730d6a1e043e692cf0f06348413a8873110e0c54212827711f208d41ea909b07750a3e4f98a71000e28844ec828f11e229ca147c9f314e2002c3008007144229a421581cb03460284338833f14d6299c48387bf0f021ad43c18d2104720a3c194875303d22eb483383ba888329a40058a71067e29ac4f98a6f0e92291c0038a2111e2383435a442b8ce2002c2038a730d7615d4534833f001629c430089f314ce241c3e687c905f61e0c3c08d2104ea23343bb8798880f29c44f9800711e228821ddcce7079a0f2c0b682bb13210e165cf8d46867f29c44f9863b0016180401a8a6f13e6299c48388f114e6348404a8a690f021e0c35982690d06346c7ce88a70f9a282c20281b3067e1b4c2cf8cc314ae3ddc4de813509ea012c65a8c7d13b10bde17b86b6867f002c5338a6f0c1a00447bb89bc81db03b427f430188423f4a04cc7f901323d1c0d340998ff22c9c04c42ed9e2e3d0415d81a6851f29b40058a6714de140463c401d832600720dfcd8f047a2882092c00b14ce29bc3048011185e291a085cf550a7103e607c8a2111e2002c5388a67146a27cc657810b0ce20ae452b8a6f0016004451a89f314e20fa401a8a67120e196432b812501d617843d985b70b6a0d143498406824b042c33882b914ae29bc0058011146a27cc53883e901f2288421f8601006a0dd412b89d914d2088c6108e65094103e600580f914e1042e0058a711e82288407cc43713e5002e0058a7313e6173c180400b801629a2067c2ad166614ea057c60f175101b63a7855f0ac635ca005c0af141610ac51a86c1120e29c401a87830016) (q (ReplayFast.packedGroup 6 0x1d6c32786550ca6358c217878312161cf437c8f131b1e09cc11c80b905e6231c05241c993fe193c4fa40858026002c0e081a900ee007c03981c900a618843b6875703ba15a404241dd8a9a40bc27d41c988aa463c0d58bd513e227d448089ee83574a1413641a79216004c00585b3069e3d043ef8a23080a0f64296833d077e117429282e9077100de009800b0b662f0401b855d139103ee22a918f01f629f45e0829e81f711543ad80fb121629d452c89bf0e7a1be42d981ab03920fb41f58a230f0208e457e82f11b1e211c1ff88c70172056c05285370c6d03ee22a80fb1206296c35489bb0e7a0e6c0ee8c390356467433c867507da0fac13982390daa20ec156803501be13d415840fb8ce630e447389c10df20ada062c1db0d9d0296264825f2451022e17980a51d9a022c3cd409d88aa463c34285b314fa2a1c4f286510c9a07ec7e886f9073213243da80c5014a06cc16985be80e711548c78a7705722a3a01ccab3027d007e0d380fb00e60ec400f809d04d6174c03b81c1035211548c7801300161d6c115845517e2004c0058215007229dc15ccb2d13f108564f48b2d141900e6009800b0f7e1d6c01c87bd0c9e19543298d63121627d43c18e43065a001413988cd057100e622a801300161efc3ad83d507d244d41f683eb11de3bfc3c0873d000a09cc46682b9066e00e410a862d0fbe3f74486847713dd0ae639e87b50a2e10d41218ced196a16143cd422b88aa2fc48c7891f14fa2a1c5478a1713fe1cf437c832d0f6a1b9482b85bb0a2e084c1f385bf233a15642b18717043a10d4183884b10e20b6c189840317d6056a109c5bb065a23e410e843510e22e840ed81dd0bcd069e0e081a900ee02740d3801e82670b4c09941a78eb609ac22a918f0026002c0d3891f145a29f45438a8f13fe0cbc1eb86f9071e0d1c3da86e520ae2f842dd821d086a0b344348871106e484c5d081dd1de5069e22a842e803f06a422a8a99239e007c4fe40fb813a3d0402881a6813b02747a881c1035203ec10989fd13fe07244f5421388aa463c91881ad953228b45438c1713c903ee009800b038206a407d864f246903ee53e8a23000e27d204ec077034e1f7c04e80fb002e071c0d6929f0eb106b604e81a908aa004c3b6902f00f6159c97b40fb80ee06a422a84d90b2216343ac87710f4e0b641b4409d834e1f7c07d809d121a06a422a876d204a084a04ec1a70fbe06a422a809d0fbe10140e081a90bf2043417681ac8427162c1b440fb80ee03ea0d6c9e3138e0e5c15c409d813a112207dc759034e4aa203bc2131b1e3d4403b8adb034e422c1158f41107e1ce203bc76d0a56070407d82130eda0d6477887391ea2363c160875304c23d0411a873b076214ac0e081a908aa463c009800b00220c0c48f8a7d150e298c5e08a5313ca16cc1cc86310c723d2c03b8deb0ca206b472883bb02b50d661098f511b1e1db40d484550026219c3a88d8b167a135c486902f1a9a08c2181c1c10022084c6c7846b1ea21db429581a908aa004c00582c10ea63bc439c82611e822e1433883d5035618f432a86530c9e358c2d98db3121629244fa87830c72030c7388f1302810b061ac872e84271db4295876f038206a422a918f00260dbc5fd8303042601ec817872f0ea609841c282c101f510be009800b241a15fc511843713e90e160d38f870fbd0dbe0e081a908aa463c0098fc105da2a645158da9168d0bb622a918f0583004c0059235241a48c42bf8d631446276c3b089f4857329ec54c8a2b18da271a141c15b0c6909b653e90c114c508ae7a88baf002d08560d387d319f106a60d48a3f013207040c041a98382004c005875b04da0a0c10a88fb147229048c78481057206a451d86f904560b0415b8a3285832f4c176422b8e7a1be447d801300161efc5028aab065a1ef41f883ef0f0208e413987b5118e10d41218ced171a161468e879a83530ae40e0821504da06a433881e71e821f7c5028aab080a2434196838483530ae40098283042a12040e0918f148223ec13683b100160b043d985b30b7628cc7068a310c1206ac1ea83f107de0bb411586cf140a2aac423876d0352056c29586348583004c14182150902318c00542b993da0856478826c82bf00441438b5d05722a3c5408a1114ba0dfc19687b51e26330405b86fd0f0208540af42b980222d7415c8a8714b6358c66080b70c6215645e38685006a1b3215ccb5d0df21ed41968a1714120ade3c08086850f40347d98ff115ee034a141c26d038223c451b426d84da02643fc81c10b3a3db2136c1c1002628dc240918f2462290212fc2b10f3507063fb87d70fee0702127c7571be107263f88b46838b180c262857083833b1c21741938026002c31e85b323b2193c53b8bc7149106063b6852b01f7004c0058a610b661c4454c8da90c61028e1798870803f004c0038a2b0376112c204401d80e2007400f81bb01d610fc009800b123e2a6454a8a8708ce27fc53e8a8f0e7a03ec051826d03021fe47a082b7148219c42b6838f022604342f5848906c627245bb824f0c1a192c328864d0ba21dec09884a70472036438b821d059903ee00e81bb01d63d0403bca990026002c33881a7002236cc531401f837610fc0098f4103920ae42b6850f00ee03ec92a401d887e004c0058375046a0074226825704be) (ReplayFast.packedGroup 6 0x64a0dac01317e227b47528395003628ec6d889b7059e3bbc30187430d8206f452181b50f5e100415880cf085f1a446558cc2836b180c3a18bc718b63e9c0da80cf0f2a44f439441bd8882007c2d981bb03790b3e25d8fa50bba0b3c5194409813a28ca043c7ef010d055e3a081568203181408043578ce60d5a001c331000500de3d98036818b19640624403a22a445a0e8c7e703a10fae6c7846a87b3189c35f43d18c4e1aea1dfc6270a99002e323800a877719140054397a35e002a0b9c17300150e2e2a2800a870b199c00543798cd2002a0b5c16b001505c60b8800a86e31aac005436f8d36002a1b4c69700150d6634a800a86a71994005431b8cc2002a18cc54900150c0e353800a85d3152c00542db8a86002a0cec029033902ee3fa80ba82af00340ab40038006160a062c7f301890b661bf873285731fb418d41fd8c4207f20e8c38d03a10ade5fc8a98853f22ac4fe4295a22a458213fc07717f909b63a7838a815f0e74057425f8e9e35ca079c38f0d8d000600080f2840f1fb4103425b8fd6310212bc02d095508be3aa827e8457074c80f421588623fea02fc62100bd07ee3a884da83cf0de447441d78c26075a0eec61d0b51075630f88d480f701ec18c41c18db62a6203cc079150906c616a8572808b007c02241ab889e2a620d4c25b14c1034e0698a84834f334c5154199a01a29820cbccf713f9057e94e8a508283466454240fba2ca2a6a035c06b153101de6cb8a9a80df3594542402180de278a00dcdb111b62fc2009cbf11b62006c1c7801311b628ea009d18f00360e3c0af801300ee28ca009c0fb00360e3c51b802114621d0c48089210026002c3c9835280ef006c1c78395136e28dc6d88bf1209601dc2028140802703ec00d838f146e00845188743072a2fc41a784c51986240481c800b0f5e16dc00982b1243e32ac0ff4181a096066403b415f80360e3c0108719072a26dc6d88bf106ee06042ca84eb03263c1c825815f00ed064e50d80071481060600d838f148203ec00d838f146e00845188609072a2fc40038a1b023a487c01f8ceb0c9612048bc8a3c823b06a400e40fb80360e3c1ca89b717e219c46fb81e6810b190c00540218e32006c1c78395136e36c45f88377032e014c0088a3303ce008427e800b0b661784075862115a900866d88bf100360e3c1ca89b7032e0ddc07d82530042006c1c78db1072a26dc0298377010a02843108abe810b03ec6d88bf104a625a45f8801b071e0214003811d087a286a08ecb7b17e103ee00d838f072a26dc1bb8bf11b620dc428581970043004438c810919b616940f38a330c42008200dc9ed073626c407d801b13dd03ee0c089f101f604720c0cdb117e227b41cd89b11a72412a0afc1cb0b2a25a20a0cdb117e2094c08685f9216e341c90f8b35001504764fa860913da1fd45f883770ba6020408e89f90ba636c45f88377028231242f041419b622fc41bb86e70026487c1e887cc823b174c66180eb06e640e420286e71706259207dc9f50ba602046d88bf1046a095c58980fb13de1d0c262847081f727b41cd801b13610326324800a81171d0c26288071d4e1e4c3ca872a8043014c3ab824f0a4e028425d8c51157d006e310808b003e487c4f680850fe22fc401089eb01f6059c205800b0ce22d3400d89f11da227d2010c08b003e487c4f680850fe236c4029875704d62fc41bb80c913ea065c01089f10d6226845c1845b0d9e0724619800a8193022c5f88db10eae142c0298377029e34fc74884d3019103ee0458013243e27b43f58bf11b621d5c285805306ee059c3388df50102053c6a08e9081932fc41bb8d8f088d027676881d304a601da045c071010b27fc54c838f148101de08683a506e101ce14a83a700ad011e6078066806f18c431b81b10191007e03b801f038206a422a918f0026002c3df875b008e1224559876d0a56128c0c0801100e618f42d980370c9e19543298d63121629dc39e86f90f6a1a1404289db07321e0c0028273119a022c19981c8810b07040d48077003e011c0c0801109122acc3b6852b00e6004c3ad84a3006e358c005864f14ee1cf431e85b30df21ed448586530caa151c1358085023a26fc1cd809d0c7239444fa87830662050204ec0130c7a002c32789bf05e209ac3428455231e19c431581a70c8224343ef40858026002c53b863d0d0a1be42d9819314921a24262822f088500de009863d00221154005891f151e06ac04e811d006d01ce009800b00e6298c5e085b30c6101ce22a918f17aa206c4fc8455231e004c005873d1636057a023c01f00ee07040d48455231e004c0058073010a011c54c89fd1b522f52023c455231e004c005875b0022417c1768b1b0762363c05c80fb02be29f45438a631782450402386f90b6618c4319871703b607520afc4550f7a2f5489a89f113ea3bfc15b40fb88aa0044009800b0eb618f40e4868503ba0272042c013001607040d48077003e01cc22a87bf010a33cc0af81fb01f618f40e4868503b903ee6798455231e2f5407d41fb806e298a0afccf308aa463c53d8a990e22271c6d48c26810b004c0e081a908aa463c0428a99239e1022042c013001607040d48077003e01cc22a8011010a18f42d986850392077453e8bc103563f440af80530c4203ac1d28ad483bb004c00585b30f7e))) (q (q (ReplayFast.packedGroup 6 0x14163a982e489ff4ac41dd44fd947e0e3475289c7013a278a27dc2bf013a36c217bc1b705ed13ae1ac85f089cb0d642f944dd8416091a058c4dd0162074c55e44e1857a0d1226dc2231c2d135e228801689a70dbc00b44c1802e05c41dd443b88761e6215ec331057912ae0088d4514b112960ed870e82830ba40a044a38bd228ca250c1890689126e82b878688c34b44165423d8df60cb43da877b08c20fec11e8e1e89330b6c1f5800a892f16cc3438bd882cf27c43438166873727bc30789b0857f006c1cd82be871f0e3c00d428597660a12207c59b0cea1b4a206c9110f9219dc52c44098f6618da1e0cb35169a296211ec2eb047a10d411b877903720c4a1a8c235134a1cfc60442e19cce398454642dd83ee187c1704293885207dc643861f0a620b841938c95251d079601d866d190d043e1a3834d1842043c196821713ce079450c4291881a103a056c0ad03f214120d4cb6b0d6d050625982dc81f709e445b405f8632021202bc29105261d5c02b404180be010404dc01f221501061e08bf10652017c4fe809b06ee2a6402085ff186a16b4833846a8083017c5f883c106a206a42048a8d153203ec4fe891b008229ec88a8141012a1e0469084211a360b2c3c1826888fb0ba43b64471972233b425d84bf059a02e41748ab3094910862108b7c81072a6448d83f90cee1e0404a80b71a36105c0414465a00a1db2204c3290ea60dfc1e3c72f03d2374c3d3437f8ea6404a1a8c3c117e2017c04d809f055e308c3b7910a858b0c6408142c185b6002a15ac471153108be676822f0e060bca117cced0e4a1c8c122851c82bf18647a8815e841f18640af41a980be442a04bcd2104d101867a88d8f0eda0c6417482db0206005c833823080bf06a4020837f13f2017c39e814080bf0f04020837f087e280404b83d506ee026c5f88329078e27d43f489f900be018481b822f1695017e0a083c100820dfc21f8a01012e0f541bb809b17e20ca41e389f50fd2047c22a805f13fe00fc3c08b71012a346c156820e845f0d443e5420f91de1e0c11c817907c627ac0f8c76d204a0b6c03e409780820dfc477843f1402025c0a081f113ea1fa40d489f90f2a1e4c4ff87810f7a346c3c185c683530504020837f07822fc404d809f09c227fc3bb81a8813f014c310809e83e301041bf81f082bf074c24d409f83f608ba04bc04106fe10fc5009011012e2fc4020837f087e28043e584050811025e020837f13fe01041bf843f140227d43f48ac113d623bc3de8ae70f92346c32581c90cb210843388681055a1c741dd83eb00c1017e1e08bf1065201041bf809b04d627d404b860902be1d5c157805f1c1a0edc6e38265041e027c69380e322f50a6e5b286cc83e32fc469c8408820f1cbc08385f28137010456b809b13f906a63b6806082d70b043b640f386320da404240418282010450c801f21760182020c29b02be285456b837700822fc41e08329078e283430489e9072a11543f480f3142e001c501803f03e206a40b5816483e32fc422a8a1513d20e5456b837700820f0419483c7141a0a6c0af86090fd2285c01f81f1035100fe33b864f007d06a60a08a150536057c56b837700822fc41e08329078e28343f489e901e6285c30483951a4211543c088f30f0609a44288c5d18e606a41628c448353050450a829b02be2b5c1bb804117e20f0419483c7141a1fa44f480f3142e001c5018609072a348422a878111e61e0c134885118ba31cc11c8865058a1b4c3e684170b3210943d381b30ea628446758cc300c206a41e582b5057601f41b882db01090b164798a150ce21a0c04286b309c22842079c141142a0a6c0af8ad706ee01045f883c106520f1c50687e90c1227a4479864b01e6073c63986cf0daa1a0c2cc8a170f0634843598ba3142103ce0a08a150536057c56b837700822fc41e08329078e28343f4860913d20e54479845508fa101450b8b8316b6313c00387810f06348403881a906da280c35982e71b1e10b4508908b0ea61cba020ca15028227a456b83c117e20f5416287531422125c50680f3008203ec50b87e31f1e1ff423286711069119650a87e3188901065f880410b4e1192162c14107822fc41948497058a283224bca1707aa28544f48bf10fde1ddc03080070f7a280c325864f20ce0b6c3b9800a86d73e741b5449186321db214dcbf10782285456b83770eae0abc02983290536083c4f48915209a2374157805306521d5c14d820f26161694117906b142e0f2c0038a0289030e4c0104477942e0074516402fa47600ba239c57b01a905ce0b983ba88e328ac236c00713f900be017801688d7001c515445d9f26294222dc17106de0eea1bec5a706d21bca04dc37d138d01ce1948073013509063808c0919da132c1208208889f19dc1aa444d840e2d6c165444b8f1e1a043e4437186e20c0c00b44498722271a223ca9322262a32221c9fd15563a9446d89e2856f0adc4e4443f803e402221bc70111ea433a218c7010f162c32204cad719420f021a9c7ef0b661df429742cf872a069c00389c884bb097439841f38b5e4c2a0c9c01f00e1006e4f6801317e236c41ca89b70812004c5f88db1003627b41ca89b70ba6064c51881bd8eae014c2ee86230b5e3c9c2698d81261607f481d8e76836b07cc1a986ee8327004c4f681b50376) (ReplayFast.packedGroup 6 0x9a40d589cf13a21a8c7a88d8f07d614e41658261080a15d4580868b002e07344ed864f1c421b4430686de839b1c640c689d505f6275c84d81d303de403c0e641ab8f060fe43c0827510e60c54139888f10c609a43bb8223034209dc47c86a3046e1eec16584350d1611ea0afc02b08aa1c648a08a17065a1a8c0af91eb14fa006433b87790ac6159463a847a82bf285c59b88f903120b5c35182d913ca115438c818d02c2294c3bc85630abe0bec54a853904be298c8e189c9127e057a0c5c06b0e96058c386878111d638340c689d7010e276a021c34f08aa023c38c802b00860fe403887770f061e04003827504e6218c4398887119a223c0d0818b13b619dc59a807f16a9062e0c6818a8343088c967831504ee092c00680030dfe30dc0d0418b8ffa1c644e889d508520fac7a882fb0eda426494784c313ae14f4237802e808700ac1a784552282010c0c591eb14fa28b433b8b35082e153c0d58f770381062e4f284550e32062c0c68a531ad202bc0b0877b05a20bec61b8cfe815f06d41a6834902fe06143d98633015e1a1c67f41b581ae036c4e4861f0a6106363fe875103c616bc2e1418b8ffa27942b1855f0ab21c5c3d785110c62294c6b4868704be33fa0b0c5bf04ea09cc37d88730e2e3b6c25380490216294c7ee804b057a084400c410b8ea216bc2ae4043a282279401584550aca03ec08591eb14fa28b400c86770d5e2cd43d98333082e058454a85bf1b1e0fac7a882d10eda4a3c13b853d0a8208d400b80430431058633b844b0eba114a085c0fb0aca192c36081e314a63f7432f80e1116a0b5c27040fb831606341a640e181f6197a047c08f140203840858bb302c1065630e85af0ea6014c0f985dd0a5212dc03e81b503aa3da4498416193da27a44fb88ef032a27fa070c0e104d6023c4fb8161176627b44f48a0111de27fc38c84590f060a1459487cb000a184433888630be603ac7f9835f05f2082c124416181c20ca422a8753011e27a450089f711de27fc3c087a70b32404c4fa81c90cee1ef46ba86d1030a1342070c9f7011e27a450088ef13fe03840b089ed176606563c18b290f962d6c96286710e3201c43bb87810472231c3cc82e71eaa32940f8837909810586070808f1402042e4f489f713fe1c64038877700c227ac652841b1f06042a070c9f7011e280447789ff0e3203844f682851766008c3c184590f5a24fc5ad92c5041e0b9c33f40e188aa27dc4e6808f13d2280447789ff00e21ddc3c1878101c21ef40b091eb13ea134433b8d1b1982061420b86090515058622a88ef13fe1c6436087fd0a2227bc17d89f1127e05841f18185031227ac057815f1361058626880df08ad038622a89cd13d223bc4ff87190c961eec0e4864f0caa078c13989ef10760bec4f8893f01be26c4070845702be0aca06fc60f0096037a047c8db011e27b450089f70e3206544fa856908b227fc0388f5109220fac7fc8017249215ec0f8847d02c111664fa820713fe072433b86af166a1ddc3de84170876116472b41958d8227fc50089f7011e27b43c188ef00e21ddc3c084f309223fe427383830f7a48cc1ea819489cf27fc0bc92c503e2139a11dc5af0ea208ea279c9ed14021c643d6839713de0bec4f88611127e05bc00b82e71ea214e4273c40b13d50e5e2d7875109e5023e4fb88db139a1d2c500808f13ea15a44ff807100c20fac0e488ec83f71ff41d181f70c3e26a41be814f002d078e3a8861d0076413c02a81fb163a02ae1908016811f1ff44e689f713fe1c6403887770a2227bc6b480ab0ba60bec23e84911ff2139c60c808f03de010c1b78397039902ae4f789f10c2224fc773816f011e26c41cd80170976012c05591cc81bf09a413988511076078c06f42fb8c0616cc5a6891116d63e9c17d843a83d707ac84c458b937e3ddc511458980c201c22c2c7fd03ee26a434c4583885228aa2bfc3910afb25344f145798f2a4622102c73d0f6a3c4c19982048a9b0fe41f883590f7a0fac2a6420580d208e445482cd0b4212a425f84f8809b1cf43f18b7108021e0c26281ff0b6a16dc5c687b3085e1acc156853b040a344c40a83950099145630380030bed124e7898b710fc61e0c3c080070d0e0fe45a682390d66114c16684931fed0e4e2da85b700d208e444982cd095e14520ffc73d0fc62dc420087830f6a3c4c5b5832d06660ee435985e30a4a07fc1118393197115ce1f583ba8613185c2d7915f0dee198c0e942538ffa0ca41d0843300ae094c1848c348ae327a402086170b5e174c4ff8a010fc61b041ac92b5036a2ecc36c8f8303e232921c0ca1515362a6448d9155070228fa215c2d90856273a2b7ca330adb176c50444ad86b22af2241c32f19220d241ee828f01ba20dc2848dc282ab055424142118f6a088c37d877b0e2e32441a484ad07ba084446f444b8fd2112a2b4ca0113d61fa403345679c0a16fa2adca75141e1fa42ad448593fa370c515443383de10cc242455d8c3a14a22add0e91ae915561b884c08a9b192c1dd44c180be13022a5c5f10a93207c04245479aea46045798a1e8a8b4a54010454382b618e2297c24318dd14b611283e51311149e563859e8a1f313c23d402d82c2143a015c02d005200ac7e588ee8a2f0cbc1eb8efd17c114364f889f9206e2d8c4f7450b91b636c2283d02313ed)) (q (ReplayFast.packedGroup 6 0x42c2e8805504ba038a015c029005601b4543875306520dfc105837f11b62a1c2ad807280db00ac014808f00da0dfc3a9832904160dfc00380738022236c194875300e216240f484910f4e288c50f9221194a280c2d889391706027c2a3406d805200ac047837f00da236c50b8a7d1c1a0b6468d85d3065a1d4c48f826b08aa1c640438a2d00c22a543bc844b0032024410b821d10c601cc124825504a203341ae837101d610142fc84e317fe422a043c2d91582106c5ad853901120ab43bd877917ce08e2036c08f11b6285c194875314fa004453190ef1aea346c16c87c9170628b448f808700c21e9c14d8225152a16642b285010da6061c11c402b8052023c0158a87000e1624512402b805647ac014813700da47ac014808f00d627948a08a2d123e11540308a950ef200647068a531fba057e48f8455065a0af450b88711eee27240258c3705a23b6a09bc02b23d600a4047813700221e0c22a871900e21ddc3c080611446287c899922113a22f2466080fd082e1d2c13a827310c621cc466888f1db601fc3cc81a106da2dd40968b36826f00ac00891eb0052023c8a08a6321de1f2420b87cd010f28b448f845500c22a543bc878f00321ecc19681a8805700a4047831b0ffa078c01583590c2217c42f980778dda20d437884e30b5a07d425c83db0ba100ae18d81e302c600ac003806d80e2018412c402b80560c6c0f18d6908aa27948a08a6314a6180c03b808700da2722043c7fd063607dc0fd883506fa285c338836f11f235d400b83d517c628b2036cc3705a201b40b040778086285c47c8189166d010e18d81fb036a2724610804b026d00a6047804300522a1c54480771472021c53a864f1789021e0f38a5b0d0e236c8944077808600a43a98a89150e1c64194837f14ea19dc03b8b3114961824083407794ea19dc543890f14b60d4c0434029808600a454e8045808a01c2014c0770086023c0af875300521ffc03888db0f4616641078e0d08c9083e206801107821f1c4be9262805300a40f3c6110ea61b743978bc318d2422c0e9900f0be500a600382190e9200a447f88db042100a63bb88db041e00a447d81e711e50866003871900561ddc10788db04220bec2b742119462176c503420f8ea61e0c1fc85af0c3a1b8438c80710f02236c13a8279119a213410786710d0e15b474e420f8f92105c66284a31b1e2b643cc85b3017216042a1415f80ee010c194875306fe1c640af820b9c1a07661e3807082bf103400883c10f8e041c3bb80b114b1041e327829a816316cc3438911169e2dac20b843a80ef010c047807701621ffc53e867714821d4c3d1820f166a16640ec84051776360c66483a5139102c652081070e92294c0588a630d0e082a083c6c114821d4c38c87ad041e07641088a63028e02c4529820b0ce217c408385f309762724075860f17ee057c2b1855f09f1082e594820a83b315940ec42118b661a1c62b847a841f14b4105c8db142d0766520815f07ce061c22f88db177501de46d8a1706fe29f433b832d065211543a9891f0d5e1e9c3518d750b3201dc52986091bd61b3400c8651044a07642df407794fa236c50b809f1392148c7068a628087023c0218077151107ce031821f062222441a684630666078482180dc831f1ff40fb8be3041d01de543890f0e3201c43ad80770e76058c7068087031a16bc51c81f3031e15945e241f38f4e28e44ee82c7043e0cac5ef8f511449063e1fc86e2810f296c34385b3150e29d4008864f0a1d01de54380710eb627744878007144a0fac1fc876f0eda01dc51c913517aa14d4325864f0ca6101453a86e31daa087c188823b0af609f41a68ecb0ba204b430d4077950e01c40038a250eda14ac3b783f9204a0fac7a8875b121e1c6403b8a750c9e19dc35780b7166a1ef431a80a9082e1b8c1ea81af0b6610ec2a9909914b615d41df818f213501de54380710eb61c6481d818d0ffa292c17d8a5b0c2224fc0e99001002d010e047804300ee2a744f3878312461e041fc82730446021c52183e905322f5472183450c9e1c5c15e8a7f0952187452a4087953a279c3bb8a970eda14ac3c0878312460fe4134881704ea21cc11c822308aa3b6c0e68a55009e38340c6849f14ca29fc2848086839b1e043c183f904f22134139800704463f7402582bd00063fa41a284350f763dca0d2c7fd25aa074a021c08f008606940388781039a1d2c0b1870d11d638344eb8087072e276a0e6c7810f061c6400383f9005609d4134823910e6214442381cd07d214d45ea87ad0bb61014209864f059615d434587c90b0207cc4e78ba103c2047c70583af02b600bc31c85b313ad07ce1118c21068a0a5c3d98638839b1e0c3c083f904e6223c13a887310c6274c0d082d903550696021808f123e01ac4f29141148206b41d887ad0316060c0af80bf03b603ec33b86d10d9e105c30481a48307290416981831775062e03285630aca156438b8fcb0f5e1bfc37e8f730c6e212c05e82f2830729044f2806b058e1dec1698f4b04662a5420282350c7e1ce468290b4817f1eb448f80e102be0f9c7218c21068a1c5c05f817d03061ecc198840908be18cc24684130d161bd20afc7ad123e16fc11c850109ee0e22070c91f01f60382021c08f0e3211540c580430056057c03887770f061e0400383f90856) (ReplayFast.packedGroup 6 0x92030ca95153a451c4f28a8f20be298c48f87790032016637c81c324520092019ca95151e279448f832f0df2370c73e877b19220d24247877907ba030413982a305e500a60008a9d228227944ff905f0d8200a43ad8a8f13ca450473e85630df210042bc89ff0d8200cc51680591482018442287ad14c601ae18d83590ae5018615088c50f0e0f941888ed516b207cc096827c80b327fc4f28a8f228239f42b1875b006628b448f845500320cb450b842900b218440b7805f9b1e3d4411540598f662a3c37c840113ca39f448f8a6300864a145298ff70675010e531832d142e1ff4253891f09de18740f2802500aa2724244848b0a42181c68584ed1b020c6c02f4033923e023c2b34029951e39f42b186f9153a10042bc891f228e057454a87c90f962b8c766877b036e016435b8335017e15aa000c02900022a1c06987e30fe22a242fe8a38800300a40218001003e4452000c04300521f8400f8eef1196010c014801f1dde06340b180010fc628044f38a55000e28bc812903b0066299449f861104461f8c4918eef08aa3f7403086ff1e320f541f7818f00da272a030c2230e2e1ee408b4033803e088c56287e3145e088c77787170f021edc3dc87830b121db41a2834d0b6614ac19883330c6e05f40ce40018052010c00f89ff228201ac4f287e11dde2a740c68a531ad200040198a2d00c23f74043ca2d08aa247c0af818b003100ce1d8861108aa247c7ee8e0500661ebc37f806d139207dc6188a172386120a036c04b093e028c76d400194a611543ad8a631fba01b451680870f623c641a480610312180c3d78fa70dfe247c3438fcf1cca142441b887b01ba0fd461b830d0001021e301871700660b44030827d09e2342a036ca5314c6115448f8719065e38141a480d700da0c6c01987af010e272430f81f705ba20d429885d102920dbc25a84b8810f180c7d38c67186e3fbc175859280671c5c2b1803280db180c34385b305ea39947d383b5075623243e88e230f31010e014806d1902010c21f802900da463c4788853065e110454a80990a7e0662036c08700da010a043c04308ce027c0dd88db194a021a04fc467008610fc4f281bb145a0cbc4a4844105ea298c49f8b4516ad010e01480430fc643fa021ca950086234c0144043953a27fc0148eef222a450403589e50ef21dec0c68a531ad200ce48f84550d8203840b08033142e02bc18d804303f6183c4e44033865a128459b40298052007c01980f680db10fc003877700d900ce0198193005101b600f81bb145100ce014843f003e119c036809f006503363da8dc3065a11da019ca7d003e11040a28a4100661d243898a5317c228b400e8a17065a121c0c84033828a290400f8a950ef61de4135891f088200cc516801d142e0cb438387b504260f9c13c827304d220f44478435043a00c40018717094a1834257823d081e0a42019c1451482007c54a877b04d6247c220832f1b860f5c38385b30426298c0198a16813f007c2338441037628b404f85b31b85027e3fb8e0114c5021e3fb875308821e943d1831f0b4e30ac17a8017038e2cbc531406d8052007c21f89e5228201b4043808f145a23c400e8a41142e0f9c47c408f87ba384a043c06b087e007c233914113ca1c5c54a877b0ef2247c220827904e620f44478087003a285c1968b370e0e1ed446f84af086a08dc6334087923e007c54a84670ef21dec139888f04f220f413a887300d610fc8a089e50e2e11041768a2d1db60cbc6e18fe90e0e42c446f406d93ca007c54a877b0ef201ac48f81bb145a06b470983dd02c101165208a2d236a145a015c1d30be100a60158a9d008a00ac0368a9d00520a542c4809e80db00a40158a9d010e023a015c06d005600a40478753019a036c3ff80e300ba01c2071ce0d000e038c0388141023607c41f58d8f06f20eec07282e301a9038e91088db1989036e3a980db00e2079c0b540db8ea6065430e85af01b60dbc1b480f481b70c6c27f86ee819b01b43a9802b011e290446d87310962285a039ca41145a46d419783d718c2379c09d834305de1b2c4368561062501b60158029011e01b45438073013f1ffc04f4073950e01c418d8089000e2892036c02b005201b43ff8073013f01c43b7876d013e1d44802830505c9027e3b783b30f4a0bf41954073805200ac04f806b00da47ac5168a4114fa45044f2891f011e060c7068a531fba033454a877900e6285c5dd8b3705b20a3c22683fb08f103367a881f106f21552039ca530c1229041039141123e01cc72280cc813f023c015802900da1ffc8f58a2d0022298c877809f14a6105c3e48a7d1482081c8a0891f0e32060c066843b01f2159471040cd882e1f24103844b064603ec36b409f94fa2e0c20287510f4a0bfc953406d811e01b42568359127e18442f885f309c6027c04381ad1481027e18d8173077602140b88ecb25e61744494813904cd01b6047806d010f0c6c0388089033501b65318a41108a023c0d6831b03060224233806d142e2eec1968b290bb2322a036d14100da021a044c49108fa3d446c784d302e5021e8a0806b14a63f74520891f08ce2a5438b8779094e01cc30f85d101ae0d24199851280e7294c8a089e5123e0ebc4e482b701e2036c11a8323133101b6035806d094e1c5c1cb846680db1d4430e85af0dc2)))) (q (q (ReplayFast.packedGroup 6 0x10c218806b929a294a022c68d0fa210142118cfa80871dec37c891f05920b2c4a68a53097e0af43da8435006231543bc818904d100de0008a8f129a4a12014c001151e1be439e8a9d13fe008c13586c10af200a401b8a410eb627fc48f80610086298c022831b06b215cc039404594821d6c37c873d080215e44ff891f0f5a0b24048843510d61ed4022832d0666285c292851d01b6294a021c6f90e7a10042bc88450085018637c873d123e0cc410e8031037e0d1438b81890649010e39e86f9066a32d4292832d02d21ed201bc6c104d62a3c39e86f9153a15e401480430c22253452980e10eb62a3c37c873d080215e401b87171fba158c02c81a30d461a340308cdd142e1f341468281083e418c5164059923e0a8416488c5057a126a01bc75b151e1be448f8217043a018414e82c900b2213421a80650aca1ed46e18559006d01863518a17013a094a02cc22508c1010e360826b151e1cf437c8a9d0af200a4531875b151e1be439e84010af209ac360894d062e4a145298c990c0610bc15082c9019e231443080430a3e137410e87170ac6126a021cd9d0f8e34ea014ca8f153a247c8a38a9502ba1f243e584bb0ce206dc1de88750052298c0a385f08053100416488611222090419a4023800200a401180430fc6279c1118a911dde1f8400387831cfa28bc3db87b90f0201ac1a28c210f660cb41988333143206743568cb90ce2272c95a8d690525010e01180430052000482f86c116361e0c0308a9113ce1be4111878100b2290c1f48bd505320d1407d85fb0c2218743d9838314ca2954342820480b32a444f382231cfa417c3c08007145e1e0c58d875b08aa1ff403583f900b209a4532886f0c22028c76d875914aa3374278816f04fd01ae18d80d308b6038a02cc2231cfa1be403a87810f0616cc1fc87b5047209a41398059057a231c40b886f09521e6c76d804f0c0e1a12030c0290046010c000878320be2c6c003806100d6022405589d113a615341f48343029902ae3088783000e088c14c8a1b0a9a05340d186a300be2812044c7810df210042bc87830d8202ac11180890bf6187c695814d009a28cc0e889ba809b1be4026839303fd02ae3c189d713a6211460a86b3055a16ac2814089800e088c14c8a1b1466029c18d808880d728ec4ef80b51829018682f8b1b0ffa018403586f9080202ac057c0af01c71d6466e40ab8c221e0c0d181ef0d421acc37883f9063501ae030845520be2c6c00389df144e088c96781ab00d5018682f8b1b000e1b0403086f9080202ac4e889d7014e034c4ea80bf8c060132055d05f163601843c086f908021ff422a80070eb6088c0718a1f017e1d645228fdd01ca0c6c05540e584461e0c1fc823904d20ffc4378537039a3b6a05fc2231cfa1e043c1800709de02fc1fc814d047209cc3468895111e1f340ab8c0b035e10d431c40e38ffa417c58d8007014e0c6c05f875904b202ae22d83eb07761e941b480aa817f034c12c40a78df216cc3da83330925018622a8783000e277c51382230f024b3c0d580d3149a3f74695826904e621bc41d82bd1b1e11f418a8fe9017230dc06e4023808600a4000905f11de280477f89f90fc61e043c18b7100c227ac05389f10c2202fc4f6802301be038618d83590a95037e3f183670d8608e2011c9ed14021f8c2008b710f0623bc06d89e91766008c59492c50ae21a3433f40db8c2205bc0bb814a817f184400089f90ffa028c05f8759053e12ec4719067034a17c2053c9eb14021f8c2008b710f0623bc05389ed108a1acc0bc83ed258a1ef4202864b0caa0fac24c8f1f00f9029e4f58401139a23bc36087fd01b635a44f78105098a180c4f4842f0526029c4d840db93d623bc0698b4d0b661ed406d89e9053e32fc19c83370771036e20287fd08aa0d3c0f286b71362181c17840d38ffa0c6c22d8f7102a60da4331801680c300a450087e300023bfc82f89f908022dc44e687830f0223bc1d891e713d2018405f89ed241a102c1a192c50cfd02fe4e688ef0d82000422a87fd015e1d646b489ef11c63b9c4d880df02f22e9c03e40af8ffa028a030c3b1005200044fc905f14021e0c3c087e31dfe23bc021875b0d8227c403089ed246648340b3840b17ae0e0a030c9cd23ce27a43f1840116e21b040308e7d094e02bc6b489ef098a180c6a2842f0636029c0fd89b0815f1ff44e691e713d223bc30e80af1362015430385210976342c20e831b013f19c47b84061a3ce27a43f1840116e21b0410d806113de13143018cb5085e09bc29d40618ffa2dc43c087e311de027c3da80af1362181c38a8060815f1ff495a910703c9027e2d985b50b6e0c6c1838f7107562d82030c7b3067a2dac1dc82a10596342c4518221060d010e0388028806710d443840298002417c4ff8a8f22822a7401487e11dde1fac01980610086184451689e5151e247c73e856300320cb450b816f1b1e028c115875923c1010e5318a8f0fc2018451687eb13ca247c73e856300321ecc1968a170852027c02c80430f824762030c75b00c22792051c5af08720c2204fc6030c0e294c4e4808fa56a00ec0f2903b136a0c9c8ca4061923e39f47028c910ac60f742df4033953a00a43f58eef228200044ff803300c228b454a89e5123e417c3bc801900db2a5454787791cfa247c0ae848b02be) (q (ReplayFast.packedGroup 6 0x12241d08429167d00de33b87770c9e01fc23d40278f021e0c6908273111e09a4464886f10be205c11c82230eee068476d92cf166e01fc19687b50a1203641b68609009d00664898a7721da004452e8cc10f021e0c20b823900321ecc2fb821d00060d1401387490b0e1eec71040278f6633043c18781047217dc10e83450f5e09d4466841707261ddc03f87bb083100665b59258801f11540029115000227fc5478a7d153a1cf437c84010af2006402285d300d61ecc82b803d0762009c01b8a171f060a7415080911c8e228c43582a500da1d6c39e86f9080215e43d98f830542231414e8e4710fa20f482b891f0f0e01942b2855f07ea0d1c06088df001e183424a8e5f0d9a2e44043c1210f8e322a036ca9d152a451c0ae849517d900de54783a108523c1c8318b89167e02cc1b88235022a454486b8017228e171409f40278e7a1ecc82b826b0af21be42008a7d123219dc59a80371f3a346c0d98a1707423ddc83189c9038208d409a85191d8a1b4c65a84f5004d00f6547873d00d61ecc82b85790df2100453e8a2d1ec20a74048884d10d601b450b91c3132a1c2c7f28b35048600f2036ca8f0e7a1be4200857914fa3d84048886b053a01ac3d990570ba609ac1a7806d0eb600dc7238525054e12ec24a8c3b0b7a27240e080c10196031c705813107860f540e78405051100de2dc803680db2a3c20082c910c20a844518a95228e24641048c0880d72a3c37c8dc30f6a28b41968a17074210a459f8f0720c62e2411a811521ae005c01c9146808b2a7439e91150af21be42008a7d123e298c008911317062a5401285b30b6a16dc0228a2d07d6016450b8cbf0402256465a405988aa0d3c2a7864b05824a3a022c73d0af21be4200891f1ec20eac183821d0e2e158c02c40258df21ed478983330089006654e8001151e1cf400291150af21be42008a7d13fe247c22a89e5228247ac2018d6f0ac600643d9832d06620ccc50b804500da0094026c3eb251e01261c28498804b247c22a856300320ccc3d98677166a114c24680870049011654e891f222a298c00880ef16d60ee2011c40519150016002801f00e200143fb8001087e0054700801f0df2110453185b3019900560c98a8e801b1e0437c8783029a08e4139804d0a2a1ed47fb84c90579001600680230d82000400a8eef008a1cf458d878300d62804521800721fe2f5451787810c9600141f5838308b60eec68a83691432014400b40058e7a1e040038a2f07d21be43c1826b07f200141398863013a29943088299043a10d43da832d06822864087816f0091027639e86f90b663c4c3da832d057a132465a82b1048d01ae135806b063602244f680070eee286c51e845b07d60eec33883690f9a0c7400b40898e7a15e43c0878301123e7420a92c5037204ca044c73d0df210042bc814d01220fb443986b90f7901ae39e86f9080215e43c0878301a6037c4f68a1b0eee029c1fc8a3d14661acc0d186a31b1e2814024c0510455011600a8eef001a0004548800113f228ec48986c1000e1ddc3c18c15144e2a2c3c08045070605e40f84045800227e451d87771516001c513891300922974308804502ea1c4c06d898d142101163c189130f020fe413c884d000a2334139826907d2390c3bb80070532087433584350686104c3da8c4b06660af4345804480931e0c3c083f904f2213400288cd04e609a41f48e430eee001c34385b30f6a0ccc15e80458f922b640ad822d0a6618e200ac04514020054011800d0652001c0358a2e808b022439e801500460ca43fe800d0d8200044a68b1b01c20c6c0228049000e027437c8a1f017e2872024c73d0df21f8c3c184010af21e044a683290ffa1b044f789f1098a180c65a842f046a0ab40a6853b114a05e402485a109f230d425485ad0b4e01f407289e907fa0712072c3a1136a2ee423f40e18e7a1be43f1878308020ca43fe80d301c20fe4359868d0f9a101412c80e3986a130c2d692d681c3034c39e87e30df210044a689ef13d6125c01489f1073626c407180e10d65038e30886550f7a0f540c48185034a1d1a070c3290ffa1a343e684c3084601444f440d38fc602ae05583e304e102ae3f187830e7a1be420087810d660ea45d2409d88b60fac1dd800b1ffa0da416d85508113003400089f9002a008c0038a27065201ae3fe80439ea2130a014c7fd005100ae3088215005500a625e82dd20cd0056038800d80462a740148eef008600043f08015129a011454786f90e7a00343ca82b118e212ec122806b142d011618d83590a9201ca006c94d14a60004547873d0df2133c3ad89ff01121cf41358c71046a01140064089802a25345298001151e1cf437c84cf0c221d6c3f089ff04d61f0c0448b8d046a003404e8a17065a3e2464589c901d612f467a907a813b253419483a1075a01ac02b881f18190036164803710c20034372832d048d022625d872100d6439450b406b8c2217c40e98663203900de37c873d123e0a8416488c5057a1ed482b8435043a04ba00ac001151e1be439e891f14c600dc0358c9909962e3468587c10f8608d418d85e50bbe03ac3d985b50c16285c00a80f3136901ae301806a80872a540008a9d228e00a47778a8f0e7a27fc011815d097600dc03980430c220b9c01540438e7a010a039c61109d5010e6388235008a) (ReplayFast.packedGroup 6 0xae433589df14221e0c103840508260c3c8258c4b172a270a004c003000a4454000873d1636002454e8a0114fe290c0038d210f0232bc87f8a2f0c96193c1f5800b07760ba418c800d06e2005c17181cb249211ca006ca9d000e28bc1f48451057628641e984050175002688a873d001227fc4fa89ed0f06081c964814c8013445439e85790df210040068a7d1482081c165800f0012298c01291130b6a16dc0308306801f1cf42bc86f90802081c156886d0596227c164806300ca0f9c0ed8ba1044639f41a28787057a122c60940098e7a15e437c8401040e0b2c41c800920ae2d641998e871da9002639e85790df2100410382cb107209a48ce800f00120374018400f9392174c39e85790df2100416588390592003c3d988df1fd2009c20887cb0586322a013ca170aae1492007c2690f6a0cb419982bd142e095c61d855909761272006c73d0df210043c18781004e05347ce800f0022003434182070da628cc2178034801f003c013cd2107e228dc3de8089044603ea007c73d0f0605340078a37082a19aa007c73d0df21e0c3c08069114609d44358273107605343518239000e15e42008683040e1f346758a3d1436281420281af0552363c007807f017e274c1f58051079a3c7c1e48554801f001c50d8a050f6a0af41f584890af617b2001c005222a000400780270e7a2c6c3c1803d000e016453f8a2f1a421e0402d8e8b14ca43fc13a88cd047209cc39e86f90eb601d42d983930bee0fac0248003251e040450c40758f6a2bf405282bc80b71cf43c08d21000e28bc3c18b1b00b6023403a89e7014e2864214808117622a5c11a878d21ad029e68e824502f501d637c822300e902363c18d210f0209d4466888710d609cc11c800721fe1be439e87b50ba620ec517875b055201fc4f3808114320234202810306ba322c2ba8243018e1e6c68182f2811b1cf422a808d084e0d741218435013902363ad88990df202343cd8d8f0e4633b424a84cd086a11c2040c4290aee0454040405b865a2864214873d16361be4139827504d20af4466848906b6279c87f822300ea122402d82cb098e32d411a83751b1e044a02dc75b011a1e6c6c7817b02262de202cc73d000e1be43c18001163600143c0840116e2016c690814d04e609d403482390d063e7468d883b10d6228c3e68ceb055210140d981af00b2029c03f80b3017e02e403840bf8b72193c29b863481731f34202809c816728a450180b313a101fe3d98fe900fe237a059c3a1167e122429b847d0c9e18d2053c0050e7a000458d8783000e016c690814d0d06346c3e6840508aa02440388259013b0fac02488e08123193c155405999d61f3422a80110a9e1b4c32780351986297c5048a1f07d6016202dc73d16e21e0400386f90f061ddc5118a79001a016c68987b5029a09d411c81a30d4621ac50682a90b1610a403f89db01030e840288b3f19ae005a03fc223225e39f424f848f0599016e0038a230f060cb4506805b07e20fe43de83eb0c9611442aa405b865a28340038a2308522dc43c0873d08aa09cc13a82bd10e6122418a8d8f022615dc1ba84db13b5003637c873d0022296400681ff0f66344a01ec00f004e1cf437c8005222a1e0c0008b1b08aa28044fa878108022dc401e87b300da174c02d86c50cb227ac3bb80710f7a0f540bf818500fe0fac84c880313d23e0c165829d010221644468e4704d6089c38b848f095e16f430480b906aa0ba433880c8810327a43d989cd053e08fc1b08495018e16f203fc6590cee16e431a8cc10da214dc304852680db1cf437c84010f0227d43c1808112da27c4660814d00d23e7421788a91fad00f600289f51402009c39e8001222a2c6c0078455007a016c362865913d601c43de83d51f020fac1e6814302060dc4035c3190191016e4fa8a010e7a44543c1814d0d063d843e489eb206e1e044fa873d029a0fcc68d87bd13d2192c0e4804f8aaa0fac228403d93ea1cf43c1808112da27c46608b6b0299009e0078005222a00045488001000a27e400c8a77004e00f40ba861320be001c51387b3009e105c02d8f551421016e1d0842919ca135459f404f800200144fc80190ba61e0c4898a770f02348413c802704e600f439d905f0652013c72380070e9609a4464885f08aa09243bb807f144e244c134888110821ecc092853918962a2c202842507d60d8406380ff0c1a2dd409083cd07aa1e7a027c677086a000c3068106807b244c3c087831a4209cc447883b0472211c13488c910de217c13c8007144e174c22a803d13be013c02d82d914220e842148f77167e270c2bb84890c1a03ac2de80c11c1604c41ea81cf0511016e3c189130f02348413488c900b61ddc03f405b8f06244c3c08d2104f2001c13488c90472211c0278e4710be21bc139883b111e00f4124888110821ecc0928539189610941b080c701fe18347108b7502423e52027c6770d5e1ddc2dd864f082e1e642c08ad9050500f63d982230eee068476d8fe911f24b3c03f805b0f76237c3068e20804f000400289f90032009c53b403784ca09340914027804e417c48980070f0234843c18a2704e600f438687b4804f244c22a80070f0234843c18a2704d208e413988c9004e277c01b803d0f6a327428483eb008b363c05c82e90eea032415d8370807b244c19682bd1422))) (q (q (ReplayFast.packedGroup 6 0x1162148022807b12240188fdd14a100c63fe8f710b5e054c01d8d8103ea01540ee91d2805b16cc37c8484801f000454c801513fa0c6c007846a80130004004910a803b1ff4308831b06b212b4275807709c900260008a9b002a184400089fd15321ff400481e7000e28ac7a88d8f07d640940e984c3006240ec23a86f0801300540008a99150a00b43c0878313fa00f4022801d142a0ec4546875b150a2a6448d83f908420cb437c8008808b461c54c403d950a2a3437c8a990f021e0c3ad891b0caa001c515801d142a0cb4210800980121ed2016c7fd0c220c6c1ac80050de20eec64985f2802b000404d8014801701241f5857b1e3e0f3403e819f0982002c17483190059005600a8001153228fc88a8a9b14f627f4542891b007a1c4401c8a8d14c21c443ff8a3f222a2a6c53d8b831bce4554515834b221500f600a87ff0002445453d89fd007a2a64003910914562a4c7068f510eda01748028504807b00045428a8d056a442c4fe8a3f15362a6448d80390ce219dc1f580d1077500e610380950f9e0b2c019c7830f02025a00ac001002a29843889115153629ec5428033006a28ac01bca992216162432785b318c500d688a8a9b1aea47ac46d8a14806727f454682b515321e043c1910b1236348411c8033142a108404a8cbf055900ce690842900331ddc1d8845500320272013c007153100962bb821524b9006633b8095082e006200ac001221600045428015151a4454013800514f62a643278e0d004a363c7a883eb17a600c684c83cf0e72351c84d908b020608c2013c001150a00545468e0d00022a645158a85002a2a348f5802586521d4c0ec4015a21627f415a80150009006633b87cd0f021e0c32780690006228c1658d1b035e02fc1554015953229ec3278a9b0e3244543de83d5010628542148f772132339c1e58c9b05760a241318375213a044c01c8016800b02741f58103060601aa001c78305bd00060018a870326000c54380710eb6000c00c8a5b002a28e400286c1150e2a240008a8113ee243c5e28565000e1f8c3358e3b108a096c16582ad10ea21fc44f884f0f0a018c76a82d50cb6078424f86070cb900660018a8700e2000c54389f7000e289400a8a39178a2a242b2864b0eb6001430891350fc6243c2a686e30bb60b54507834d01b6035c76485d0802b000c54389f7000e005400c8a5b0b662a2434380050fc60004540890f0f921e4c3ca8b4d092e292c4a689dd004a283c9638cbf070e1ed2012c40514b61ff422a834f03ca1adc03c8b6a8033000c5438071000a00040018a810032005400287fd00062a1c54487e300022a044fb890f000e0fe45128ed70146292c012868d003a283c96383010dca0b2c1648859004e16ec3da83e124fa146c05e80c306921c7c82381b0804f080411787c706b900766c7801c804b1ff40518a4b150e1f8c5408d8f0f9a101400e8a0f00460c2c1908329064e074c4ee903b106a08fc13689c080471ff4071401d8ffa028c308816f045633740288758802b00140018001150227dc00680150033417c4a68d94802b0c6c3fe8a8715121f8c0038a25001e40cc887809f0f91003e1f5809d058a002a006c31b0ffa184403983590de21bb441a8f7103ea169c09584e91f9a1742002c003150e2a243f189f714ea001451c8b2d00062a1c0029135147229d454487e313ee243c006801121d20cfc5e280c501ee195c10182b90dc60b545128a0f1daa0d346c7847d07d6101c06b8158801b28e453a8a8715121f8c3de80f70c96080c15c8a25009e283a002c00314ea2a1c54487e300022a044fb890f000a43a452d80fd22061e240038a250f9a101404e85b3015100160018a75150e2a243f180011502001439d905f1b2a0ca4007806f001a19dc083400d80062a2454387e300022a0453a80050e76417c6ca800f012a27dc0038a2513821d142e9890f01ee003402687af0f621c6c5078f8901da0d82007c6130652014c1d382af027a0edc01b400d800629d45438001150227dc0038a2500920fac0269067141e4b1c3da8b0b150e1f8c690809506023e0c165829d24fa20e442c8e4704522cdc06080dd0c1a397c09080230799001622a8003150e2a243f18001150227dc4878d21012a001435786770c9e02dc48c87950dc6157c4be86d10c1a0daa002c00315122a1c3f18001150202544fb8007144a174c22a890f01ee0fac0268a0f258e00141808f830e061c141658045060d00160018a8700022a044fb8a0f258e2c4454387b50fc602541808f83053a391c156884f0596216441c8d2124fa164c32b855f000a08a459b80c101ba16f430684950d9a397c0438722800b03a411f827b0da21b341b0812903bd000e0008003000a0052004c32d0df209cc13a843510d608742974005800610fc004800500020034429832f231e1be422087b50b6602640cc400da31e11542208099023a0a1a004c003003e1be439e843f088200140008b1b00e229f454a80cd0ef61ecc0048a41001a0f9c0ed8437068a118c111821d00660c4a006c4410e7a1be400f80cd0f662a543bd800d145a007450b877904e610d410e824319da1d7c106400d97c2087422240098006110421f801f00e21be406685b30132298a001c005222a00040018009151e27e45488019151e28ec1f4891314ee1e043de80b50cb2) (ReplayFast.packedGroup 6 0x2e3fe808e80130014000839509020e3c004804113820e544e4848106520b3c3bb842900462712004c3290002010465089b50b4e30d2002c003222a002454d8a7b14c200144e389fd00022a34020838d147e2a640038a2b001e442a002c11f000600243888a6114f62a3454d89fd12362a6488a800100822a140028a51098a111c00a80191d4a278c1ab80071456014400080410f9a363c202800a803329ec88a800100820d3c22a839f04d6019c5158901009900560198876800b2a143888a6114f62a6c4fe891b153244540028039147d001653d8a9b153244540008041000a019c5158ad3001f11541a7804d0b660242004c003001227e488a8a0113ee27fc477806c8013000424083950006004400991150082002400289bb137e272c4e489c311ce270433e87cd080a0b3c660801900e100260048a9d152229fc52a8a65000e2404517804d21fd002688a8395069e003c0048070801f004488a90ef14c62a3c0068a5280131d6c0038009144e297452682fb009900260088455069e003c026800909562922007c011143e488450e800d885e022a002c7570279000e0008041000600144fe84fd000201041bb858513fa271c1c889e3153200041bb80410b0a00ac00381a6800b000c0008005001e27e450089ff0fc623bc0008377008216142a2800d13ee00ac05581a6801f000c0008377008200142c2854500560b3a002c4fb0081000e0018a7b153627f488a800100820ddc542801d138e0e441c689e3147e003c013800514a20054012906306a2335c54940159532193c8c340058eae005430981d715e217c42d28004804f0d6c0138582801f27f400089c7071a28fc1c889e3153201040038a2b08520094007835b06060e2c8338385010900761bb8df71876165400e83d10396379200ecdf7187616541b8801d1d4a06044f1401d821a44547bb80471455005626a84d9136a0d6a001c0010026115488a8015000600744778a0113fe27d40e48197089d007600080150a8a004c0208377072a27044e589c30e7a0b3c214802520c60d6c11a8c0919ae2712002c11507a1000e000801308aa4454020834f003a23bc50089f713fe141c4fa89f90f06025401689eb000600144fd402d8d8a3d840a6401d802a0004009839513920b3c0028070802b0004009804106ee0f12007c4291eee07aa004c6770c9e2cd420b854e80073f9467582f718110006000809b0012000c39d8001002a27f4542800f003a236c4f1874d14a20e5c885401d953628fc00e8a14801f00540008a8506fe278c0c6874d14a100260018001002a2a14546873f0e8229444f18009129a3bba004c001153627f454c891b0012003c51f91550a69003e0008003151a0054542873f14a21d042be4009802a00040018a85151a1cfc528874113c625348858a99239e28fc4fe8a9b13c618740138a2b151a246c016803114c21a1c02780430091000e0048001147e2a6c4fe8003001e28541c089e30ea6007658f8092801f000c38c800115322a144fe8a9b0012473c7778007145600540078a61003a278c885877700621db481283971d9640ec01785d10bf602c2017c0d71841007646d8002801f184449f80ad02de07e401780171ed20eba001c001001228fc54d89fd1532246c007800115360024777891b15322a144fe8a3f239e001c01e801d14c22a34515801500621a1c3de86550005013e7c78a98809316bc0188049014210f408883630ba212cc25b83bf15d205b406a40498eae16bc83e8017009205e4001c00306c9012e025843d021207b484f83eb0af5012e02880170eda012476584688093409439a40438b5e1d5c029824f03fa369473b4031863600c201ec001221500c622d83eb01e6135a00ec001153227f4004800714560054308801d02de017c885402d8c2205bc02881d322a2005c2f8859115d1007651f8a9b1532246c007c597142900260008a9b002a00243f0800f005a00c400e8a2b007a28541bf818d1ad201240fb8043064e01ec261404994c216cc34389c70cf6307a021d03b03ee0b74833807d03aa436c0b2403d800200243f0802d003a28ac00a89fd150a236c21489e3031a088c528803b138e012c8858023061609f201dc42903ee0b741d1928a80630054000801d1456442c308893f020601247a881d3006100b6000802d221500c658386f10dda07d40f785ad002e419c8d5402b805610a401284df06b500b60008a85151a2a6c004800f15321f8400a89fd005a278c01e89511456010c50a842900760124018403b9532278c4a88a2b1ad20a4c01d40438f720dea01dca6114a216cc3438f93138d00c630e85af209e00ec7b8805507b216546ab8030807b1f84308803d1456028c3ac8cdd03de1a8421680490de100f630889e3150a2a641ef837b142a05bc057402d80120ca43f08015008600b200ec00108da2a62007c001001e442a006c01d001900b600082b480530ca41d089b5190e015c1b9847f0866046482640098002442c00080091536000400a89fd00521ff45428a9906fe06344f18223000e28ac7a8876d09863bc41858e170e7100a60008a85151a1be4530801513fa2a643c18781001e1a1c2d9802d00521ed44f182231532246c1968a150852012401e82bd07f209ca024c7fd20760c9c1fb81548053000453085b3002a00a44a6845d138d)) (q (ReplayFast.packedGroup 4 0x1446d87fd06ee07dc4d4818d0c3e0b746b4800c800b000c00080050026110a002c0050136001454d80010006010446d802113fa0e444e38a7b069e392c01a8a2b1eee00dc53040058006000402088db090210fc00080030082236c24089f513fe00841ce854508aa44548f589eb14023ddc008803f0b11000e0008003003e10fc002838f22150016001800119960102001c005001227f4000800b138e0e3451f839113c6000c5308a9b150a003c52882e10002010419489fd1532001c0228a2a801f27f400089c7071a15fc51f400b80122a645428d910012000c0008041000a27f40058ea513c606f430f8a99239e3bbc0038a2b009e012a006c14f02a2005c07385a723a5002e00287fd001227f454c8001008200ec235400980020ddc002800b057e1ff40208545065210cc001800913e226c450089ff13f227dc77f850716e2132c00686710d0e0c6c7b8850d01e6337412982810051003630389ff0fc61b04000894d13de131421781271985002e000800b00360e646d8811f001228044ff87e3000627c44fc80050d8201041a789f70a0e06f44f784c50c0610bc006868f16e2033a005c0050ffa000c00489f11402002c3388687063620d2005c00913f20004002811f140227fc3f1800313e201041a7800d001627ba006c6030019) (ReplayFast.packedGroup 1 0x8003000a110c00080050082142c00140058006000402088db0042001494a844913f9001600080410006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h42 h54 h58 h59 h61 h106 h119 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,(R Z4062 u90 90),Z792,Z792⟩,(R (R Z1532 u90 90) u126 126),Z2230⟩,⟨⟨(R u7 Z286 7),Z3608,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z981,(R Z4147 u114 114),Z981,Z981⟩,Z1636,Z2390⟩,⟨⟨Z500,Z3916,Z500,Z500⟩,(R u71 Z1144 71),(R Z1824 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3988,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R u7 Z1974 7),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z4081,Z858,Z858⟩,Z1552,(R u106 Z2264 106)⟩,⟨⟨(R u71 Z312 71),Z3666,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1019,(R u65 Z1673 65),Z2415⟩,⟨⟨Z528,(R Z3936 u126 126),Z528,Z528⟩,(R u120 Z1198 120),Z1847,Z2613⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,Z1406,(R Z2035 u56 56),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,(R Z4100 u126 126),Z911,Z911⟩,Z1575,Z2317⟩,⟨⟨(R u1 Z377 1),Z3811,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1053 u69 69),Z1751,Z2435⟩,⟨⟨Z560,Z3952,Z560,Z560⟩,Z1277,Z1884,Z2651⟩,⟨⟨(R u71 Z723 71),(R Z4025 u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),(R u122 (R u106 Z2155 106) 122),Z3219⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3501,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z945,(R Z4129 u124 124),Z945,Z945⟩,(R Z1612 u160 160),(R u106 Z2356 106)⟩,⟨⟨(R Z447 u42 42),Z3900,(R Z447 u42 42),(R Z447 u42 42)⟩,(R u70 Z1097 70),Z1784,Z2471⟩,⟨⟨Z607,Z3970,Z607,Z607⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1923 6),(R u54 Z2706 54)⟩,⟨⟨Z761,Z4043,Z761,Z761⟩,Z1490,(R (R Z2193 u59 59) u171 171),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z804 1),Z4067,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1537,Z2240⟩,⟨⟨(R u7 Z294 7),Z3613,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z986,(R Z4152 u114 114),Z986,Z986⟩,Z1640,Z2395⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,(R Z1158 u119 119),Z1830,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z3992,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R Z1979 u167 167),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z4085,Z868,Z868⟩,Z1561,Z2277⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1028 u5 5),Z1696,Z2420⟩,⟨⟨Z536,Z3940,Z536,Z536⟩,(R u120 Z1207 120),Z1851,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),(R Z4012 u126 126),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1423 u90 90) u124 124),Z2048,(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩⟩,⟨⟨⟨Z141,Z3443,Z141,Z141⟩,⟨Z921,Z4105,Z921,Z921⟩,Z1581,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3820,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u6 Z1063 6),Z1760,Z2448⟩,⟨⟨Z575,Z3956,Z575,Z575⟩,(R (R Z1293 u58 58) u154 154),Z1892,Z2661⟩,⟨⟨(R u71 Z730 71),(R Z4030 u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R u122 (R u106 Z2160 106) 122),(R (R (R Z3232 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z950,(R Z4133 u114 114),Z950,Z950⟩,Z1620,(R u106 Z2362 106)⟩,⟨⟨(R Z468 u90 90),Z3904,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u7 Z1113 7),Z1795,Z2479⟩,⟨⟨Z613,(R Z3976 u126 126),Z613,Z613⟩,Z1356,(R u70 Z1938 70),Z2713⟩,⟨⟨Z769,(R Z4048 u90 90),Z769,Z769⟩,Z1494,Z2201,Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z4071,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,(R u106 Z2250 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3637,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z4157,Z998,Z998⟩,(R u1 Z1650 1),Z2401⟩,⟨⟨Z513,(R Z3926 u114 114),Z513,Z513⟩,Z1174,Z1835,(R u54 Z2548 54)⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u71 Z1997 71),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z896 u90 90) u114 114),Z4090,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1565,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3742,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1035,(R Z1718 u42 42),Z2425⟩,⟨⟨(R Z550 u140 140),Z3944,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1225 57),Z1860,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨(R u7 Z701 7),(R Z4016 u90 90),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,Z2059,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3470,Z164,Z164⟩,⟨Z928,(R Z4110 u124 124),Z928,Z928⟩,Z1585,Z2333⟩,⟨⟨(R u65 Z399 65),Z3854,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1073 6) 54),Z1772,(R Z2459 u176 176)⟩,⟨⟨Z579,Z3962,Z579,Z579⟩,Z1327,(R Z1903 u69 69),(R u120 Z2679 120)⟩,⟨⟨Z745,Z4034,Z745,Z745⟩,(R (R Z1479 u89 89) u125 125),(R u106 (R Z2165 u105 105) 106),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3547,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,(R Z4138 u126 126),Z958,Z958⟩,Z1625,Z2382⟩,⟨⟨Z480,(R Z3908 u90 90),Z480,Z480⟩,(R u7 Z1122 7),Z1803,Z2484⟩,⟨⟨Z622,Z3980,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1949 70),(R (R (R Z2750 u118 118) u119 119) u125 125)⟩,⟨⟨Z777,(R Z4053 u90 90),Z777,Z777⟩,Z1500,(R (R Z2217 u105 105) u123 123),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z4076,Z847,Z847⟩,Z1546,Z2256⟩,⟨⟨(R u71 Z308 71),Z3645,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,(R (R Z4165 u124 124) u126 126),Z1002,Z1002⟩,(R u1 Z1658 1),Z2411⟩,⟨⟨Z522,Z3930,Z522,Z522⟩,Z1191,Z1841,Z2594⟩,⟨⟨(R u70 Z673 70),(R Z4002 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,Z2011,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,(R Z4095 u114 114),Z902,Z902⟩,Z1570,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z368,Z3749,Z368,Z368⟩,Z1043,(R Z1742 u114 114),Z2431⟩,⟨⟨Z554,(R Z3948 u90 90),Z554,Z554⟩,(R u57 Z1232 57),(R Z1876 u5 5),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1449 u157 157),(R u57 Z2081 57),(R u54 Z3173 54)⟩⟩,⟨⟨⟨Z190,Z3489,Z190,Z190⟩,⟨Z935,Z4124,Z935,Z935⟩,Z1590,Z2345⟩,⟨⟨Z424,Z3896,Z424,Z424⟩,(R u70 Z1086 70),Z1777,Z2467⟩,⟨⟨Z599,(R Z3966 u114 114),Z599,Z599⟩,Z1336,(R u54 (R u6 Z1915 6) 54),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z752,Z4039,Z752,Z752⟩,Z1485,Z2183,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3585,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),Z4142,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1631,Z2386⟩,⟨⟨Z490,Z3912,Z490,Z490⟩,(R u7 Z1129 7),(R Z1820 u164 164),(R u57 Z2490 57)⟩,⟨⟨Z633,(R Z3984 u90 90),Z633,Z633⟩,Z1376,(R u7 Z1965 7),(R u54 Z2759 54)⟩,⟨⟨Z786,(R Z4057 u90 90),Z786,Z786⟩,Z1510,(R (R Z2222 u105 105) u123 123),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z795 1),Z4063,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1533 u90 90) u126 126),Z2231⟩,⟨⟨(R u7 Z287 7),Z3609,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,(R Z4148 u114 114),Z982,Z982⟩,Z1637,Z2392⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,(R u71 Z1148 71),(R Z1825 u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3989,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R u7 Z1976 7),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z4082,Z860,Z860⟩,Z1553,Z2267⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1022,(R u65 Z1679 65),Z2416⟩,⟨⟨Z529,Z3937,Z529,Z529⟩,Z1200,Z1848,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z686,(R Z4009 u124 124),Z686,Z686⟩,Z1407,Z2038,(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z913,Z4101,Z913,Z913⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3816,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1055 u69 69),Z1752,Z2436⟩,⟨⟨Z564,Z3953,Z564,Z564⟩,Z1286,Z1886,Z2655⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),(R u106 Z2156 106),Z3220⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,(R Z4130 u126 126),Z947,Z947⟩,(R Z1613 u160 160),Z2357⟩,⟨⟨(R u106 Z451 106),Z3901,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u70 Z1100 70),Z1786,Z2472⟩,⟨⟨Z609,(R Z3973 u124 124),Z609,Z609⟩,(R (R Z1347 u59 59) u155 155),(R u54 (R u6 Z1924 6) 54),(R u54 Z2707 54)⟩,⟨⟨Z763,(R Z4045 u124 124),Z763,Z763⟩,Z1491,(R (R Z2194 u59 59) u171 171),Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3322,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z806 1),Z4068,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1538,Z2241⟩,⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z4153,Z987,Z987⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,Z1163,Z1832,Z2511⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u71 Z1988 71),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z870,(R Z4087 u124 124),Z870,Z870⟩,Z1562,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3701,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1031,Z1699,Z2421⟩,⟨⟨Z537,Z3941,Z537,Z537⟩,Z1210,Z1852,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1424 u90 90) u124 124),(R u120 Z2049 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨⟨Z161,Z3445,Z161,Z161⟩,⟨Z924,(R Z4106 u114 114),Z924,Z924⟩,Z1582,Z2329⟩,⟨⟨(R u1 Z386 1),Z3823,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1065 6),Z1763,Z2450⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,(R (R Z1294 u58 58) u154 154),Z1895,Z2662⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R u106 Z2161 106),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z951,Z4134,Z951,Z951⟩,Z1621,(R u106 Z2366 106)⟩,⟨⟨Z474,Z3905,Z474,Z474⟩,(R u7 Z1116 7),Z1797,Z2480⟩,⟨⟨Z616,Z3977,Z616,Z616⟩,Z1365,(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z771,(R Z4049 u90 90),Z771,Z771⟩,Z1496,Z2203,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z830 65),Z4072,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1543,(R u106 Z2251 106)⟩,⟨⟨(R u71 Z301 71),Z3641,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,(R Z4159 u124 124),Z999,Z999⟩,(R u1 Z1653 1),Z2404⟩,⟨⟨Z516,Z3927,Z516,Z516⟩,(R Z1186 u56 56),Z1837,(R u54 Z2554 54)⟩,⟨⟨(R u70 Z667 70),Z3999,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u71 Z1999 71),Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z897 u90 90) u114 114),Z4092,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1566,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3743,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1037,(R u106 Z1721 106),Z2427⟩,⟨⟨(R Z551 u140 140),Z3945,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1226 57),Z1863,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R u7 Z703 7),Z4017,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R u57 Z2076 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z187,Z3471,Z187,Z187⟩,⟨Z929,(R Z4111 u126 126),Z929,Z929⟩,Z1586,Z2337⟩,⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1074 6),Z1773,(R Z2460 u176 176)⟩,⟨⟨Z580,Z3963,Z580,Z580⟩,Z1328,Z1905,(R u120 Z2680 120)⟩,⟨⟨Z746,Z4035,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),Z2170,Z3247⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3550,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z963,Z4139,Z963,Z963⟩,Z1626,Z2383⟩,⟨⟨Z481,Z3909,Z481,Z481⟩,(R u7 Z1124 7),Z1805,Z2485⟩,⟨⟨Z625,Z3981,Z625,Z625⟩,(R Z1373 u123 123),(R Z1952 u118 118),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨Z778,(R Z4054 u90 90),Z778,Z778⟩,Z1502,(R (R Z2219 u105 105) u123 123),Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z4077,Z849,Z849⟩,Z1547,Z2258⟩,⟨⟨(R u71 Z309 71),Z3651,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,(R Z4166 u124 124),Z1003,Z1003⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z525,(R Z3933 u124 124),Z525,Z525⟩,(R u120 Z1193 120),Z1842,Z2598⟩,⟨⟨(R u70 Z674 70),Z4003,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,Z2016,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z903,Z4096,Z903,Z903⟩,Z1571,Z2304⟩,⟨⟨(R u1 Z370 1),Z3756,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1045,Z1746,Z2432⟩,⟨⟨Z555,Z3949,Z555,Z555⟩,(R u57 Z1234 57),Z1880,Z2647⟩,⟨⟨(R u71 Z717 71),Z4022,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2083 57),(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3491,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z937,(R Z4125 u114 114),Z937,Z937⟩,Z1593,(R Z2351 u42 42)⟩,⟨⟨Z433,Z3897,Z433,Z433⟩,(R u70 Z1089 70),Z1778,Z2468⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1339,(R u6 Z1918 6),Z2700⟩,⟨⟨Z755,Z4040,Z755,Z755⟩,Z1486,Z2185,(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3598,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),(R Z4144 u124 124),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1633,Z2387⟩,⟨⟨Z493,Z3913,Z493,Z493⟩,(R u7 Z1130 7),(R Z1821 u164 164),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z635 6),Z3985,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R u7 Z1967 7),(R u54 Z2760 54)⟩,⟨⟨Z787,(R Z4058 u90 90),Z787,Z787⟩,(R Z1528 u90 90),Z2223,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z4064,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2232⟩,⟨⟨(R u7 Z292 7),Z3610,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z983,(R (R Z4150 u114 114) u124 124),Z983,Z983⟩,Z1638,Z2393⟩,⟨⟨Z503,Z3920,Z503,Z503⟩,(R u71 Z1150 71),Z1828,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3990,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R u7 Z1977 7),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨Z863,(R Z4083 u114 114),Z863,Z863⟩,Z1555,(R Z2274 u124 124)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1025 u5 5),(R (R Z1687 u105 105) u113 113),Z2418⟩,⟨⟨Z532,Z3938,Z532,Z532⟩,(R u120 Z1202 120),Z1849,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z688 7),(R Z4010 u124 124),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u120 Z2043 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z916,Z4103,Z916,Z916⟩,Z1578,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3817,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1056 u69 69),Z1754,Z2437⟩,⟨⟨Z566,Z3954,Z566,Z566⟩,(R (R Z1291 u58 58) u154 154),Z1889,Z2656⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u122 (R u106 Z2157 106) 122),Z3221⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z948,Z4131,Z948,Z948⟩,Z1615,Z2359⟩,⟨⟨(R u106 Z454 106),Z3902,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1105 u118 118),Z1789,Z2475⟩,⟨⟨Z610,(R Z3974 u124 124),Z610,Z610⟩,Z1353,(R u54 (R u6 Z1925 6) 54),(R u54 Z2710 54)⟩,⟨⟨Z766,(R Z4046 u126 126),Z766,Z766⟩,Z1492,(R (R Z2195 u59 59) u171 171),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3323,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z814 u145 145),Z4069,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1539,Z2242⟩,⟨⟨(R u7 Z296 7),Z3633,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,(R Z4155 u124 124),Z992,Z992⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z510,Z3924,Z510,Z510⟩,Z1164,Z1833,(R u54 Z2542 54)⟩,⟨⟨(R u6 Z653 6),Z3996,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u71 Z1991 71),Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z872,(R Z4088 u126 126),Z872,Z872⟩,Z1563,Z2283⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3703,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1032,Z1705,Z2422⟩,⟨⟨Z538,Z3942,Z538,Z538⟩,(R u57 Z1220 57),Z1857,Z2630⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1425 u90 90) u124 124),(R u120 Z2051 120),(R u120 (R Z2911 u118 118) 120)⟩⟩,⟨⟨⟨Z162,Z3446,Z162,Z162⟩,⟨Z925,Z4107,Z925,Z925⟩,Z1583,Z2331⟩,⟨⟨(R Z391 u137 137),Z3824,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u54 (R u6 Z1067 6) 54),Z1768,(R Z2456 u176 176)⟩,⟨⟨Z577,Z3960,Z577,Z577⟩,(R (R Z1295 u58 58) u154 154),(R Z1900 u69 69),Z2663⟩,⟨⟨Z735,(R Z4032 u90 90),Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),(R u122 (R u106 Z2162 106) 122),(R (R (R Z3234 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3545,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z952,Z4135,Z952,Z952⟩,Z1622,(R u106 Z2368 106)⟩,⟨⟨Z477,Z3906,Z477,Z477⟩,(R u7 Z1118 7),Z1798,Z2482⟩,⟨⟨Z618,Z3978,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1944 70),(R (R (R (R Z2747 u113 113) u118 118) u119 119) u125 125)⟩,⟨⟨Z772,(R Z4050 u90 90),Z772,Z772⟩,Z1497,Z2205,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z4074 u124 124),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1544,(R u106 Z2253 106)⟩,⟨⟨(R u71 Z302 71),Z3642,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,(R Z4160 u126 126),Z1000,Z1000⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨Z519,Z3928,Z519,Z519⟩,(R Z1187 u56 56),Z1838,(R u54 Z2560 54)⟩,⟨⟨(R u70 Z668 70),Z4000,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u71 Z2002 71),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4093,Z898,Z898⟩,Z1567,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3745,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1039,(R u106 Z1724 106),Z2429⟩,⟨⟨(R Z552 u140 140),Z3946,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1229 57),(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R u57 Z2078 57),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨Z931,Z4112,Z931,Z931⟩,Z1587,Z2339⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3868,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u54 (R u6 Z1076 6) 54),Z1774,(R Z2461 u176 176)⟩,⟨⟨Z590,Z3964,Z590,Z590⟩,Z1333,(R u6 Z1912 6),Z2683⟩,⟨⟨Z749,Z4036,Z749,Z749⟩,Z1481,Z2179,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3560,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),(R Z4140 u114 114),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1627,Z2384⟩,⟨⟨Z484,Z3910,Z484,Z484⟩,(R u7 Z1126 7),Z1806,Z2486⟩,⟨⟨(R Z627 u69 69),Z3982,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),Z1958,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z781,(R Z4055 u90 90),Z781,Z781⟩,Z1505,(R (R Z2220 u105 105) u123 123),Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z4078,Z854,Z854⟩,Z1549,(R u106 Z2260 106)⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,(R Z4167 u126 126),Z1004,Z1004⟩,(R Z1661 u161 161),Z2413⟩,⟨⟨Z526,(R Z3934 u124 124),Z526,Z526⟩,Z1194,Z1843,Z2606⟩,⟨⟨(R u70 Z676 70),Z4004,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,Z2022,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z4097,Z905,Z905⟩,Z1572,Z2306⟩,⟨⟨(R u1 Z373 1),Z3757,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1048,Z1748,Z2433⟩,⟨⟨Z556,Z3950,Z556,Z556⟩,(R u57 Z1235 57),Z1881,Z2649⟩,⟨⟨(R u71 Z720 71),Z4023,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),(R Z2086 u42 42),(R (R (R Z3181 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3498,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z939,Z4126,Z939,Z939⟩,(R Z1609 u160 160),(R Z2354 u42 42)⟩,⟨⟨(R Z443 u42 42),Z3898,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u70 Z1091 70),Z1780,Z2469⟩,⟨⟨(R Z602 u5 5),Z3968,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1920 6),(R u54 Z2703 54)⟩,⟨⟨Z758,(R Z4041 u114 114),Z758,Z758⟩,Z1487,Z2188,(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3602,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),(R Z4145 u126 126),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1634,Z2388⟩,⟨⟨Z495,Z3914,Z495,Z495⟩,(R u71 Z1139 71),(R Z1822 u164 164),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z638 6),Z3986,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R u7 Z1968 7),(R u54 Z2761 54)⟩,⟨⟨Z789,(R (R Z4060 u90 90) u124 124),Z789,Z789⟩,(R (R Z1529 u90 90) u126 126),Z2228,(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z4065,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1535,Z2233⟩,⟨⟨(R u7 Z293 7),Z3611,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z984,(R (R Z4151 u114 114) u126 126),Z984,Z984⟩,Z1639,Z2394⟩,⟨⟨Z504,Z3921,Z504,Z504⟩,(R u71 Z1153 71),Z1829,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z3991,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R u7 Z1978 7),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z4084,Z866,Z866⟩,Z1558,Z2276⟩,⟨⟨Z315,Z3690,Z315,Z315⟩,(R Z1027 u5 5),Z1693,Z2419⟩,⟨⟨Z535,Z3939,Z535,Z535⟩,(R u120 Z1204 120),Z1850,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),(R Z4011 u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u120 Z2045 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z4104,Z919,Z919⟩,Z1579,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3818,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1057,Z1758,Z2439⟩,⟨⟨Z574,Z3955,Z574,Z574⟩,(R (R Z1292 u58 58) u154 154),Z1890,Z2657⟩,⟨⟨(R u71 Z729 71),(R Z4029 u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R u122 (R u106 Z2159 106) 122),Z3231⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z949,Z4132,Z949,Z949⟩,Z1619,(R u106 Z2360 106)⟩,⟨⟨(R u106 Z460 106),Z3903,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1110,Z1794,Z2476⟩,⟨⟨Z612,(R Z3975 u126 126),Z612,Z612⟩,Z1354,(R u70 Z1935 70),Z2712⟩,⟨⟨Z768,Z4047,Z768,Z768⟩,Z1493,(R (R Z2196 u59 59) u171 171),Z3268⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3325,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),(R Z4070 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1540,Z2243⟩,⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z994,(R Z4156 u126 126),Z994,Z994⟩,(R u1 Z1649 1),Z2399⟩,⟨⟨Z512,(R Z3925 u114 114),Z512,Z512⟩,Z1168,Z1834,(R u54 Z2547 54)⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u71 Z1993 71),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z895 u90 90) u114 114),Z4089,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1564,Z2289⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3706,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1034,(R Z1715 u42 42),Z2424⟩,⟨⟨Z544,Z3943,Z544,Z544⟩,(R u57 Z1223 57),Z1858,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1427 u90 90) u124 124),(R u120 Z2054 120),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3469,Z163,Z163⟩,⟨Z926,Z4108,Z926,Z926⟩,Z1584,Z2332⟩,⟨⟨(R u65 Z396 65),Z3825,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1069 6),Z1769,(R Z2458 u176 176)⟩,⟨⟨Z578,Z3961,Z578,Z578⟩,Z1322,(R Z1901 u69 69),Z2667⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,(R Z1478 u125 125),(R u122 (R u106 Z2163 106) 122),(R (R Z3236 u59 59) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3546,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,(R Z4137 u124 124),Z954,Z954⟩,Z1624,(R Z2379 u126 126)⟩,⟨⟨Z478,(R Z3907 u90 90),Z478,Z478⟩,(R u7 Z1120 7),Z1799,Z2483⟩,⟨⟨Z619,Z3979,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1946 70),(R (R (R (R Z2748 u113 113) u118 118) u119 119) u125 125)⟩,⟨⟨Z775,(R Z4051 u90 90),Z775,Z775⟩,Z1499,Z2214,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,(R Z4075 u126 126),Z845,Z845⟩,Z1545,Z2254⟩,⟨⟨(R u71 Z303 71),Z3644,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z4161,Z1001,Z1001⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨Z521,Z3929,Z521,Z521⟩,Z1190,Z1839,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),(R Z4001 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R Z2005 u119 119),(R Z2828 u56 56)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z900,Z4094,Z900,Z900⟩,Z1569,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3746,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1041,(R u106 Z1730 106),Z2430⟩,⟨⟨(R Z553 u140 140),(R Z3947 u90 90),(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1231 57),(R Z1875 u5 5),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4019,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,(R u57 Z2080 57),(R u54 Z3172 54)⟩⟩,⟨⟨⟨Z189,Z3488,Z189,Z189⟩,⟨Z933,Z4123,Z933,Z933⟩,Z1589,Z2343⟩,⟨⟨Z421,Z3895,Z421,Z421⟩,(R u54 (R u6 Z1077 6) 54),Z1775,Z2466⟩,⟨⟨Z596,(R Z3965 u114 114),Z596,Z596⟩,Z1334,(R u6 Z1914 6),(R u120 Z2692 120)⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1482,Z2181,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3582,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z4141,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1628,Z2385⟩,⟨⟨Z486,Z3911,Z486,Z486⟩,(R u7 Z1127 7),Z1812,Z2487⟩,⟨⟨(R Z628 u69 69),(R Z3983 u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u7 Z1962 7),(R u54 Z2758 54)⟩,⟨⟨Z784,(R (R Z4056 u90 90) u114 114),Z784,Z784⟩,Z1509,(R Z2221 u123 123),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z4080,Z856,Z856⟩,Z1550,(R u106 Z2262 106)⟩,⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1005,(R u65 Z1670 65),Z2414⟩,⟨⟨Z527,(R Z3935 u126 126),Z527,Z527⟩,(R u120 Z1196 120),Z1846,Z2610⟩,⟨⟨(R u70 Z679 70),Z4005,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1400,(R Z2034 u56 56),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z907,(R Z4099 u124 124),Z907,Z907⟩,Z1573,Z2311⟩,⟨⟨(R u1 Z376 1),Z3769,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1051 u69 69),Z1749,Z2434⟩,⟨⟨Z559,Z3951,Z559,Z559⟩,Z1237,Z1883,Z2650⟩,⟨⟨(R u71 Z721 71),Z4024,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),(R u106 Z2154 106),Z3211⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3500,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z942,Z4127,Z942,Z942⟩,(R Z1610 u160 160),(R Z2355 u42 42)⟩,⟨⟨(R Z446 u42 42),Z3899,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u70 Z1095 70),Z1783,Z2470⟩,⟨⟨(R Z604 u5 5),Z3969,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u54 (R u6 Z1921 6) 54),(R u54 Z2704 54)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,Z1488,(R (R Z2191 u59 59) u171 171),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3606,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4146,Z979,Z979⟩,Z1635,Z2389⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,(R u71 Z1142 71),(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z641 6),Z3987,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R u7 Z1973 7),(R u54 Z2762 54)⟩,⟨⟨Z790,(R (R Z4061 u90 90) u126 126),Z790,Z790⟩,(R (R Z1530 u90 90) u126 126),Z2229,(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
